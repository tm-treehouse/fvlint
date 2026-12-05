# SPDX-FileCopyrightText: 2026 The fvlint Authors
# SPDX-License-Identifier: ISC
"""Handshake checks: the design's own requests stay put until accepted.

A handshake is a 1-bit output (`out_valid`, `data_req_o`) with a 1-bit input
that accepts it (`out_ready`, `data_gnt_i`), found by name: the same prefix
and suffix, `valid`/`vld` with `ready`/`rdy`, `req`/`request` with
`gnt`/`grant`/`ack`/`ready`.  Its data are the other outputs with that prefix
and suffix (`data_addr_o`, `data_we_o`, ...), except other requests and a
sibling interface's outputs: next to `data_req_shadow_o`, the `*_shadow_o`
outputs belong to it, and a group under a longer prefix with a 1-bit strobe
of its own (PicoRV32's `mem_la_read`, `mem_la_addr`, ... next to
`mem_valid`) is one.  The rule (AXI-Stream's, OBI's for requests): once
valid is high in a cycle without ready, in the next cycle valid is still
high and the data are unchanged.  Checked while no
reset is active, on the clock of the registers behind valid.

Only top-level ports are looked at: run a block as the top to check its
interfaces.  A project file (or --handshake) names a handshake the names
don't give away.
"""

from __future__ import annotations

import re

from .cdc import clock_root
from .checks import Check
from .cone import clocks, slice_spec
from .netlist import Netlist, is_const

HANDSHAKE = "fvl_handshake"

_VALID = re.compile(r"^(?P<p>.*?)(?P<w>valid|vld|req|request)(?P<s>_o|_out|_q)?$", re.IGNORECASE)
_ACCEPT = {"valid": ("ready", "rdy"), "vld": ("ready", "rdy"),
           "req": ("gnt", "grant", "ack", "ready"), "request": ("gnt", "grant", "ack", "ready")}
_IN_SUFFIX = {"_o": "_i", "_out": "_in", "_q": "", None: ""}


def _port(nl: Netlist, name: str, direction: str, width: int | None = None):
    p = nl.ports.get(name)
    if p is None or p["direction"] != direction or (width is not None and len(p["bits"]) != width):
        return None
    return p["bits"]


def find(nl: Netlist) -> list:
    """[(valid, ready, [data ports])] by port names."""
    out = []
    for name in sorted(nl.ports):
        m = _VALID.match(name)
        if not m or _port(nl, name, "output", 1) is None:
            continue
        p, w, s = m.group("p"), m.group("w").lower(), m.group("s")
        ready = None
        for acc in _ACCEPT[w]:
            for case in (acc, acc.upper()) if m.group("w").isupper() else (acc,):
                cand = f"{p}{case}{_IN_SUFFIX[s]}"
                if _port(nl, cand, "input", 1) is not None:
                    ready = cand
                    break
            if ready:
                break
        if ready is None:
            continue
        out.append((name, ready, _data(nl, name, p, s)))
    return out


_WORDS = {"valid", "vld", "req", "request"}


def _data(nl: Netlist, name: str, p: str, s: str | None) -> list:
    """The outputs with valid's prefix and suffix, other than valid itself,
    other valids (a name with valid/req in it) and the outputs of a sibling
    interface: with `data_req_shadow_o` next to `data_req_o`, the outputs
    ending in `_shadow_o` belong to that one (Ibex's lockstep copies); and
    outputs under a longer prefix that no output has alone, among them a
    1-bit one and a wider one, are an interface of their own (`mem_la_read`
    and `mem_la_addr` next to `mem_valid`: PicoRV32's look-ahead
    interface).  Two halves of one value (`out_data_hi`, `out_data_lo`)
    stay data."""
    def middle(n):
        if not n.startswith(p) or (s and not n.endswith(s)):
            return None
        return n[len(p):len(n) - len(s)] if s else n[len(p):]
    outs = {n: middle(n) for n, x in nl.ports.items() if n != name and x["direction"] == "output"}
    outs = {n: m for n, m in outs.items() if m}
    tags, groups = set(), {}
    for n, m in outs.items():
        tok = m.split("_")
        if len(tok) > 1 and tok[0].lower() in _WORDS:
            tags.add("_" + "_".join(tok[1:]))
        groups.setdefault(tok[0], set()).add(len(nl.ports[n]["bits"]))
    own = {h for h, widths in groups.items() if 1 in widths and max(widths) > 1 and h not in outs.values()}
    return sorted(n for n, m in outs.items()
                  if not _VALID.match(n) and not _WORDS & {t.lower() for t in m.split("_")}
                  and not any(m.endswith(t) for t in tags) and m.split("_")[0] not in own)


def _clock(nl: Netlist, bits: list):
    """The clock (bit, polarity) of the registers behind bits (the first
    ones on every path back), or None.  It is the top-level clock input they
    all come from, through clock gates (the interface's clock: the core's
    clock may be gated while a RAM's isn't), else their one clock."""
    spec = slice_spec(nl, [b for b in bits if not is_const(b)], [], 0)
    found = set(clocks(nl, spec))
    for cell in spec.cut:
        if nl.is_stateful(cell):
            found |= nl.clocks(cell)
    roots = set()
    for b, pol in found:
        r, inv = clock_root(nl, b, sense=True)
        if inv is None or r not in nl.port_in:
            roots = None
            break
        roots.add((r, pol ^ inv))
    if roots and len(roots) == 1:
        return next(iter(roots))
    return next(iter(found)) if len(found) == 1 else None


def detect_handshakes(nl: Netlist, explicit=()) -> list:
    """handshake checks: by name (find) and the explicit ones, each
    (valid, ready, [data]) with port names."""
    named = {v: (v, r, d) for v, r, d in find(nl)}
    for v, r, d in explicit:
        named[v] = (v, r, list(d))
    checks = []
    for v, r, data in named.values():
        vb, rb = _port(nl, v, "output", 1), _port(nl, r, "input", 1)
        if vb is None or rb is None or any(_port(nl, x, "output") is None for x in data):
            continue
        clk = _clock(nl, vb)
        if clk is None or clk[1] != 1:
            continue                         # combinational, on several clocks, or on a falling edge
        dbits = [b for x in data for b in nl.ports[x]["bits"]] or ["0"]
        src = nl.net_src(vb)
        held = ", ".join(data) if data else "nothing else"
        checks.append(Check(
            kind="handshake", target=v, src=src if src != "?" else "",
            desc=f"{v} stays high, with {held} unchanged, until {r}",
            checker=HANDSHAKE, params={"W": len(dbits)}, ports={"clk": [clk[0]], "v": vb, "r": rb, "d": dbits},
            depth_hint=8))
    return checks


def parse(spec: str) -> tuple:
    """--handshake VALID,READY[,DATA...] -> (valid, ready, [data])."""
    parts = [x.strip() for x in spec.split(",") if x.strip()]
    if len(parts) < 2:
        raise ValueError(f"--handshake {spec!r}: give VALID,READY[,DATA...] (port names)")
    return parts[0], parts[1], parts[2:]
