# SPDX-FileCopyrightText: 2026 The fvlint Authors
# SPDX-License-Identifier: ISC
"""Clock-domain crossings.

A register's clock domain is the root of its clock net: followed back
through logic (a clock gate is `clk & en`) to a top-level input or a
register output (a divided clock).  A register reads another domain when a
register of that domain is behind its D input or its controls, through
logic but no other register.

cdc_unsync (WARN, no solver): a register reads another domain without a
synchronizer.  A synchronizer stage samples one bit of the other domain
directly (no logic between) and its output goes on to a register of its own
domain and nothing else.

cdc_gray (a proof): a register of several bits that each cross through a
synchronizer must change at most one bit per clock, or the other side can
see a mix of old and new bits.  Gray-coded FIFO pointers are the usual case.

Reset signals (the primary reset and its synchronized copies) are left out:
they cross on purpose and the reset model covers them.  So are top-level
inputs, whose domain fvlint can't know, and memories.
"""

from __future__ import annotations

from .checks import WARN, Check
from .netlist import FF_TYPES, Netlist, is_const

GRAY = "fvl_gray"
_PASS = {"$and", "$or", "$not", "$buf", "$pos", "$mux", "$xor", "$xnor", "$logic_and", "$logic_or",
         "$logic_not", "$reduce_or", "$reduce_and", "$reduce_bool", "$_AND_", "$_OR_", "$_NOT_", "$_BUF_"}


_INVERT = {"$not", "$_NOT_", "$logic_not"}
_KEEP_SENSE = {"$and", "$or", "$buf", "$pos", "$_AND_", "$_OR_", "$_BUF_", "$logic_and", "$logic_or",
               "$reduce_or", "$reduce_and", "$reduce_bool"}


def clock_root(nl: Netlist, bit, depth: int = 16, sense: bool = False):
    """The net a clock comes from: a top-level input or a register's output,
    through logic and latches (a clock gate's enable latch is not the clock;
    the input that leads to a top-level port or a register is).  With sense,
    (root, inverted): inverted is None when logic on the way (a mux, an xor)
    leaves it open whether the clock is inverted."""
    inv = False
    seen = set()
    while depth > 0 and bit not in seen and not is_const(bit):
        seen.add(bit)
        depth -= 1
        if bit in nl.port_in:
            break
        d = nl.driver.get(bit)
        if d is None:
            break
        t = nl.ctype(d.cell)
        if t in FF_TYPES and d.port == "Q":
            break                                       # a divided or generated clock: a domain of its own
        if t not in _PASS:
            break
        nxt = None
        for _, bits in nl.inputs(d.cell):
            for b in bits:
                if is_const(b):
                    continue
                dd = nl.driver.get(b)
                # The gate's enable comes from a latch or logic; the clock from a port or a clock tree.
                if b in nl.port_in or (dd is not None and nl.ctype(dd.cell) in _PASS):
                    nxt = b
                    break
            if nxt is not None:
                break
        if nxt is None:
            break
        if t in _INVERT:
            inv = None if inv is None else not inv
        elif t not in _KEEP_SENSE:
            inv = None
        bit = nxt
    return (bit, inv) if sense else bit


def _domain(nl: Netlist, cell: str):
    clk = nl.conn(cell, "CLK")
    return clock_root(nl, clk[0]) if clk and not is_const(clk[0]) else None


class _Sources:
    """Registers behind a bit through logic (memoised per cell)."""

    def __init__(self, nl: Netlist):
        self.nl, self.memo = nl, {}

    def of_bit(self, b) -> frozenset:
        if is_const(b):
            return frozenset()
        d = self.nl.driver.get(b)
        if d is None:
            return frozenset()
        kind = self.nl.kind(d.cell)
        if kind == "state":
            return frozenset([d.cell]) if self.nl.ctype(d.cell) in FF_TYPES else frozenset()
        if kind != "comb":
            return frozenset()
        return self.of_cell(d.cell)

    def of_cell(self, cell: str) -> frozenset:
        if cell in self.memo:
            return self.memo[cell] or frozenset()
        self.memo[cell] = None                           # a combinational loop: nothing more down it
        out = set()
        for _, bits in self.nl.inputs(cell):
            for b in bits:
                out |= self.of_bit(b)
        self.memo[cell] = frozenset(out)
        return self.memo[cell]


def detect_cdc(nl: Netlist, reset_bits=()) -> list:
    """cdc_unsync and cdc_gray checks."""
    resets = set(reset_bits)
    regs = [c for c, x in nl.cells.items() if x["type"] in FF_TYPES and "D" in x["connections"]
            and x["type"] != "$anyinit"]
    domain = {c: _domain(nl, c) for c in regs}
    if len({d for d in domain.values() if d is not None}) < 2:
        return []
    src = _Sources(nl)
    reset_cells = {nl.driver[b].cell for b in resets if b in nl.driver}
    checks, gray = [], {}                                # gray: source cell -> {its bits that cross via a synchronizer}
    for cell in regs:
        dom = domain[cell]
        if dom is None:
            continue
        d, q = nl.conn(cell, "D"), nl.conn(cell, "Q")
        ctrl = [b for b, _ in nl.ff_info(cell)["conds"]]
        unsync = set()
        for i, bit in enumerate(d):
            foreign = {s for s in src.of_bit(bit) if domain.get(s) not in (dom, None) and s not in reset_cells}
            if not foreign:
                continue
            drv = nl.driver.get(bit)
            direct = drv is not None and nl.kind(drv.cell) == "state" and drv.port == "Q"
            if direct and _second_stage(nl, q[i], dom, domain):
                gray.setdefault(drv.cell, {}).setdefault(dom, set()).add(drv.offset)
            else:
                unsync |= foreign
        for b in ctrl:                                   # an enable or reset from another domain
            unsync |= {s for s in src.of_bit(b) if domain.get(s) not in (dom, None) and s not in reset_cells}
        if unsync:
            names = sorted(nl.name_of(nl.conn(s, "Q")) for s in unsync)
            target = nl.name_of(q)
            shown = ", ".join(names[:3]) + (f" and {len(names) - 3} more" if len(names) > 3 else "")
            c = Check(kind="cdc_unsync", target=target, src=_src(nl, cell),
                      desc=f"{target} reads other clock domains only through synchronizers",
                      waive_attr=nl.net_attr(q, "fvlint_waive"))
            c.preset, c.detail = WARN, (f"reads {shown} from another clock domain without a synchronizer "
                                        "(two registers, nothing between them)")
            checks.append(c)
    for cell, by_dom in sorted(gray.items()):
        offsets = sorted(set().union(*by_dom.values()))
        if len(offsets) < 2 or nl.param(cell, "CLK_POLARITY", 1) != 1:
            continue
        q = nl.conn(cell, "Q")
        bits = [q[i] for i in offsets]
        name = nl.name_of(q)
        checks.append(Check(
            kind="cdc_gray", target=name, src=_src(nl, cell),
            desc=f"{name} changes at most one of the {len(bits)} bits that cross to another clock domain per clock",
            checker=GRAY, params={"W": len(bits)}, ports={"clk": [nl.conn(cell, "CLK")[0]], "q": bits},
            anchors=[cell], waive_attr=nl.net_attr(q, "fvlint_waive"), depth_hint=1 << min(len(bits), 6)))
    return checks


def _second_stage(nl: Netlist, qbit, dom, domain: dict) -> bool:
    """qbit goes on to a register of domain `dom`, directly, and nowhere else."""
    readers = nl.readers.get(qbit, [])
    return bool(readers) and all(domain.get(cell) == dom and port == "D" for cell, port, _ in readers)


def _src(nl: Netlist, cell: str) -> str:
    s = nl.net_src(nl.conn(cell, "Q"))
    return s if s != "?" else nl.cell_src(cell)
