# SPDX-FileCopyrightText: 2026 The fvlint Authors
# SPDX-License-Identifier: ISC
"""fvlint.handshake: finding handshakes by port names, their clock, and the
--handshake option."""

from __future__ import annotations

import unittest

from fvlint import handshake as hs
from fvlint.handshake import HANDSHAKE, detect_handshakes, find, parse

from .support import NB


def ports(*specs, clocked=True, clk_pol=1, two_clocks=False):
    """A netlist with the given ports: (name, direction, width).  Every 1-bit
    output is driven by a register (or straight from an input when not
    clocked)."""
    b = NB()
    clk, clk2 = b.input("clk")[0], b.input("clk2")[0]
    src = b.input("src")[0]
    for name, direction, w in specs:
        if direction == "input":
            b.input(name, w)
        elif clocked and w == 1:
            q = b.ff([src], clk2 if two_clocks and name.endswith("2") else clk, clk_pol=clk_pol)
            b.output(name, q)
        elif clocked:
            b.output(name, b.ff(b.input(name + "_d", w), clk, clk_pol=clk_pol))
        else:
            b.output(name, [src] * w if w == 1 else b.input(name + "_d", w))
    return b.build(), clk


class Names(unittest.TestCase):
    def test_valid_ready(self):
        nl, _ = ports(("out_valid", "output", 1), ("out_ready", "input", 1), ("out_data", "output", 8),
                      ("out_last", "output", 1), ("other", "output", 4))
        self.assertEqual(find(nl), [("out_valid", "out_ready", ["out_data", "out_last"])])

    def test_obi_and_other_spellings(self):
        nl, _ = ports(("data_req_o", "output", 1), ("data_gnt_i", "input", 1), ("data_addr_o", "output", 32),
                      ("data_we_o", "output", 1), ("data_rvalid_i", "input", 1), ("data_rdata_i", "input", 32),
                      ("m_vld", "output", 1), ("m_rdy", "input", 1), ("x_request", "output", 1), ("x_ack", "input", 1),
                      ("y_req_out", "output", 1), ("y_gnt_in", "input", 1), ("y_addr_out", "output", 4),
                      ("Z_VALID", "output", 1), ("Z_READY", "input", 1), ("z_q_req_q", "output", 1),
                      ("z_q_ready", "input", 1))
        self.assertEqual(find(nl), [
            ("Z_VALID", "Z_READY", []),
            ("data_req_o", "data_gnt_i", ["data_addr_o", "data_we_o"]),
            ("m_vld", "m_rdy", []), ("x_request", "x_ack", []),
            ("y_req_out", "y_gnt_in", ["y_addr_out"]), ("z_q_req_q", "z_q_ready", [])])

    def test_sibling_interfaces_are_not_data(self):
        # Ibex's lockstep copies: data_req_shadow_o and the *_shadow_o outputs
        # are another interface; a second request (data_req2_o) isn't data.
        nl, _ = ports(("data_req_o", "output", 1), ("data_gnt_i", "input", 1), ("data_addr_o", "output", 32),
                      ("data_req_shadow_o", "output", 1), ("data_addr_shadow_o", "output", 32),
                      ("data_we_shadow_o", "output", 1), ("data_wreq_valid_o", "output", 1),
                      ("data_shadowed_o", "output", 1))
        self.assertEqual(find(nl), [("data_req_o", "data_gnt_i", ["data_addr_o", "data_shadowed_o"])])

    def test_every_accept_name(self):
        nl, _ = ports(("a_valid", "output", 1), ("a_rdy", "input", 1), ("b_vld", "output", 1), ("b_ready", "input", 1),
                      ("c_req", "output", 1), ("c_grant", "input", 1), ("d_req", "output", 1), ("d_ack", "input", 1),
                      ("e_request", "output", 1), ("e_gnt", "input", 1), ("f_request", "output", 1),
                      ("f_grant", "input", 1), ("g_request", "output", 1), ("g_ready", "input", 1))
        self.assertEqual([(v, r) for v, r, _ in find(nl)], [
            ("a_valid", "a_rdy"), ("b_vld", "b_ready"), ("c_req", "c_grant"), ("d_req", "d_ack"),
            ("e_request", "e_gnt"), ("f_request", "f_grant"), ("g_request", "g_ready")])

    def test_first_accept_name_wins(self):
        nl, _ = ports(("h_req", "output", 1), ("h_gnt", "input", 1), ("h_ack", "input", 1),
                      ("Q_VALID", "output", 1), ("Q_ready", "input", 1), ("Q_READY", "input", 1))
        self.assertEqual([(v, r) for v, r, _ in find(nl)], [("Q_VALID", "Q_ready"), ("h_req", "h_gnt")])

    def test_sibling_tags_of_every_word(self):
        # a_valid_dup, m_vld_dup, x_request_dup: another interface's valid;
        # the outputs ending in _dup are its data.
        for word in ("valid", "vld", "req", "request"):
            with self.subTest(word=word):
                nl, _ = ports(("a_" + word, "output", 1), ("a_" + ("ready" if "v" in word else "gnt"), "input", 1),
                              ("a_data", "output", 4), ("a_" + word + "_dup", "output", 1),
                              ("a_data_dup", "output", 4), ("a_data_dup_b", "output", 4),
                              ("a_" + word + "_dup_b", "output", 1))
                self.assertEqual(find(nl)[0][2], ["a_data"])

    def test_names_that_are_not_data(self):
        nl, _ = ports(("x_valid_q", "output", 1), ("x_ready", "input", 1), ("x_data_q", "output", 4),
                      ("x_req_q", "output", 1),                             # a second request: its own
                      ("x_cnt_req_lo_q", "output", 1),                      # a name with req in it
                      ("x_addr_hi_q", "output", 4), ("x_addr_lo_q", "output", 4))   # halves of one value
        found = {v: (r, d) for v, r, d in find(nl)}
        self.assertEqual(found["x_valid_q"], ("x_ready", ["x_addr_hi_q", "x_addr_lo_q", "x_data_q"]))

    def test_look_ahead_interface_is_not_data(self):
        # PicoRV32: mem_la_* (a strobe and its payload) announce the next
        # request one cycle early; they aren't mem_valid's data.
        nl, _ = ports(("mem_valid", "output", 1), ("mem_ready", "input", 1), ("mem_addr", "output", 32),
                      ("mem_instr", "output", 1), ("mem_la_read", "output", 1), ("mem_la_write", "output", 1),
                      ("mem_la_addr", "output", 32), ("mem_wdata", "output", 32))
        self.assertEqual(find(nl)[0][2], ["mem_addr", "mem_instr", "mem_wdata"])
        # One-bit flags under a longer prefix, with no payload, stay data; so
        # do wide halves; and a prefix that is itself an output stays data.
        nl, _ = ports(("o_valid", "output", 1), ("o_ready", "input", 1), ("o_err_a", "output", 1),
                      ("o_err_b", "output", 1), ("o_d_hi", "output", 4), ("o_d_lo", "output", 4),
                      ("o_w", "output", 4), ("o_w_par", "output", 1), ("o_w_ext", "output", 4))
        self.assertEqual(find(nl)[0][2], ["o_d_hi", "o_d_lo", "o_err_a", "o_err_b", "o_w", "o_w_ext", "o_w_par"])
        nl, _ = ports(("p_valid", "output", 1), ("p_ready", "input", 1), ("p_q_stb", "output", 1),
                      ("p_q_dat", "output", 2), ("p_d", "output", 2))         # a 2-bit payload is one too
        self.assertEqual(find(nl)[0][2], ["p_d"])

    def test_a_name_ending_in_an_underscore(self):
        # A second request with no tail (a_req) gives no sibling tag.
        nl, _ = ports(("a_valid", "output", 1), ("a_ready", "input", 1), ("a_req", "output", 1),
                      ("a_dat_", "output", 4))
        self.assertEqual(find(nl)[0], ("a_req", "a_ready", ["a_dat_"]))
        self.assertEqual(find(nl)[1], ("a_valid", "a_ready", ["a_dat_"]))

    def test_not_handshakes(self):
        nl, _ = ports(("a_valid", "output", 2), ("a_ready", "input", 1),     # 2 bits
                      ("b_valid", "input", 1), ("b_ready", "output", 1),     # the other way round
                      ("c_valid", "output", 1), ("c_ready", "input", 2),     # a 2-bit ready
                      ("d_valid", "output", 1),                              # no ready
                      ("e_req_o", "output", 1), ("e_gnt", "input", 1))       # suffixes don't match
        self.assertEqual(find(nl), [])

    def test_parse(self):
        self.assertEqual(parse("push, accept,word ,flag"), ("push", "accept", ["word", "flag"]))
        self.assertEqual(parse("push,accept"), ("push", "accept", []))
        for bad in ("push", "", ",,"):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "VALID,READY"):
                parse(bad)


class Checks(unittest.TestCase):
    def test_a_check(self):
        nl, clk = ports(("out_valid", "output", 1), ("out_ready", "input", 1), ("out_data", "output", 8))
        (c,) = detect_handshakes(nl)
        self.assertEqual((c.id, c.checker, c.params, c.depth_hint), ("handshake:out_valid", HANDSHAKE, {"W": 8}, 8))
        self.assertEqual(c.ports, {"clk": [clk], "v": nl.ports["out_valid"]["bits"],
                                   "r": nl.ports["out_ready"]["bits"], "d": nl.ports["out_data"]["bits"]})
        self.assertEqual(c.desc, "out_valid stays high, with out_data unchanged, until out_ready")
        self.assertEqual(c.src, "")                                   # no source location: none given
        nl, _ = ports(("out_valid", "output", 1), ("out_ready", "input", 1), ("out_a", "output", 1),
                      ("out_b", "output", 2))
        self.assertEqual(detect_handshakes(nl)[0].desc, "out_valid stays high, with out_a, out_b unchanged, until "
                                                        "out_ready")

    def test_without_data(self):
        nl, _ = ports(("out_valid", "output", 1), ("out_ready", "input", 1))
        (c,) = detect_handshakes(nl)
        self.assertEqual((c.ports["d"], c.params["W"]), (["0"], 1))
        self.assertEqual(c.desc, "out_valid stays high, with nothing else unchanged, until out_ready")

    def test_clocks(self):
        spec = (("out_valid", "output", 1), ("out_ready", "input", 1))
        self.assertEqual(detect_handshakes(ports(*spec, clocked=False)[0]), [])       # combinational
        self.assertEqual(detect_handshakes(ports(*spec, clk_pol=0)[0]), [])           # a falling edge
        b = NB()                                                                      # two clocks behind valid
        c1, c2 = b.input("clk")[0], b.input("clk2")[0]
        q1, q2 = b.ff(b.input("a"), c1), b.ff(b.input("b"), c2)
        b.output("out_valid", b.op("$and", A=q1, B=q2))
        b.input("out_ready")
        self.assertEqual(detect_handshakes(b.build()), [])
        b = NB()                                                                      # behind logic: still found
        c1 = b.input("clk")[0]
        q1 = b.ff(b.input("a"), c1)
        b.output("out_valid", b.op("$and", A=q1, B=b.input("en")))
        b.input("out_ready")
        self.assertEqual(detect_handshakes(b.build())[0].ports["clk"], [c1])
        b = NB()                                                                      # a register kept in the slice
        c1 = b.input("clk")[0]
        q = b.net("q", b.new(1))
        b.ff(b.op("$not", A=q), c1, q=q)
        b.output("out_valid", q)
        b.input("out_ready")
        self.assertEqual(detect_handshakes(b.build())[0].ports["clk"], [c1])

    def test_gated_clocks(self):
        # Ibex: the core's clock is gated, the instruction cache RAM's isn't.
        # Both come from clk: the interface runs on clk.
        def build(gate_op="$and", invert=False):
            b = NB()
            clk = b.input("clk")[0]
            en_l = b.new(1)
            b.cell(None, "$dlatch", {"D": b.input("en"), "EN": [clk], "Q": en_l}, {"WIDTH": 1, "EN_POLARITY": 0})
            gated = b.op(gate_op, A=[clk], B=en_l)
            if invert:
                gated = b.op("$not", A=gated)
            q1, q2 = b.ff(b.input("a"), gated[0]), b.ff(b.input("b"), clk)
            b.output("out_valid", b.op("$or", A=q1, B=q2))
            b.input("out_ready")
            return b.build(), clk
        nl, clk = build()
        self.assertEqual(detect_handshakes(nl)[0].ports["clk"], [clk])
        nl, clk = build(invert=True)                    # rising edges of ~clk and clk: no one clock
        self.assertEqual(detect_handshakes(nl), [])
        nl, clk = build(gate_op="$xor")                 # an xor: is the clock inverted?
        self.assertEqual(detect_handshakes(nl), [])
        b = NB()                                        # one gated clock alone: its root
        clk = b.input("clk")[0]
        gated = b.op("$and", A=[clk], B=b.ff(b.input("e"), clk))
        b.output("out_valid", b.ff(b.input("a"), gated[0]))
        b.input("out_ready")
        self.assertEqual(detect_handshakes(b.build())[0].ports["clk"], [clk])

    def test_explicit(self):
        nl, _ = ports(("push", "output", 1), ("accept", "input", 1), ("word", "output", 8),
                      ("out_valid", "output", 1), ("out_ready", "input", 1), ("out_data", "output", 2))
        ids = {c.id: c for c in detect_handshakes(nl, [("push", "accept", ["word"]), ("out_valid", "out_ready", [])])}
        self.assertEqual(sorted(ids), ["handshake:out_valid", "handshake:push"])
        self.assertEqual(ids["handshake:out_valid"].ports["d"], ["0"])                 # the explicit data list wins
        self.assertEqual(ids["handshake:push"].ports["d"], nl.ports["word"]["bits"])
        for bad in (("push", "nope", []), ("nope", "accept", []), ("push", "accept", ["nope"]),
                    ("accept", "push", []), ("push", "accept", ["accept"])):
            with self.subTest(bad=bad):                                               # only the one by name
                self.assertEqual({c.id for c in detect_handshakes(nl, [bad])}, {"handshake:out_valid"})

    def test_source(self):
        b = NB()
        clk = b.input("clk")[0]
        b.output("out_valid", b.net("v", b.ff(b.input("a"), clk), src="h.v:7.1-7.2"))
        b.input("out_ready")
        self.assertEqual(detect_handshakes(b.build())[0].src, "h.v:7")
        self.assertIs(hs.HANDSHAKE, HANDSHAKE)


if __name__ == "__main__":
    unittest.main()
