# SPDX-FileCopyrightText: 2026 The fvlint Authors
# SPDX-License-Identifier: ISC
"""fvlint.cdc: clock roots, crossings, synchronizers and Gray-coded buses."""

from __future__ import annotations

import unittest

from fvlint.cdc import GRAY, clock_root, detect_cdc
from fvlint.checks import WARN

from .support import NB


class Domains(NB):
    """A builder with two clock inputs."""

    def __init__(self):
        super().__init__()
        self.ca, self.cb = self.input("clk_a")[0], self.input("clk_b")[0]

    def reg(self, name, d, clk, **kw):
        q = self.net(name, self.new(len(d)))
        self.ff(d, clk, q=q, **kw)
        return q


class ClockRoots(unittest.TestCase):
    def test_roots(self):
        b = Domains()
        en_l = b.new(1)
        b.cell(None, "$dlatch", {"D": b.input("en"), "EN": [b.ca], "Q": en_l}, {"WIDTH": 1, "EN_POLARITY": 0})
        gated = b.op("$and", A=[b.ca], B=en_l)                    # a clock gate
        inverted = b.op("$not", A=gated)
        div = b.reg("div", b.op("$not", A=b.new(1)), b.ca)        # a divided clock
        div_gated = b.op("$and", A=div, B=en_l)
        other = b.op("$add", A=[b.ca], B=[b.cb])                  # not clock logic
        nl = b.build()
        self.assertEqual(clock_root(nl, b.ca), b.ca)
        self.assertEqual(clock_root(nl, gated[0]), b.ca)
        self.assertEqual(clock_root(nl, inverted[0]), b.ca)
        self.assertEqual(clock_root(nl, div[0]), div[0])
        self.assertEqual(clock_root(nl, div_gated[0]), div_gated[0])   # its inputs: a register and a latch
        self.assertEqual(clock_root(nl, other[0]), other[0])
        self.assertEqual(clock_root(nl, "1"), "1")
        self.assertEqual(clock_root(nl, gated[0], depth=0), gated[0])
        lone = b.new(1)
        self.assertEqual(clock_root(b.build(), lone[0]), lone[0])                 # undriven

    def test_sense(self):
        b = Domains()
        en = b.input("en")
        gated = b.op("$and", A=[b.ca], B=en)
        inverted = b.op("$not", A=gated)
        twice = b.op("$not", A=inverted)
        muxed = b.op("$xor", A=[b.ca], B=en)
        undriven = b.new(1)
        nl = b.build()
        self.assertEqual(clock_root(nl, b.ca, sense=True), (b.ca, False))
        self.assertEqual(clock_root(nl, gated[0], sense=True), (b.ca, False))
        self.assertEqual(clock_root(nl, inverted[0], sense=True), (b.ca, True))
        self.assertEqual(clock_root(nl, twice[0], sense=True), (b.ca, False))
        self.assertEqual(clock_root(nl, muxed[0], sense=True), (b.ca, None))
        self.assertEqual(clock_root(nl, undriven[0], sense=True), (undriven[0], False))

    def test_a_loop_ends(self):
        b = Domains()
        x = b.new(1)
        y = b.op("$and", A=x, B=[b.ca])
        b.cell(None, "$or", {"A": y, "B": y, "Y": x}, {"Y_WIDTH": 1})
        self.assertIn(clock_root(b.build(), x[0]), (x[0], y[0], b.ca))


class Crossings(unittest.TestCase):
    def test_one_clock_nothing(self):
        b = Domains()
        a = b.reg("a", b.input("d"), b.ca)
        b.reg("q", a, b.ca)
        self.assertEqual(detect_cdc(b.build()), [])

    def test_synchronized(self):
        b = Domains()
        a = b.reg("a", b.input("d"), b.ca)
        s1 = b.reg("s1", a, b.cb)
        s2 = b.reg("s2", s1, b.cb)
        b.output("o", s2)
        self.assertEqual(detect_cdc(b.build()), [])

    def test_unsynchronized(self):
        b = Domains()
        a = b.reg("a", b.input("d"), b.ca)
        a2 = b.reg("a2", b.input("e"), b.ca)
        b.reg("q", b.op("$and", A=a, B=a2), b.cb)                 # through logic
        p = b.reg("p", a, b.cb)                                    # direct, but p goes to logic
        b.output("o", b.op("$not", A=p))
        checks = detect_cdc(b.build())
        self.assertEqual([(c.id, c.preset) for c in checks], [("cdc_unsync:q", WARN), ("cdc_unsync:p", WARN)])
        self.assertEqual(checks[0].detail, "reads a, a2 from another clock domain without a synchronizer (two "
                                           "registers, nothing between them)")
        self.assertEqual(checks[0].desc, "q reads other clock domains only through synchronizers")

    def test_many_sources_and_controls(self):
        b = Domains()
        srcs = [b.reg(f"a{i}", b.input(f"d{i}"), b.ca) for i in range(5)]
        x = srcs[0]
        for s in srcs[1:]:
            x = b.op("$or", A=x, B=s)
        b.reg("q", x, b.cb)
        en = b.reg("en_a", b.input("e"), b.ca)
        b.reg("r", b.input("v"), b.cb, en=en[0])                    # an enable from domain A
        checks = {c.target: c for c in detect_cdc(b.build())}
        self.assertTrue(checks["q"].detail.startswith("reads a0, a1, a2 and 2 more from another clock domain"))
        self.assertTrue(checks["r"].detail.startswith("reads en_a from"))

    def test_resets_inputs_and_waivers(self):
        b = Domains()
        rst_a = b.reg("rst_a", b.input("rst"), b.ca)              # a synchronized reset of domain A
        b.reg("q", b.input("d"), b.cb, srst=rst_a[0])
        self.assertEqual(detect_cdc(b.build(), reset_bits=rst_a), [])
        self.assertEqual([c.id for c in detect_cdc(b.build())], ["cdc_unsync:q"])
        b = Domains()
        b.reg("a", b.input("d"), b.ca)
        b.reg("q", b.input("x"), b.cb, )                          # a top-level input: no domain
        self.assertEqual(detect_cdc(b.build()), [])
        b = Domains()
        a = b.reg("a", b.input("d"), b.ca)
        q = b.net("q", b.new(1), fvlint_waive="cdc_unsync")
        b.ff(b.op("$not", A=a), b.cb, q=q)
        self.assertEqual(detect_cdc(b.build())[0].waive_attr, "cdc_unsync")

    def test_constant_clock_and_memories(self):
        b = Domains()
        a = b.reg("a", b.input("d"), b.ca)
        b.reg("q", a, "0")                                         # no clock at all
        b.reg("p", b.input("x"), b.cb)
        self.assertEqual(detect_cdc(b.build()), [])


class Gray(unittest.TestCase):
    def bus(self, width=3, neg=False, fanout=False, b=None):
        b = b or Domains()
        c = b.reg("cnt", b.input("d", width), b.ca, clk_pol=0 if neg else 1)
        s1 = b.reg("s1", c, b.cb)
        b.reg("s2", s1, b.cb)
        if fanout:
            b.reg("s3", s1[:1], b.ca)                              # the first stage also feeds domain A
        return b, c

    def test_a_synchronized_bus(self):
        b, c = self.bus()
        (chk,) = detect_cdc(b.build())
        self.assertEqual((chk.id, chk.checker, chk.params, chk.anchors[0][:4]),
                         ("cdc_gray:cnt", GRAY, {"W": 3}, "$dff"))
        self.assertEqual(chk.ports, {"clk": [b.ca], "q": c})
        self.assertEqual((chk.depth_hint, chk.preset), (8, None))
        self.assertEqual(chk.desc, "cnt changes at most one of the 3 bits that cross to another clock domain per clock")

    def test_not_a_bus(self):
        b, _ = self.bus(width=1)
        self.assertEqual(detect_cdc(b.build()), [])                 # one bit: nothing to mix
        b, _ = self.bus(neg=True)
        self.assertEqual(detect_cdc(b.build()), [])                 # a falling-edge source
        b, _ = self.bus(fanout=True)
        ids = [c.id for c in detect_cdc(b.build())]
        self.assertIn("cdc_unsync:s1", ids)                         # s1[0] is no synchronizer stage now
        self.assertIn("cdc_gray:cnt", ids)                          # (its other two bits still are)

    def test_wide_bus_depth(self):
        b, _ = self.bus(width=8)
        self.assertEqual(detect_cdc(b.build())[0].depth_hint, 64)


class Checkers(unittest.TestCase):
    def test_the_checkers_exist(self):
        from fvlint.handshake import HANDSHAKE
        from fvlint.sby import CHECKERS_V
        for name in (GRAY, HANDSHAKE):
            with self.subTest(name=name):
                self.assertIn(f"module {name} #(", CHECKERS_V)


if __name__ == "__main__":
    unittest.main()
