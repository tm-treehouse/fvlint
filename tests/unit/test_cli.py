# SPDX-FileCopyrightText: 2026 The fvlint Authors
# SPDX-License-Identifier: ISC
"""fvlint.cli: argument handling, the flow from netlist to report, exit codes.

The toolchain, elaboration and proof engine are faked at the module boundary;
detection, reset discovery, waivers and reporting run for real on the
committed Yosys snapshots."""

from __future__ import annotations

import json
import os
import unittest
import xml.etree.ElementTree as ET
from unittest import mock

from fvlint import __version__, cli
from fvlint.checks import FAIL, PROVEN, UNKNOWN, VACUOUS, Check, Result
from fvlint.elaborate import AssumePort
from fvlint.netlist import Netlist
from fvlint.tools import ToolError

from .support import NB, TempDirCase, captured, snapshot


class FakeTools:
    def __init__(self, abc=True, warning=None):
        self.abc = "/x/yosys-abc" if abc else None
        self.solver, self.version, self.warning = "z3", (0, 71), warning

    def version_warning(self):
        return self.warning

    def describe(self):
        return "fake toolchain"


class FakeEngine:
    """Records how the CLI drives the engine; every check gets `status`."""
    last = None

    def __init__(self, nl, tools, out, lemmas, resets, opts, assume_ports, assume_file):
        type(self).last = self
        self.nl, self.out, self.lemmas, self.resets, self.opts = nl, out, lemmas, resets, opts
        self.assume_ports, self.assume_file = assume_ports, assume_file
        self.stats = {"jobs": 7, "batches": 2, "replays": 1}
        self.proved = None
        if opts.engine == "auto":
            opts.engine = "pdr"

    env_error = None
    status = PROVEN
    boom = None

    def environment_ok(self):
        return self.env_error

    def prove_all(self, checks):
        self.proved = list(checks)
        if self.boom:
            raise self.boom
        st = self.status
        return [Result(check=c, status=st(c) if callable(st) else st, detail="fake") for c in checks]


class CliCase(TempDirCase):
    top = "snap_counters"

    def setUp(self):
        super().setUp()
        self.rtl = self.write("rtl/top.sv", "// stand-in source\n")
        self.out = os.path.join(self.tmp, "out")
        self.tools = FakeTools()
        self.elab = {"main": snapshot(self.top), "fsm": snapshot(self.top, "fsm"), "fsm_warning": None,
                     "src_base": None, "src_map": None, "assume_ports": None, "assume_file": None}
        self.elab_calls = []
        self.Engine = type("Engine", (FakeEngine,), {"last": None})     # fresh class state per test
        self.nofc, self.nofc_calls = None, []
        for p in (mock.patch.object(cli.Toolchain, "discover", staticmethod(lambda solver=None: self.tools)),
                  mock.patch.object(cli, "elaborate", self.fake_elaborate),
                  mock.patch.object(cli, "elaborate_without_full_case", self.fake_nofc),
                  mock.patch.object(cli, "Engine", self.Engine)):
            p.start()
            self.addCleanup(p.stop)

    def fake_elaborate(self, src, top, frontend, tools, out, assume):
        self.elab_calls.append((src, top, frontend, out, assume))
        if isinstance(self.elab, Exception):
            raise self.elab
        return self.elab

    def fake_nofc(self, src, top, frontend, tools, out):
        self.nofc_calls.append(top)
        return self.nofc

    def run_cli(self, *args, top=None):
        argv = ["--top", top or self.top, self.rtl, "-o", self.out, *args]
        with captured() as (out, err):
            rc = cli.main(argv)
        return rc, out.getvalue(), err.getvalue()

    def results(self):
        with open(os.path.join(self.out, "results.json")) as f:
            return json.load(f)


class Arguments(CliCase):
    def test_version(self):
        with captured() as (out, _), self.assertRaises(SystemExit) as cm:
            cli.main(["--version"])
        self.assertEqual((cm.exception.code, out.getvalue().strip()), (0, f"fvlint {__version__}"))

    def test_version_matches_the_package_metadata(self):
        import tomllib
        path = os.path.join(os.path.dirname(__file__), "..", "..", "pyproject.toml")
        with open(path, "rb") as f:
            self.assertEqual(__version__, tomllib.load(f)["project"]["version"])

    def test_top_is_required(self):
        with captured(), self.assertRaises(SystemExit) as cm:
            cli.main([self.rtl])
        self.assertEqual(cm.exception.code, 2)

    def test_no_sources(self):
        with captured() as (_, err):
            self.assertEqual(cli.main(["--top", "t"]), 2)
        self.assertIn("no source files", err.getvalue())

    def test_sources_and_filelists_reach_elaboration(self):
        fl = self.write("lists/l.f", "b.sv\n+incdir+inc\n")
        fl2 = self.write("lists/m.f", "c.sv\n")
        assume = self.write("a.sv", "")
        self.chdir(self.tmp)
        self.run_cli("-F", fl, "-f", fl2, "-I", "i1", "-D", "X=1", "-P", "W=4", "--lib", "prims.v",
                     "--frontend", "slang", "--assume", assume)
        src, top, frontend, out, a = self.elab_calls[0]
        self.assertEqual(src.files, [self.rtl, os.path.join(self.tmp, "lists", "b.sv"),   # -F: list-relative
                                     os.path.join(self.tmp, "c.sv")])                      # -f: cwd-relative
        self.assertEqual(src.incdirs, ["i1", os.path.join(self.tmp, "lists", "inc")])
        self.assertEqual((src.defines, src.params, src.libs), (["X=1"], ["W=4"], ["prims.v"]))
        self.assertEqual((top, frontend, out, a), (self.top, "slang", self.out, assume))
        self.assertTrue(os.path.isdir(self.out))

    def test_options_reach_the_engine(self):
        self.run_cli("--engine", "smtbmc", "--max-level", "5", "--no-full", "--no-cegar", "--no-vacuity",
                     "--depth", "9",
                     "--max-bmc-depth", "99", "--timeout", "12", "--pdr-timeout", "3", "--batch-cells", "10",
                     "--batch-props", "2", "-j", "3", "--uninit", "free")
        o = self.Engine.last.opts
        self.assertEqual((o.engine, o.max_level, o.try_full, o.cegar, o.vacuity, o.depth, o.max_bmc_depth),
                         ("smtbmc", 5, False, False, False, 9, 99))
        self.assertEqual((o.timeout, o.pdr_timeout, o.batch_cells, o.batch_props, o.jobs, o.uninit),
                         (12, 3, 10, 2, 3, "free"))
    def test_defaults_match_the_engine_defaults(self):
        from dataclasses import fields
        self.run_cli()
        got, want = self.Engine.last.opts, cli.Options()
        for f in fields(want):
            if f.name not in ("engine", "jobs"):                         # engine: resolved; jobs: per machine
                with self.subTest(option=f.name):
                    self.assertEqual(getattr(got, f.name), getattr(want, f.name))
        self.assertEqual(got.jobs, max(1, (os.cpu_count() or 2) // 2))
        self.assertGreaterEqual(got.jobs, 1)


class CaseStatementFlow(CliCase):
    """A case statement assigning two signals (z and w in snap_mux): listed
    and reported once, proven per signal, waived by its own id."""
    top = "snap_mux"

    def test_listed_once(self):
        rc, out, _ = self.run_cli("--list")
        ids = [ln.split()[0] for ln in out.splitlines()]
        self.assertEqual(ids.count("parallel_case:w,z"), 1)
        self.assertFalse(any("~" in i for i in ids))

    def test_proven_per_part_reported_once(self):
        self.Engine.status = staticmethod(lambda c: FAIL if c.part == "w" else PROVEN)
        rc, out, err = self.run_cli()
        self.assertIn("7 checks;", err)                                 # the statement counts once
        self.assertEqual(rc, 1)
        self.assertEqual(sorted(c.id for c in self.Engine.last.proved if c.group),
                         ["parallel_case:w,z~0", "parallel_case:w,z~1"])
        res = [r for r in self.results()["results"] if r["kind"] == "parallel_case"]
        by_id = {r["id"]: r for r in res}
        self.assertEqual(sorted(by_id), ["parallel_case:gnt", "parallel_case:w,z", "parallel_case:y"])
        self.assertEqual(by_id["parallel_case:w,z"]["status"], "FAIL")
        self.assertEqual(by_id["parallel_case:w,z"]["detail"], "fake (for w; checked for each signal it assigns: "
                                                                "z, w)")

    def test_harmless_full_case(self):
        # snap_mux's `unique case` assigns y with no default and nothing before it.
        rc, _, err = self.run_cli()
        self.assertEqual(self.nofc_calls, ["snap_mux"])
        self.assertIn("could not elaborate the design without its full_case pragmas", err)
        self.assertIn("full_case:y", [c.id for c in self.Engine.last.proved])
        # Without the pragma the default would be 'x as well (here: the same netlist): not checked.
        self.nofc = (snapshot("snap_mux"), None, None)
        self.run_cli()
        res = {r["id"]: r for r in self.results()["results"]}
        self.assertEqual(res["full_case:y"]["status"], "INFO")
        self.assertIn("the full_case pragma changes nothing", res["full_case:y"]["detail"])
        self.assertNotIn("full_case:y", [c.id for c in self.Engine.last.proved])
        # The second netlist's locations are read relative to its own Yosys directory.
        self.nofc = (snapshot("snap_mux"), os.path.join(self.tmp, "elsewhere"), None)
        self.run_cli()
        res = {r["id"]: r for r in self.results()["results"]}
        self.assertNotEqual(res["full_case:y"]["status"], "INFO")      # sources elsewhere: nothing matches
        # Not needed when there is no full_case check to decide.
        self.nofc_calls.clear()
        self.run_cli("--checks", "parallel_case")
        self.assertEqual(self.nofc_calls, [])

    def test_waived_by_statement_id(self):
        w = self.write("w.txt", "parallel_case:w,z   # reviewed\n")
        self.Engine.status = FAIL
        self.run_cli("--waivers", w)
        by_id = {r["id"]: r for r in self.results()["results"]}
        self.assertEqual(by_id["parallel_case:w,z"]["status"], "WAIVED")
        self.assertFalse([c for c in self.Engine.last.proved if c.group])


class WaiverHygiene(CliCase):
    def test_unused_waivers_are_reported(self):
        w = self.write("w.txt", "counter_overflow:mod_q   # used\n"
                                "counter_overflow:gone    # renamed since\n"
                                "fsm_trap:*               # not run with --checks\n")
        rc, _, err = self.run_cli("--waivers", w, "--checks", "counter_overflow")
        self.assertEqual(rc, 0)
        self.assertIn(f"{w}:2: waiver 'counter_overflow:gone' matches no check", err)
        self.assertNotIn("fsm_trap", err)
        self.assertEqual(self.results()["meta"]["unused_waivers"], [{"line": 2, "pattern": "counter_overflow:gone"}])

    def test_missing_waiver_file(self):
        rc, _, err = self.run_cli("--waivers", os.path.join(self.tmp, "nope.txt"))
        self.assertEqual(rc, 2)
        self.assertIn("--waivers:", err)

    def test_recheck_waived(self):
        w = self.write("w.txt", "counter_overflow:mod_q   # reviewed\ncounter_overflow:rel_q  # reviewed\n"
                                "counter_overflow:free_q  # free-running anyway\n")
        self.Engine.status = staticmethod(lambda c: FAIL if c.id == "counter_overflow:rel_q" else PROVEN)
        rc, _, err = self.run_cli("--waivers", w, "--recheck-waived")
        self.assertEqual(rc, 0)                                          # still waived: no failure
        self.assertIn("counter_overflow:mod_q", [c.id for c in self.Engine.last.proved])
        res = {r["id"]: r for r in self.results()["results"]}
        waived = ("counter_overflow:mod_q", "counter_overflow:rel_q", "counter_overflow:free_q")
        self.assertEqual({res[i]["status"] for i in waived}, {"WAIVED"})
        self.assertEqual(res["counter_overflow:mod_q"]["detail"], "waiver file: counter_overflow:mod_q (reviewed); "
                                                                   "recheck: PROVEN, waiver no longer needed: fake")
        self.assertTrue(res["counter_overflow:rel_q"]["detail"].endswith("recheck: FAIL: fake"))
        self.assertIn("recheck: INFO, waiver no longer needed: free-running", res["counter_overflow:free_q"]["detail"])
        self.assertEqual(self.results()["meta"]["unneeded_waivers"], ["counter_overflow:free_q",
                                                                      "counter_overflow:mod_q"])
        self.assertIn("waiver for counter_overflow:mod_q no longer needed", err)


class CiOutputs(CliCase):
    def test_summary_markdown(self):
        md = os.path.join(self.tmp, "summary.md")
        self.write("summary.md", "# earlier\n")
        self.Engine.status = FAIL
        w = self.write("w.txt", "counter_overflow:gone\n")
        self.run_cli("--summary-md", md, "--waivers", w)
        with open(md) as f:
            text = f.read()
        self.assertTrue(text.startswith("# earlier\n### fvlint: snap_counters\n"))   # appended
        self.assertIn("| FAIL | `counter_overflow:mod_q` |", text)
        self.assertIn("- line 1: `counter_overflow:gone`", text)
        self.assertNotIn("| PROVEN |", text)

    def test_github(self):
        self.Engine.status = FAIL
        md = os.path.join(self.tmp, "step_summary.md")
        w = self.write("w.txt", "counter_overflow:gone\n")
        with mock.patch.dict(os.environ, {"GITHUB_WORKSPACE": self.tmp, "GITHUB_STEP_SUMMARY": md}):
            rc, out, _ = self.run_cli("--github", "--waivers", w)
        self.assertEqual(rc, 1)
        ann = [ln for ln in out.splitlines() if ln.startswith("::")]
        self.assertIn("::error title=fvlint FAIL%3A counter_overflow%3Amod_q::", "\n".join(ann))
        self.assertIn("::warning title=fvlint%3A unused waiver,file=w.txt,line=1::counter_overflow:gone matches no "
                      "check", "\n".join(ann))
        with open(md) as f:
            self.assertIn("### fvlint: snap_counters", f.read())

    def test_explicit_summary_file_wins_over_the_step_summary(self):
        md, step = os.path.join(self.tmp, "mine.md"), os.path.join(self.tmp, "step.md")
        with mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": step}):
            self.run_cli("--github", "--summary-md", md)
            self.run_cli("--summary-md", md)                            # without --github: not the step summary
        self.assertTrue(os.path.exists(md))
        self.assertFalse(os.path.exists(step))

    def test_run_name_in_the_title(self):
        md = os.path.join(self.tmp, "s.md")
        self.run_cli("--summary-md", md, "--run-name", "default")
        with open(md) as f:
            self.assertTrue(f.read().startswith("### fvlint: default (snap_counters)"))


class ToolProblems(CliCase):
    def test_missing_toolchain(self):
        def boom(solver=None):
            raise ToolError("Yosys not found")
        with mock.patch.object(cli.Toolchain, "discover", staticmethod(boom)):
            rc, _, err = self.run_cli()
        self.assertEqual(rc, 2)
        self.assertIn("fvlint: Yosys not found", err)

    def test_pdr_needs_abc(self):
        self.tools.abc = None
        rc, _, err = self.run_cli("--engine", "pdr")
        self.assertEqual(rc, 2)
        self.assertIn("--engine pdr needs yosys-abc", err)

    def test_auto_engine_without_abc(self):
        self.tools.abc = None
        self.assertEqual(self.run_cli()[0], 0)

    def test_version_warning(self):
        self.tools.warning = "Yosys 0.99 has not been tested"
        rc, _, err = self.run_cli()
        self.assertEqual(rc, 0)
        self.assertIn("fvlint: warning: Yosys 0.99 has not been tested", err)

    def test_elaboration_error(self):
        self.elab = ToolError("elaboration failed:\nsyntax error")
        rc, _, err = self.run_cli()
        self.assertEqual(rc, 2)
        self.assertIn("syntax error", err)
        self.assertFalse(os.path.exists(os.path.join(self.out, "results.json")))

    def test_unknown_cells_and_fsm_warnings(self):
        b = NB()
        b.input("clk")
        b.cell("u", "$frobnicate", {})
        b.cell("v", "$zap", {})
        p = self.write_json("frob.json", b.data("frob"))
        self.elab.update(main=p, fsm=None, fsm_warning="FSM extraction failed in Yosys")
        rc, _, err = self.run_cli(top="frob")
        self.assertEqual(rc, 0)
        self.assertIn("cell types not modelled by fvlint are cut (treated as free): $frobnicate, $zap", err)
        self.assertIn("warning: FSM extraction failed in Yosys", err)


class Environment(CliCase):
    def test_assumption_ports_bind_to_inputs_and_nets(self):
        nl = Netlist.load(snapshot("snap_counters"), "snap_counters")
        self.elab["assume_ports"] = {"en": AssumePort("input", 1, "en"),
                                     "q": AssumePort("input", 4, "u_sub.q"),            # fvlint_net attribute
                                     "u_sub.en": AssumePort("input", 1, "u_sub.en"),    # escaped identifier
                                     "o": AssumePort("input", 32, "o")}                 # a top-level output
        self.assertEqual(self.run_cli()[0], 0)
        self.assertEqual(self.Engine.last.assume_ports,
                         {"en": nl.ports["en"]["bits"], "q": nl.netnames["u_sub.q"]["bits"],
                          "u_sub.en": nl.netnames["u_sub.en"]["bits"], "o": nl.ports["o"]["bits"]})

    def test_assumption_ports_that_dont_fit(self):
        cases = [
            ({"x": AssumePort("output", 1, "en")}, "port x of fvlint_assumptions is an output"),
            ({"q": AssumePort("input", 4, "u_sub.qq")}, "port q: snap_counters has no input or net named u_sub.qq "
                                                        "(did you mean u_sub.q"),
            ({"z": AssumePort("input", 1, "zzzz")}, "port z: snap_counters has no input or net named zzzz. "),
            ({"q": AssumePort("input", 3, "u_sub.q")}, "port q is 3 bit(s) wide, u_sub.q is 4"),
            ({"t": AssumePort("input", 6, "$0\\acc[5:0]")},                                  # a hidden net
             "port t: snap_counters has no input or net named $0\\acc[5:0]."),
        ]
        for ports, msg in cases:
            with self.subTest(ports=ports):
                self.elab["assume_ports"] = ports
                rc, _, err = self.run_cli()
                self.assertEqual(rc, 2)
                self.assertIn("fvlint: --assume: " + msg, err)
                self.assertIn("by its fvlint_net attribute, else by its own name", err)
        self.elab["assume_ports"] = {"a": AssumePort("output", 1, "en"), "b": AssumePort("input", 2, "en")}
        err = self.run_cli()[2]
        self.assertIn("is an output; assumptions only read the design; port b is 2 bit(s) wide, en is 1.", err)
        self.elab["assume_ports"] = {"x": AssumePort("output", 1, "nope")}          # one error per port
        err = self.run_cli()[2]
        self.assertIn("port x of fvlint_assumptions is an output; assumptions only read the design. ", err)
        self.assertNotIn("nope", err)
        self.elab["assume_ports"] = {"s": AssumePort("input", 1, "u_sub.x")}        # 4 near names: the 3 nearest
        err = self.run_cli()[2]
        self.assertEqual(err.count("(did you mean "), 1)
        self.assertEqual(err.split("(did you mean ")[1].split("?)")[0].count(", "), 2)

    def test_reset_options(self):
        rc, _, err = self.run_cli("--reset", "nope")
        self.assertEqual(rc, 2)
        self.assertIn("--reset port 'nope' is not an input", err)
        rc, _, err = self.run_cli("--reset", "rst:0", "--reset-cycles", "4", "--reset-anytime")
        r = self.Engine.last.resets
        self.assertEqual((r.primary.name, r.primary.active, r.cycles, r.anytime), ("rst", 0, 4, True))
        self.assertIn("reset: rst (active 0, held 4 cycle(s))", err)
        rc, _, err = self.run_cli("--no-reset")
        self.assertIn("reset: none;", err)
        self.assertIsNone(self.Engine.last.resets.primary)
        self.assertEqual(self.results()["meta"]["reset"], None)

    def test_unsatisfiable_environment(self):
        self.Engine.env_error = "the environment is unsatisfiable"
        rc, out, _ = self.run_cli()
        self.assertEqual(rc, 1)
        self.assertIsNone(self.Engine.last.proved)
        statuses = {r["id"]: r["status"] for r in self.results()["results"]}
        self.assertEqual(statuses.pop("counter_overflow:free_q"), "INFO")    # preset, needs no proof
        self.assertEqual(set(statuses.values()), {"ERROR"})
        self.assertEqual(len(statuses), 6)


class Flow(CliCase):
    def test_list(self):
        rc, out, err = self.run_cli("--list")
        self.assertEqual(rc, 0)
        ids = [ln.split()[0] for ln in out.splitlines()]
        self.assertIn("counter_overflow:mod_q", ids)
        self.assertEqual(len(ids), 7)
        self.assertIsNone(self.Engine.last)                              # no engine for --list
        self.assertFalse(os.path.exists(os.path.join(self.out, "results.json")))
        self.assertIn("top snap_counters, 41 cells, 7 checks", err)

    def test_presets_waivers_and_proofs(self):
        w = self.write("w.txt", "counter_overflow:mod_q   # reviewed\n")
        rc, out, _ = self.run_cli("--waivers", w, "-v")
        self.assertEqual(rc, 0)
        res = {r["id"]: r for r in self.results()["results"]}
        self.assertEqual(res["counter_overflow:mod_q"]["status"], "WAIVED")
        self.assertEqual(res["counter_overflow:mod_q"]["waiver"], "waiver file: counter_overflow:mod_q (reviewed)")
        self.assertEqual(res["counter_overflow:free_q"]["status"], "INFO")       # preset: never proved
        self.assertEqual(res["counter_overflow:free_q"]["reason"], "free_running")
        self.assertIsNone(res["counter_overflow:mod_q"]["reason"])
        self.assertIn("free-running", res["counter_overflow:free_q"]["detail"])
        proved = sorted(c.id for c in self.Engine.last.proved)
        self.assertEqual(len(proved), 5)
        self.assertNotIn("counter_overflow:mod_q", proved)
        self.assertNotIn("counter_overflow:free_q", proved)
        self.assertIn("counter_overflow:mod_q", out)                    # -v shows waived checks

    def test_horizon(self):
        # Three counters of the snapshot can't wrap in fewer than 16 cycles.
        bounded = ["counter_overflow:mod_q", "counter_overflow:rel_q", "counter_overflow:u_sub.q"]
        for horizon, info in (("16", bounded), ("2^4", bounded), ("17", []), ("0", [])):
            with self.subTest(horizon=horizon):
                self.run_cli("--horizon", horizon)
                res = {r["id"]: r for r in self.results()["results"]}
                self.assertEqual(sorted(i for i in bounded if res[i]["status"] == "INFO"), info)
                self.assertEqual(sorted(i for i in bounded if res[i]["reason"] == "horizon"), info)
                for i in info:
                    self.assertEqual(res[i]["detail"], "can't wrap in fewer than 16 cycles, beyond the --horizon "
                                                       "of 16; not checked")
                    self.assertNotIn(i, [c.id for c in self.Engine.last.proved])
        self.run_cli()                                                   # default: 2^60
        self.assertEqual(len(self.Engine.last.proved), 6)
        self.assertEqual(self.results()["meta"]["horizon"], 1 << 60)

    def test_unknown_counters_say_how_far_a_wrap_is(self):
        self.Engine.status = UNKNOWN
        self.run_cli()
        res = {r["id"]: r["detail"] for r in self.results()["results"]}
        self.assertEqual(res["counter_overflow:mod_q"], "fake; a wrap needs at least 16 cycles from reset, so "
                                                        "`--horizon 16` or less would accept it")
        self.assertEqual(res["counter_underflow:down_q"], "fake")       # no bound known

    def test_horizon_suggestion_can_be_pasted_back(self):
        for n in (16, 999_999, (1 << 20) - 1, 1 << 20, (1 << 32) + 1, 1 << 64):
            with self.subTest(n=n):
                c = Check("counter_overflow", "q", "", "", min_cycles=n)
                r = Result(check=c, status=UNKNOWN, detail="d")
                cli.explain_unknown([r], 1 << 60)
                value = r.detail.split("`--horizon ")[1].split("`")[0]
                horizon = cli.cycles_arg(value)
                self.assertLessEqual(horizon, n)                         # it accepts this counter
                self.assertGreater(2 * horizon, n)                       # and is not much below
                c.preset = None
                cli.apply_horizon([c], horizon)
                self.assertEqual(c.preset, "INFO")
        self.assertEqual(cli.horizon_value((1 << 20) - 1), "1048575")
        self.assertEqual(cli.horizon_value((1 << 32) + 1), "2^32")

    def test_horizon_value(self):
        for n, want in ((16, "16"), ((1 << 20) - 1, "1048575"), (1 << 20, "2^20"), ((1 << 33) + 5, "2^33")):
            self.assertEqual(cli.horizon_value(n), want)
            self.assertLessEqual(cli.cycles_arg(want), n)                # pasted back: accepts the counter

    def test_cycles_arg(self):
        self.assertEqual(cli.cycles_arg("1000"), 1000)
        self.assertEqual(cli.cycles_arg("1_000"), 1000)
        self.assertEqual(cli.cycles_arg("2^48"), 1 << 48)
        self.assertEqual(cli.cycles_arg("2 ** 10"), 1024)
        for bad in ("-5", "lots", "2^x", ""):
            with self.subTest(bad=bad), self.assertRaises(cli.argparse.ArgumentTypeError):
                cli.cycles_arg(bad)
        self.assertEqual(cli.build_parser().parse_args(["--top", "t"]).horizon, 1 << 60)

    def test_check_selection(self):
        self.run_cli("--checks", "counter_underflow, ")
        self.assertEqual(sorted(c.id for c in self.Engine.last.proved),
                         ["counter_underflow:acc", "counter_underflow:down_q"])

    def test_unknown_check_kinds_are_an_error(self):
        # A typo used to select nothing and report a clean run.
        rc, _, err = self.run_cli("--checks", "counter_overfow,index_range")
        self.assertEqual(rc, 2)
        self.assertIn("unknown check kind(s) counter_overfow", err)
        self.assertIsNone(self.Engine.last)

    # Spelled out here, not read back from cli.KINDS: a misspelt entry there
    # would make that kind unselectable while a loop over KINDS still passes.
    ALL_KINDS = ["counter_overflow", "counter_underflow", "parallel_case", "full_case", "index_range",
                 "shift_range", "div_zero", "truncation", "mem_addr", "fifo_overflow", "fifo_underflow", "handshake",
                 "cdc_unsync", "cdc_gray", "fsm_unreachable", "fsm_trap", "fsm_reset", "fsm_summary", "dead_branch"]

    def test_every_check_kind_is_accepted(self):
        self.assertEqual(cli.KINDS, self.ALL_KINDS)
        for kind in self.ALL_KINDS:
            with self.subTest(kind=kind):
                self.assertNotEqual(self.run_cli("--checks", kind)[0], 2)
        self.assertNotEqual(self.run_cli("--checks", ",".join(self.ALL_KINDS))[0], 2)   # all of them at once

    def test_every_option_choice_is_accepted(self):
        p = cli.build_parser()
        expected = {"--frontend": ["yosys", "slang"], "--uninit": ["zero", "free"],
                    "--engine": ["auto", "pdr", "smtbmc"], "--fail-on": ["fail", "vacuous", "unknown"]}
        self.assertEqual({a.option_strings[-1]: a.choices for a in p._actions if a.choices}, expected)
        for option, choices in expected.items():
            for choice in choices:
                with self.subTest(option=option, choice=choice):
                    dest = option[2:].replace("-", "_")
                    self.assertEqual(getattr(p.parse_args(["--top", "t", option, choice]), dest), choice)
        args = p.parse_args(["--top", "t"])
        self.assertEqual((args.frontend, args.uninit, args.engine, args.fail_on, args.out),
                         ("yosys", "zero", "auto", "vacuous", "fvlint_out"))

    def test_default_jobs_is_half_the_cpus(self):
        for cpus, jobs in ((8, 4), (3, 1), (None, 1)):
            with self.subTest(cpus=cpus), mock.patch.object(cli.os, "cpu_count", return_value=cpus):
                self.assertEqual(cli.build_parser().parse_args(["--top", "t"]).jobs, jobs)

    def test_lemmas_include_fsm_lemmas(self):
        self.top = "snap_fsm"
        self.elab.update(main=snapshot("snap_fsm"), fsm=snapshot("snap_fsm", "fsm"))
        rc, _, _ = self.run_cli()
        self.assertEqual(rc, 1)                                         # preset FAIL: unreachable state
        lemmas = self.Engine.last.lemmas
        self.assertEqual([lm.checker for lms in lemmas.values() for lm in lms], ["fvl_member"])
        statuses = {r["id"]: r["status"] for r in self.results()["results"]}
        self.assertEqual(statuses["fsm_unreachable:st=2'b11"], "FAIL")
        self.assertIsNone(self.Engine.last.proved)                     # FSM checks need no proof

    def test_internal_error_keeps_the_report(self):
        self.Engine.boom = RuntimeError("kaput")
        rc, _, _ = self.run_cli()
        self.assertEqual(rc, 1)
        errs = [r for r in self.results()["results"] if r["status"] == "ERROR"]
        self.assertEqual(len(errs), 6)
        self.assertTrue(all("internal error: RuntimeError('kaput')" == r["detail"] for r in errs))

    def test_outputs_and_meta(self):
        rc, out, err = self.run_cli()
        d = self.results()
        self.assertEqual(d["meta"]["top"], "snap_counters")
        self.assertEqual((d["meta"]["engine"], d["meta"]["solver"], d["meta"]["yosys"]), ("pdr", "z3", "0.71"))
        self.assertEqual((d["meta"]["reset"], d["meta"]["reset_cycles"], d["meta"]["derived_resets"]), ("rst", 1, []))
        self.assertEqual((d["meta"]["jobs"], d["meta"]["batches"], d["meta"]["replays"]), (7, 2, 1))
        self.assertTrue(0 <= d["meta"]["elapsed_s"] < 60)
        self.assertEqual((d["meta"]["version"], d["meta"]["uninit"], d["meta"]["max_level"]), (__version__, "zero", 3))
        self.assertEqual(ET.parse(os.path.join(self.out, "junit.xml")).getroot().get("tests"), "7")
        self.assertTrue(out.startswith("fvlint: 7 checks: 1 info, 6 proven"))
        self.assertIn("7 solver jobs, engine pdr", err)
        j, x = os.path.join(self.tmp, "r.json"), os.path.join(self.tmp, "r.xml")
        self.run_cli("--json", j, "--junit", x)
        self.assertTrue(os.path.exists(j) and os.path.exists(x))

    def test_exit_codes(self):
        cases = [(PROVEN, None, 0), (UNKNOWN, None, 0), (UNKNOWN, "unknown", 1), (VACUOUS, None, 1),
                 (VACUOUS, "fail", 0), (VACUOUS, "unknown", 1), (FAIL, "fail", 1)]
        for status, fail_on, want in cases:
            with self.subTest(status=status, fail_on=fail_on):
                self.Engine.status = status
                rc, _, _ = self.run_cli(*(["--fail-on", fail_on] if fail_on else []))
                self.assertEqual(rc, want)

    def test_one_failure_is_enough(self):
        self.Engine.status = staticmethod(lambda c: FAIL if c.target == "acc" else PROVEN)
        self.assertEqual(self.run_cli("--fail-on", "fail")[0], 1)


class DeadBranches(CliCase):
    top = "snap_branches"

    def kinds(self):
        return sorted({c.kind for c in self.Engine.last.proved})

    def test_opt_in(self):
        self.run_cli()
        self.assertNotIn("dead_branch", self.kinds())
        self.run_cli("--dead-branches")
        self.assertIn("dead_branch", self.kinds())
        self.assertIn("counter_overflow", self.kinds())
        self.run_cli("--checks", "dead_branch")
        self.assertEqual(self.kinds(), ["dead_branch"])
        self.run_cli("--checks", "counter_overflow", "--dead-branches")
        self.assertEqual(self.kinds(), ["counter_overflow", "dead_branch"])
        self.assertEqual(cli.DEFAULT_KINDS, [k for k in self.ALL_KINDS if k != "dead_branch"])

    ALL_KINDS = Flow.ALL_KINDS

    def test_verdicts(self):
        # The engine proves a reachability property (dead) or finds a trace (live).
        self.Engine.status = staticmethod(lambda c: PROVEN if c.target in ("n==3'd7", "a") else FAIL)
        rc, out, _ = self.run_cli("--checks", "dead_branch")
        self.assertEqual(rc, 0)                                          # a dead branch is a WARN
        res = {r["id"]: r for r in self.results()["results"]}
        self.assertEqual(res["dead_branch:n==3'd7"]["status"], "WARN")
        self.assertEqual(res["dead_branch:n==3'd7"]["detail"], "dead: `n == 3'd7` never holds after reset; fake")
        self.assertEqual(res["dead_branch:n==3'd7"]["condition"], "n == 3'd7")
        self.assertEqual(res["dead_branch:go"]["status"], "PROVEN")
        self.assertTrue(res["dead_branch:go"]["detail"].startswith("live: taken at step None"))
        self.assertNotIn("dead_branch:rst_n", res)                      # the reset is no branch
        self.assertIn("WARN  dead_branch:a        snap_branches.sv:32", out)
        self.assertEqual(self.run_cli("--checks", "dead_branch", "--fail-on", "unknown")[0], 0)

    def test_reset_is_pinned_inactive(self):
        self.run_cli("--dead-branches")
        ids = {c.id for c in self.Engine.last.proved}
        self.assertNotIn("dead_branch:rst_n", ids)
        self.run_cli("--dead-branches", "--no-reset")
        self.assertIn("dead_branch:rst_n", {c.id for c in self.Engine.last.proved})

    def test_waived_and_rechecked(self):
        w = self.write("w.txt", "dead_branch:n==3'd7   # defensive\n")
        self.Engine.status = PROVEN
        self.run_cli("--checks", "dead_branch", "--waivers", w)
        res = {r["id"]: r for r in self.results()["results"]}
        self.assertEqual(res["dead_branch:n==3'd7"]["status"], "WAIVED")
        _, _, err = self.run_cli("--checks", "dead_branch", "--waivers", w, "--recheck-waived")
        res = {r["id"]: r for r in self.results()["results"]}
        self.assertIn("recheck: WARN", res["dead_branch:n==3'd7"]["detail"])
        self.assertNotIn("no longer needed", err)
        self.Engine.status = FAIL                                         # live: the waiver can go
        _, _, err = self.run_cli("--checks", "dead_branch", "--waivers", w, "--recheck-waived")
        self.assertIn("waiver for dead_branch:n==3'd7 no longer needed", err)

    def test_unused_waivers_for_dead_branches_only_when_they_ran(self):
        w = self.write("w.txt", "dead_branch:gone\n")
        _, _, err = self.run_cli("--waivers", w)
        self.assertNotIn("matches no check", err)
        _, _, err = self.run_cli("--waivers", w, "--dead-branches")
        self.assertIn("waiver 'dead_branch:gone' matches no check", err)


class Fifos(CliCase):
    """The FIFO detector is faked: its checks join the others, and the
    pointers it names have their counter checks settled."""

    def test_wiring(self):
        calls = []
        fifo = Check("fifo_overflow", "mem", "a.v:1", "d", checker="fvl_fifo")

        def fake(nl, inactive):
            calls.append(inactive)
            return [fifo], {nl.driver[nl.netnames["acc"]["bits"][0]].cell}   # acc's register as a pointer
        with mock.patch.object(cli, "detect_fifos", fake):
            self.run_cli()
            self.assertEqual(len(calls), 1)
            self.assertEqual(list(calls[0].values()), [0])                 # rst inactive
            res = {r["id"]: r for r in self.results()["results"]}
            self.assertIn("fifo_overflow:mem", res)
            self.assertEqual((res["counter_overflow:acc"]["status"], res["counter_overflow:acc"]["reason"]),
                             ("INFO", "fifo_pointer"))
            self.assertEqual(res["counter_underflow:acc"]["status"], "PROVEN")
            self.run_cli("--checks", "counter_overflow")
            self.assertEqual(len(calls), 1)                                # not asked for: not looked for
            self.run_cli("--checks", "fifo_underflow")
            self.assertEqual(len(calls), 2)
            self.run_cli("--checks", "fifo_overflow")
            self.assertEqual(len(calls), 3)


class Handshakes(CliCase):
    def test_option(self):
        calls = []

        def fake(nl, explicit):
            calls.append(list(explicit))
            return []
        with mock.patch.object(cli, "detect_handshakes", fake):
            self.run_cli("--handshake", "push,accept,word", "--handshake", "a,b")
            self.assertEqual(calls[-1], [("push", "accept", ["word"]), ("a", "b", [])])
            self.run_cli("--checks", "counter_overflow")
            self.assertEqual(len(calls), 1)                                # not asked for: not looked for
        rc, _, err = self.run_cli("--handshake", "push")
        self.assertEqual(rc, 2)
        self.assertIn("fvlint: --handshake 'push': give VALID,READY[,DATA...]", err)
        n = len(self.elab_calls)
        self.run_cli("--handshake", "x")
        self.assertEqual(len(self.elab_calls), n)                          # before any work


class ClockDomains(CliCase):
    def test_only_when_asked_for(self):
        calls = []

        def fake(nl, reset_bits):
            calls.append(list(reset_bits))
            return []
        with mock.patch.object(cli, "detect_cdc", fake):
            self.run_cli()
            self.run_cli("--checks", "cdc_unsync")
            self.run_cli("--checks", "cdc_gray")
            self.assertEqual(len(calls), 3)
            self.run_cli("--checks", "counter_overflow,handshake")
            self.assertEqual(len(calls), 3)                                # not asked for: not looked for


class Baselines(CliCase):
    """--baseline / --update-baseline on snap_counters, where the acc checks fail."""

    def setUp(self):
        super().setUp()
        self.Engine.status = staticmethod(lambda c: FAIL if c.target == "acc" else PROVEN)
        self.base = os.path.join(self.tmp, "fvlint", "baseline.json")

    def baseline(self, findings):
        return self.write_json("fvlint/baseline.json", {"fvlint_baseline": 1, "top": self.top, "findings": findings})

    def test_record_then_compare(self):
        self.chdir(self.tmp)                                            # paths are shown relative to it
        rc, _, err = self.run_cli("--baseline", self.base, "--update-baseline")
        self.assertEqual(rc, 0)                                         # every finding is known now
        self.assertIn("fvlint: baseline fvlint/baseline.json updated: 2 finding(s), 2 added, 0 removed", err)
        with open(self.base) as f:
            data = json.load(f)
        self.assertEqual(data, {"fvlint_baseline": 1, "top": "snap_counters", "findings": {
            "counter_overflow:acc": "FAIL", "counter_underflow:acc": "FAIL"}})
        meta = self.results()["meta"]["baseline"]
        self.assertEqual({k: meta[k] for k in ("updated", "gone", "fixed", "lines", "known", "new")},
                         {"updated": True, "gone": [], "fixed": [], "lines": {}, "known": 2, "new": 0})
        self.assertIn("--baseline FILE", cli.build_parser().format_help())
        rc, out, err = self.run_cli("--baseline", self.base)
        self.assertEqual(rc, 0)
        self.assertNotIn("warning", err)
        self.assertIn(": 2 known findings, 0 new", out)
        self.assertIn("(in baseline) ", out)
        meta = self.results()["meta"]["baseline"]
        self.assertEqual({k: meta[k] for k in ("known", "new", "gone", "fixed", "updated")},
                         {"known": 2, "new": 0, "gone": [], "fixed": [], "updated": False})
        self.assertTrue(meta["file"].endswith("baseline.json"))
        res = {r["id"]: r["baseline"] for r in self.results()["results"]}
        self.assertEqual(res["counter_overflow:acc"], "FAIL")
        self.assertIsNone(res["counter_underflow:down_q"])

    def test_new_and_worse_findings_fail(self):
        self.baseline({"counter_overflow:acc": "FAIL", "counter_underflow:acc": "UNKNOWN"})
        rc, out, _ = self.run_cli("--baseline", self.base)
        self.assertEqual(rc, 1)                                         # UNKNOWN before, FAIL now
        self.assertIn(": 1 known finding, 1 new", out)
        res = {r["id"]: r["baseline"] for r in self.results()["results"]}
        self.assertEqual((res["counter_overflow:acc"], res["counter_underflow:acc"]), ("FAIL", None))

    def test_known_unknowns_with_fail_on_unknown(self):
        self.Engine.status = staticmethod(lambda c: UNKNOWN if c.target == "acc" else PROVEN)
        self.assertEqual(self.run_cli("--fail-on", "unknown")[0], 1)
        self.baseline({"counter_overflow:acc": "UNKNOWN", "counter_underflow:acc": "FAIL"})
        self.assertEqual(self.run_cli("--fail-on", "unknown", "--baseline", self.base)[0], 0)
        self.assertEqual(self.run_cli("--fail-on", "unknown", "--baseline", self.results_path())[0], 0)

    def results_path(self):
        p = os.path.join(self.tmp, "earlier.json")
        with open(os.path.join(self.out, "results.json")) as f, open(p, "w") as g:
            g.write(f.read())
        return p

    def test_out_of_date_entries(self):
        self.baseline({"counter_overflow:acc": "FAIL", "counter_underflow:acc": "FAIL",
                       "counter_overflow:gone": "FAIL", "counter_underflow:down_q": "WARN", "fsm_trap:x": "WARN"})
        rc, _, err = self.run_cli("--baseline", self.base, "--checks", "counter_overflow,counter_underflow")
        self.assertEqual(rc, 0)
        self.assertIn("baseline entry counter_overflow:gone matches no check", err)
        self.assertIn("baseline entry counter_underflow:down_q is no finding now", err)
        self.assertNotIn("fsm_trap:x", err)                             # its kind did not run
        meta = self.results()["meta"]["baseline"]
        self.assertEqual((meta["gone"], meta["fixed"]), (["counter_overflow:gone"], ["counter_underflow:down_q"]))
        self.assertEqual(meta["lines"], {"counter_overflow:gone": 1, "counter_underflow:down_q": 1})
        # Updating with --checks keeps the entries of other kinds.
        self.run_cli("--baseline", self.base, "--checks", "counter_overflow,counter_underflow", "--update-baseline")
        with open(self.base) as f:
            self.assertEqual(json.load(f)["findings"], {"counter_overflow:acc": "FAIL", "counter_underflow:acc": "FAIL",
                                                        "fsm_trap:x": "WARN"})
        self.assertEqual(self.results()["meta"]["baseline"]["gone"], [])

    def test_ci_outputs(self):
        self.baseline({"counter_overflow:acc": "FAIL", "counter_overflow:gone": "FAIL"})
        summary = os.path.join(self.tmp, "summary.md")
        os.environ["GITHUB_WORKSPACE"] = self.tmp
        self.addCleanup(os.environ.pop, "GITHUB_WORKSPACE", None)
        rc, out, _ = self.run_cli("--baseline", self.base, "--github", "--summary-md", summary)
        self.assertEqual(rc, 1)
        self.assertIn("::notice title=fvlint FAIL (in baseline)%3A counter_overflow%3Aacc", out)
        self.assertIn("::error title=fvlint FAIL%3A counter_underflow%3Aacc", out)
        self.assertRegex(out, r"::warning title=fvlint%3A baseline out of date,file=fvlint/baseline.json,line=\d+::"
                              r"counter_overflow:gone matches no check")
        with open(summary) as f:
            md = f.read()
        self.assertIn("| FAIL (baseline) | `counter_overflow:acc` |", md)
        self.assertIn("- `counter_overflow:gone`: no such check any more", md)
        junit = ET.parse(os.path.join(self.out, "junit.xml")).getroot()
        self.assertEqual((junit.get("failures"), junit.get("skipped")), ("1", "1"))

    def test_errors(self):
        rc, _, err = self.run_cli("--update-baseline")
        self.assertEqual(rc, 2)
        self.assertIn("--update-baseline needs --baseline FILE", err)
        rc, _, err = self.run_cli("--baseline", self.base)
        self.assertEqual(rc, 2)
        self.assertIn("fvlint: --baseline: ", err)
        self.assertIn("No such file", err)
        self.write("fvlint/baseline.json", "{")
        rc, _, err = self.run_cli("--baseline", self.base)
        self.assertEqual((rc, "not valid JSON" in err), (2, True))
        self.assertEqual(self.elab_calls, [])                            # before any work
        self.assertEqual(self.run_cli("--baseline", self.base, "--update-baseline")[0], 2)

    def test_listing_ignores_the_baseline_but_checks_it(self):
        self.baseline({})
        self.assertEqual(self.run_cli("--baseline", self.base, "--list")[0], 0)


if __name__ == "__main__":
    unittest.main()
