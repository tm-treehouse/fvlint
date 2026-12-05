<!--
SPDX-FileCopyrightText: 2026 The fvlint Authors
SPDX-License-Identifier: ISC
-->

# Changelog

## 0.8.0

Interfaces and clock domains, and fixes from running fvlint on Ibex, a
SystemVerilog RISC-V core.

### New checks (on by default)

* `handshake`: a top-level output `*_valid` or `*_req` with an input
  `*_ready`, `*_gnt` or `*_ack` (and Ibex-style `_o`/`_i` suffixes) is a
  handshake; its data are the other outputs with the same prefix. Once valid
  is high without ready, it stays high, with the data unchanged, until
  ready. `--handshake VALID,READY[,DATA...]` (`handshakes` in a project file)
  names one by hand or gives its exact data. Other requests and a sibling
  interface's outputs aren't data: `*_shadow_o` next to
  `data_req_shadow_o` (Ibex's lockstep copies), and a group under a longer
  prefix with a 1-bit strobe and a payload of its own (PicoRV32's
  look-ahead `mem_la_*` next to `mem_valid`). The check runs on the
  top-level clock behind the registers, through clock gates.
* `cdc_unsync` (WARN, no solver): a register that reads another clock
  domain other than through a two-register synchronizer. Clock gates are
  followed back to their clock, so a gated clock is the same domain.
* `cdc_gray`: a register whose bits each cross to another domain through a
  synchronizer changes at most one of them per clock.

### Assumption library

* `fvl_assume_obi #(W, RST_ACTIVE) (clk, rst, req, gnt, rvalid)`: an
  OBI-style bus grants only a pending request and answers only granted
  ones, at least a cycle later. Without it, Ibex executes instructions it
  never fetched and then misbehaves on its data bus.

### Behaviour changes

* Checks on an operand (`index_range`, `shift_range`, `div_zero`,
  `truncation`) apply only while the operand isn't a don't-care (`'x`): a
  value the code leaves undefined where it isn't used, such as a function
  result slang leaves `'x` on a path that doesn't compute it, no longer makes
  a false `FAIL`. Found on Ibex's compressed decoder.
* A cone whose clock comes from its own logic (a clock gate, `clk & en`)
  is proven with the multi-clock model. SymbiYosys rejected such a job in
  its one-clock model (a tool `ERROR`), and that model would have let the
  gated registers update while the gate is off. Found on Ibex's register
  file.
* `truncation` no longer looks at left shifts: they drop their top bits on
  purpose (masks), and slang turns a constant shift into wiring that leaves
  a variable shift's top bits unread, which looked like a truncation (Ibex's
  CHERIoT bounds). `shift_range` still checks a shift that moves every bit
  out.
* `fsm_trap` leaves out an initialization state: when the reset state is
  left unconditionally and every other reachable state is one strongly
  connected set, that set is how the FSM runs, not a trap (Ibex's
  instruction cache, `OUT_OF_RESET`). A reset state that can wait (an
  `IDLE` with a self-loop) still makes the set a trap, and so does a single
  state that is never left. Several traps of one FSM are reported in a
  fixed order.
* When Yosys' `fsm_extract` stops on a register (an internal assertion),
  the retry skips that register in every instance of its module, not only
  the one it stopped on, and with it every register written piece by
  piece (unpacked arrays and structs: several flip-flop cells behind one
  wire), where it mostly stops; up to five retries instead of three. Ibex
  with CHERIoT and lockstep has 158 of them (capability CSRs, the
  instruction cache's fill buffers, FIFO storage), which used to cost
  every FSM check; now one retry does it.

### Tests

* Unit tests for every cell type the clock walk passes and what each says
  about the clock's sense, synchronizer look-alikes within one domain, a
  combinational loop behind a crossing, and every accept name and sibling
  rule of the handshake search; the new modules' mutation survivors are
  killed or listed with a reason.

* The fuzzer generates stream sources that keep their requests, drop them
  or change their data; its oracle watches them through registers of its
  own (`Design.oracle_lines`, only in the oracle's copy).
* Regression cases for handshakes (valid/ready and OBI names, combinational,
  named by hand, an Ibex-like requester on a gated clock with lockstep
  shadow outputs) and clock-domain crossings (synchronized, unsynchronized,
  Gray and binary buses, a gated clock).

### Examples

* [ibex-fvlint](https://github.com/tm-treehouse/ibex-fvlint): lowRISC's
  Ibex with fvlint in CI, in three parameter sets (one with CHERIoT,
  lockstep and an instruction cache), with an environment built from the
  assumption library and reviewed waivers.

## 0.7.0

Two more checks, on by default: truncation and FIFOs.

### Behaviour changes

* `truncation`, `fifo_overflow` and `fifo_underflow` run by default, so a
  design can get new findings (an unguarded ring buffer now fails both
  FIFO checks). `--checks` selects the kinds to run.
* The `counter_overflow` check of a FIFO pointer that wraps by overflowing
  its width is `INFO` (`reason: fifo_pointer`) instead of a `FAIL`: the wrap
  is the design. Pointers with an explicit wrap keep their check.

### New checks

* `truncation`: an arithmetic result (`+`, `-`, `*`, `<<`, unary `-`) stored
  in fewer bits than it can have, through bits nothing reads and no one
  named; the dropped bits must be 0 (signed: copies of the sign) where the
  result is used. Explicit slices of named wires and counters are left out;
  only bits that can be set count (`c + 1` with an unsized 1 is computed in
  32 bits).
* `fifo_overflow` / `fifo_underflow`: a memory written at one pointer
  register and read at another, on one clock, whose pointers only hold, add
  1 or wrap to 0. A checker counts the entries from the pointers' moves; a
  write without a read when it holds as many entries as the memory has is an
  overflow, a read when it holds none an underflow. The count starts over
  with the FIFO's own reset, and after the first violation nothing more is
  judged, so every `FAIL` is the first real one.
* The engine can prove a check in a strengthened form first: a FIFO check
  together with a guess at how the design counts (a register that steps up
  and down, or the pointer difference). Proven, that is a proof of the
  check; otherwise the plain check is proven instead, so a wrong guess
  costs time, never a verdict. The demo's 100-entry FIFO: proven in
  seconds, where PDR alone ran out of time after 20 minutes.

### GitHub Action

* New inputs: `fail-on-findings: "false"` reports findings without failing
  the step (the `exit-code` output still says 1; a run that couldn't start
  still fails), `annotations: "false"` writes the job summary without
  annotating source lines.
* fvlint's own CI no longer shows red annotations from the Action's smoke
  test: its configuration with a FAIL records it in a baseline (a notice),
  and the exit status of a new finding is checked with the two new inputs.

### Tests

* The fuzzer generates sums stored in fewer bits (guarded or not) and
  four-entry FIFOs with one guard wrong or none, with the generator's own
  monitors for the oracle. It found that the first FIFO checker lost a
  write made while a later-released synchronized reset was still active;
  the count now follows the FIFO's own reset.
* Regression cases for both checks, on clean, guarded and buggy fixtures.

### Documentation

* The README's "What it checks" has a section per topic (settled without a
  proof, truncation, FIFOs, dead branches, check IDs), "How it works"
  covers dead branches and strengthened proofs, and Baselines moved next to
  triage, where it belongs.

## 0.6.0

Baselines, so CI can fail on new findings only, and an opt-in check for
dead branches.

### Baselines

* `--baseline FILE` compares a run with the findings recorded in FILE; only
  findings it doesn't know count towards the exit status. A finding is
  known when the file lists its id with the same status or a more severe
  one. Known findings are still reported, marked `(in baseline)`; GitHub
  annotations make them notices and JUnit skipped tests.
* `--update-baseline` writes the run's findings to the file (and creates
  it), keeping the entries of check kinds that didn't run.
* Out-of-date entries (no such check any more, or no finding now) are
  warnings, with `--github` on their line of the file, and listed in the
  job summary. `results.json` records the baseline status of each result
  and the counts in `meta.baseline`. An earlier `results.json` works as a
  baseline too.
* Project files take `baseline` per configuration; configurations can't
  share one file.

### Dead branches

* `--dead-branches` (`dead_branches = true` in a project file) checks every
  if/else arm, case item and `?:` choice: a branch whose condition never
  holds after reset is a `dead_branch` `WARN`; one that is taken is
  `PROVEN`, with its trace as the witness. Case defaults, reset branches,
  branches that only matter during reset and parameter-disabled logic are
  left out; branches in an unreachable FSM state are `INFO`.
* A branch that assigns several signals (one multiplexer each in Yosys) is
  one check, taken when any of its assignments can be; the implicit default
  of a case statement is left out like an explicit one.
* The engine proves these "the other way round": a proof that the
  condition never holds (on a slice, as for any check) is a dead branch, a
  counterexample on the full cone is a taken one. One bounded search on the
  full cones settles most taken branches at once, before the rounds; a
  branch a slice takes goes straight to the full cone (no refinement), and
  an undecided one gets the deepest bounded search (`--max-bmc-depth`).
  PicoRV32: 185 branches in about 15 s.
* A check is named after its condition (`dead_branch:n==3'd7`), and
  `results.json` has the condition as Verilog in `condition`.

### Tests

* The fuzzer runs half its designs with `--dead-branches`; the oracle must
  reach every branch fvlint says is taken and must not reach a dead one, on
  its own copy of the design, from the condition fvlint writes down.
* Regression cases for dead branches (counters, a branch first taken after
  40 cycles, an always-true condition, an assumption that makes an item
  dead, branches in an unreachable FSM state; Yosys and slang frontends,
  both engines) and for baselines (a known finding passes, a new one
  fails).

## 0.5.0

Assumptions on any net of the design, an assumption library for common
interfaces, and two new checks.

### Behaviour changes

* `shift_range` and `div_zero` run by default, so a design with a variable
  shift or division can get new findings. `--checks` (or `checks` in a
  project file) selects the kinds to run; waivers work as for every check.
* `--assume` errors are worded differently: a port that names no input or
  net says which name it looked for and suggests the nearest ones.

### Assumptions on internal nets

* A port of `fvlint_assumptions` can read any net of the design, named by
  its hierarchical name in an `fvlint_net` attribute or as an escaped
  identifier (`input \u_core.state`), not only a top-level input. Ports are
  checked against the design: an unknown name (with the nearest names), a
  width that doesn't match, or an output port is an error.
* The logic that drives an assumed net is in every proof slice. Left out,
  the net would be a free value, and a counterexample the assumption rules
  out could be reported as a `FAIL` on the full design; a regression case
  (`assume/internal`) shows the difference.
* An assumption library ships with fvlint and every `--assume` file can use
  it: `fvl_assume_onehot`, `fvl_assume_onehot0`, `fvl_assume_range`,
  `fvl_assume_stable` (configuration inputs), `fvl_assume_handshake`
  (valid/ready sources) and `fvl_assume_pulse`.

### New checks

* `shift_range`: a shift by a variable amount that can move every bit out
  (left: past the result's width; right: past the bits of the value that
  carry data), where the result is used.
* `div_zero`: division or modulo by a variable that can be 0 where the
  result is used. Divisors with a constant 1 bit are skipped.

### Detection

* Following a value to the register that stores it no longer stops at bits
  nothing reads (the top of a result stored in a narrower register): the
  check gets the conditions and the name of the bits that are used. No
  check id of the regression suite changed.

### Tests

* The fuzzer generates shifts and divisions by registers (guarded by
  conditions that are or aren't enough) and an internal net assumed to be
  0, given to fvlint through `fvlint_net` and to the oracle as the same
  assume statement.
* Regression cases for both new checks (clean, guarded and buggy) and for
  internal-net assumptions and every library rule (each `FAIL` without the
  assumption, `PROVEN` with it), on both proof engines.

## 0.4.0

Fewer findings that need a waiver, and the integration work a project had
to do by hand, both from the PicoRV32 integration example: 12 of its 15
findings on the default configuration were patterns fvlint can settle
itself.

### Breaking changes

* **Check ids of case statements.** A case statement that assigns several
  signals is one check, named after all of them
  (`parallel_case:alu_wait,alu_wait_2,cpu_state,mem_do_rinst`), not one
  check per signal; statements that would share a name get the FSM state
  they sit in (`@cpu_state=8'b00010000`). Waivers and CI expectations for
  the old per-signal ids no longer match.
* **Checks settled without a proof** no longer fail: logic in an
  unreachable FSM state, counters that can't wrap within the horizon, and
  `full_case` pragmas that change nothing are `INFO`, which never fails a
  run, where they used to be `VACUOUS`, `FAIL` or proved.
* **`--horizon` is on by default** (2^60 cycles): counters that provably
  can't wrap sooner are `INFO` instead of checked.

Migration: run once with your waiver files. Every line reported as
matching no check needs the new id, which `--list` shows; with `--config`,
lines are reported after all configurations ran. `--horizon 0` restores
checking every counter.

### Fewer false or redundant findings

* **Parameter-disabled logic behind an expression.** `if (ENABLE_IRQ &&
  timer) timer <= timer - 1` with the parameter at 0 is a `$logic_and` with
  a constant input (elaboration runs no `opt_expr`), not a constant select,
  so fvlint checked the decrement (twice) and reported it `VACUOUS`. Path
  conditions are now evaluated through constant logic.
* **Checks in an unreachable FSM state** are `INFO` ("dead logic: applies
  only in state cpu_state=8'b00010000, which is unreachable"), pointing at
  the `fsm_unreachable` finding, instead of being proved `VACUOUS` one by
  one.
* **`full_case` on a signal first set to `'x`** is `INFO`: simulation and
  synthesis agree. Yosys' frontend replaces the value a blocking assignment
  gave the signal before a full_case statement with `'x`, so fvlint
  elaborates the design once more with its pragmas neutralised (attribute,
  `synopsys` comment, `unique`, `priority`) to see it. Before, both this
  harmless style and the real hazard were reported alike.
* **Counters that can't wrap within `--horizon`** (default 2^60 cycles) are
  `INFO`: a counter that only resets or loads constants and steps by
  constants needs at least its distance to the end divided by its step. One
  that steps both ways needs that for the first wrap of either kind (0 - 1
  is all ones, one increment from overflowing). A counter that ends
  `UNKNOWN` says how many cycles a wrap needs, as a `--horizon` value that
  can be pasted back.
* `results.json` gives each `INFO` result a machine-readable `reason`:
  `free_running`, `horizon`, `dead_state` or `full_case_x`.
* **Path conditions through fan-out.** Where a value fans out into several
  mux trees (nested if/else inside a case item), every branch is followed
  and the conditions all of them need are kept; before, the walk stopped
  there, with fewer conditions and no destination name.

### Check ids and case statements

* **One check per case statement**, named after the signals it assigns
  (`parallel_case:alu_wait,alu_wait_2,cpu_state,mem_do_rinst`), with the FSM
  state it sits in where two would share a name (`@cpu_state=8'b00010000`).
  The property is still proven for each signal; the result names the one
  that failed. Each instance of a module has its own checks. PicoRV32's 53
  per-signal checks become 20.
* **Names instead of line numbers**: a case result that reaches its register
  through fan-out, or through Yosys' intermediate nets (`$0\cpu_state`,
  `$0$memwr$\cpuregs`), is named after that register; the `file:line`
  fallback, which broke waivers when lines moved, is now rare.

### Ease of use

* **Project files**: `fvlint --config fvlint.toml [NAME...]` runs several
  configurations (tops, parameters, assumptions, waivers) into OUT/NAME and
  exits with the worst status. A waiver file that several configurations
  share is judged over all of them.
* **CI**: `--summary-md FILE` (Markdown summary) and `--github` (annotations
  on the source lines, and the summary in `$GITHUB_STEP_SUMMARY`), and a
  GitHub Action (`uses: tm-treehouse/fvlint@...`) that installs the OSS CAD
  Suite and fvlint, runs a project file and uploads the results. fvlint's
  own CI runs the Action from the checkout on a small project file.
* **Waivers**: lines that match no check are reported (stale after a rename
  or a fix), and `--recheck-waived` proves waived checks and names the
  waivers no longer needed. A waiver on a case statement's id covers it.
* Paths up to two directories above the current one are shown relative, and
  a current directory reached through a symbolic link (macOS's `/tmp`) no
  longer makes every path absolute.

### Result parsing

* SymbiYosys's log summary also stops after five properties per trace
  ("and 2 further assertions"); those are now read from the status file
  too. When several assertions failed in one PDR trace, only the first got
  its trace and step.

### Tests

* The soundness fuzzer's oracle also checks the verdicts that skip a proof.
  The generator adds a case statement inside a state of its FSM (dead when
  the state is unreachable), counters that step both ways, `full_case` on a
  signal set to `'x` and on one set to a value, and counters behind a
  parameter guard, each from its own random stream so existing seeds keep
  their designs; about half the seeds run with a small `--horizon`. The
  oracle checks dead logic like `VACUOUS`, a horizon claim with a bounded
  model check exactly as deep as the claim, a harmless `full_case` against
  what the generator wrote, and that live guarded logic has a check. With
  the up/down wrap bound fixed in this release planted back, it reports the
  false horizon claims (in 2 of 50 seeds); with the fix, 50 seeds are clean.
* The mutation runner runs each test suite in a directory of its own:
  parallel workers shared the checkout, and a test writing a relative path
  gave 36 false "killed" verdicts under `-j 8`.
* The unit tests pass on macOS (temporary directories through `/private`).
* Regression fixtures for each pattern above (`tests/fixtures/review.sv`),
  a module instantiated twice, and a 64-bit up/down counter.

## 0.3.2

Fixes for false findings and a lost FSM pass, found by running fvlint on
PicoRV32 for the integration example, and two fixes for SymbiYosys's
cut-short summaries, found by CI.

### False findings (0.3.1 reported FAIL for a design without the problem)

* **FSM reset state.** For a register without an asynchronous reset, Yosys
  guesses the FSM's reset state "from the mux tree", and an assignment after
  the reset branch (`if (!resetn) st <= FETCH; else case ...` followed by
  `if (err) st <= TRAP;`) makes it guess the overriding state. fvlint took
  the guess, so PicoRV32's `cpu_state` was reported as reaching only TRAP
  and six of its states as unreachable. The start states now come from the
  transitions that can fire while the reset is asserted; inputs computed
  from the reset (`!resetn || trap`) are evaluated with the reset applied,
  and the start set errs on the large side. Yosys' own reset state is used
  only when the state register has an asynchronous reset. An FSM whose
  start set has several states reports them as `{2'b00, 2'b11}`.
* **full_case on a case with a default item.** Yosys marks every case
  statement that has a default item `full_case`; when the default leaves a
  signal at an `'x` assigned before the case, the result looked like a
  `full_case` pragma, and fvlint reported "no item matches" whenever the
  default was taken. The source's pragma is now told apart at elaboration
  (renamed to `fvlint_full_case`), and only cases that carry it are checked.

### FSM extraction

* Yosys' `fsm_extract` can stop with an internal assertion on one register
  (PicoRV32's `irq_state` with `ENABLE_IRQ=1`), and fvlint then skipped every
  FSM check. The FSM pass now runs again on the saved design without that
  register (up to three registers), and the warning names them.

### Result parsing

* When more than five properties of one SymbiYosys job fail, the log's
  summary stops after five; the rest are now read from the job's status
  file, so their counterexample traces are no longer missing.
* The fuzzer's oracle now reads SBY's full summary file as well as its log.
  The log's summary lists only the first five counterexample traces, so a
  failure the oracle's BMC found in a later trace went unread, and a correct
  FAIL from fvlint was reported as a disagreement (seed 13 under the OSS CAD
  Suite, whose yices run writes one trace per failed assertion).

### Fuzzer

* Designs now include a small state machine, sometimes with an assignment
  after the reset branch; with 0.3.1's FSM code the oracle reports the false
  "unreachable" finding above.

## 0.3.1

Test infrastructure only; fvlint's own behaviour is unchanged.

* The soundness fuzzer's oracle is now independent of fvlint for every check
  kind. The generator writes down, as plain Verilog, when each construct it
  builds is active and when it goes wrong; the oracle adds those monitors to
  its own copy of the design and runs a plain bounded model check with
  SymbiYosys. It no longer reads fvlint's netlist, check parameters, path
  conditions or discovered resets. With an off-by-one planted in fvlint's
  counter limits, or a path condition dropped, the new oracle reports the
  wrong verdicts; the old one agreed with them.
* The scheduler is also tested against a fake solver that answers from a
  per-property truth table, over many random mixes, so its answers cannot
  contradict each other.
* The mutation-testing baseline names each accepted survivor by its
  enclosing function, so edits elsewhere no longer shift an entry onto a
  different line. Entries whose code changed fail the ordinary unit tests,
  and `--strict` also fails on entries that are now killed.
* CI: current major versions of the GitHub actions, the OSS CAD Suite build
  pinned to one from just after Yosys 0.71, `pyosys` pinned with
  `yowasp-yosys`, and job time limits.

## 0.3.0

Unit tests for the internals (`tests/unit/`), checked by branch coverage and
mutation testing, and an independent review of them. Writing and reviewing
the tests found the following defects in 0.2.0.

### Soundness (0.2.0 could report PROVEN for a check that can fail)

* **Narrow signed part-select index.** The upper bound of an `index_range`
  check was truncated to the index width, so a 4-bit signed index into a
  12-bit vector accepted `-8` as offset 8. Fixture `index/idx_signed_bug`.
* **Registers that data can force were taken for resets.** A flop that copies
  a reset synchronizer stage but that a data input can also set
  asynchronously (or load, clear, reset synchronously, or hold through an
  enable) was treated as a derived reset, switching every check off whenever
  that input was high. Fixture `reset/rst_data_set`.
* **Mux traversal dropped paths** beyond its path and depth limits, so reset
  discovery could miss a hold path in a large case statement and take the
  register for a reset.

### Missed failures

* With the smtbmc engine, the basecase and induction tasks log concurrently.
  When the induction task finished first, the basecase counterexample of the
  same check was ignored and the check came out UNKNOWN ("induction failed")
  instead of FAIL; the step listed for an induction trace in the summary
  could also replace the counterexample's step. Timing-dependent; found by
  the regression (`index/idx_signed_bug`, smtbmc).

### False failures and diagnostics

* Derived (synchronized) resets were left out of every proof slice, so the
  solver treated them as free inputs: checks fired inside the synchronizer
  window and the counterexample was "confirmed by replay". Fixture
  `reset/rst_sync_window`.
* A PDR failure at step 0 lost its trace and step ("counterexample at step
  None"): SymbiYosys leaves "step 0" out of its summary. Plural
  `steps a, b` summaries are understood too.
* The environment check (`--assume` against the reset model) looked at step 2,
  inside the reset window when reset is held 2+ cycles, so a contradictory
  assumption went unnoticed with `--no-vacuity`.
* UNKNOWN results keep their reason (`timeout on cone 1`, `induction failed
  on cone full`) instead of a generic message, for k-induction and PDR.
* An unclocked memory write port is treated as level-sensitive (multi-clock
  model), like a latch.

### Behaviour changes

* `-f` file lists follow the simulator convention: relative paths are
  relative to the current directory. New `-F` for paths relative to the list
  file (the 0.2.0 behaviour of `-f`). Inside lists, `-y DIR` and other
  option arguments are no longer read as source files.
* Check ids for part of a vector name the bit range (`q[3:2]`) instead of
  only its width (`q[2b]`), so two slices of one vector no longer collide.
* Waiver files: `#` starts a comment only at the start of a line or after
  whitespace, and `[`/`]` are literal, so every reported id (`gnt#1`,
  `q[3:2]`, FSM codes) can be waived as written.
* Counter lemma candidates are taken in the counter's own signed or unsigned
  domain, skip bounds that say nothing (`q <= 0`, `q <= max`), and are chosen
  deterministically (whole signals first).
* Derived-reset depth limits count register stages, independent of netlist
  order.
* Reports sort source lines numerically (`a.v:9` before `a.v:10`).
* `--checks` with an unknown kind is an error (exit 2); a typo used to
  select nothing and report a clean run.

### Testing

* `tests/unit/`: about 430 unit tests, no toolchain needed, ~1 s. Branch
  coverage 99% (CI gate 95%) on Python 3.11 to 3.13.
* `tests/unit/mutation.py`: mutation testing with a committed baseline of
  equivalent and accepted survivors, each with its reason; weekly CI job
  fails on any new survivor.
* The fuzzer's oracle no longer shares fvlint's part-select bounds or reset
  gating, and the generator produces synchronized resets, data-settable
  reset look-alikes and narrow signed indices.
* CI pins the pip toolchain's Yosys to the tested release and fails on
  drift of the unit tests' netlist snapshots.

## 0.2.0

Design review fixes and the regression system (manifest runner, soundness
fuzzer).

## 0.1.0

First prototype.
