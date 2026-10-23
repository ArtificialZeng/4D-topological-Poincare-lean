# Probe provenance — CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as `environment/environment.json` and
archives every run; all runs are kept in `build/probes/`.

## First package

| run | result | what failed / changed |
|---|---|---|
| 001-N | exit 1 | Name check: `GlobalSelfPlumbing.loopCircle` is an unknown identifier; the original `coreCircle` domain is `DifferentialGeometry.Topology.loopCircle` (= `UnitAddCircle`) |
| 002-C | exit 0 (1 warning) | The whole first package compiled (std3). Warning: deprecated `if_neg` |
| 003-C | exit 0, 0 warnings | `ite_eq_right`; module docstring (`finalize.py`) |

The official `TerminalAttachingCircles` source is byte-identical to run 003-C; one build, `-001`. Target-001, Raw-001
and Gate-001 all passed on their first build.
