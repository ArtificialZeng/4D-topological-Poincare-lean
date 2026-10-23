# Probe provenance — CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`: 4 modules, all
`-001`, exit 0, zero warnings. The gate passed on its first build.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as `environment/environment.json` and
archives every run. All 5 runs are kept in `build/probes/`, together with `finalize.py`, which added the module
docstring.

| run | result | what failed / changed |
|---|---|---|
| 001 | exit 1 | Helpers and clauses 2–4. `congrArg Prod.fst h` against the expected type `u.1 = v.1` unified too early; `rw [congrArg Prod.snd hp]` found no `(b,s).2` |
| 002 | exit 0 (1 warning) | Untyped `have` then retype; `Prod.mk.inj`. Warning: clause 4's `s ≠ 0` is unused, since `s = t` is derived |
| 003 | exit 1 | Parent clause added; `loopCircle` unknown (missing `open DifferentialGeometry.Topology`), so one helper elaborated with `sorry` |
| 004 | exit 0, 0 warnings | Namespace opened; all four clauses and the target; std3 |
| 005 | exit 0, 0 warnings | Module docstring (`finalize.py`); std3 |

The official `PositiveSeamReconstruction` source is byte-identical to run 005; one build, `-001`.
