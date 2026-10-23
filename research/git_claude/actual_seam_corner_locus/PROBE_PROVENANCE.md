# Probe provenance — CL-ACTUAL-SEAM-CORNER-LOCUS

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`: 4 modules, all
`-001`, exit 0, zero warnings. The gate passed on its first build.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as `environment/environment.json` and
archives every run in `build/probes/runs/`; `finalize.py` added the module docstring.

| run | result | what failed / changed |
|---|---|---|
| 001-F | exit 1 | Formula-path probe (BEFORE the freeze): pair syntax `((x : loopCircle), q)` |
| 002-F | exit 0 | Formula path verified for EVERY transverse `q`: `periodicFamily_first_half`/`_second_half`, `localPoint_formula` (`rfl`), `localPoint_realization` (`polarMap`), `tube_apply` on the full closed disk, `coordinateLift_spec` |
| 003-S | exit 1 | Full proof. `obtain ⟨s,rfl⟩` from `unitInterval_to_loopCircle_surjective` leaves an unreduced lambda, so `rw [hz]` fails; a `change` to `actualMap _` cannot invert |
| 004-S | exit 0, 0 warnings | Keep `z` with an explicit `hs1`; rewrite by `← actualMap_local`; std3 |
| 005-S | exit 0, 0 warnings | Module docstring (`finalize.py`); std3 |

The official `SeamCornerLocus` source is byte-identical to run 005-S. The Target was frozen after 002-F and before
any proof run.
