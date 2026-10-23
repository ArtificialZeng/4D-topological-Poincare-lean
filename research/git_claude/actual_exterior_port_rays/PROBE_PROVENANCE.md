# Probe provenance — CL-ACTUAL-EXTERIOR-PORT-RAYS

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`: 4 modules, all
`-001`, exit 0, zero warnings. The gate passed on its first build.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as `environment/environment.json` and
archives every run. All 4 runs are kept in `build/probes/`.

| run | result | what failed / changed |
|---|---|---|
| 001 | exit 0 | `center_mem_wideOpen`, clause 1 `exterior_avoids` |
| 002 | exit 1 | clauses 2–4. (a) clause 2: after `congr 3` the goal was a pair, not a ball subtype, so `Subtype.ext` did not apply; (b) clause 3: `positive_coordinates` states positivity in `ray` form, so `abs_of_pos` did not match the `sq`-form norm goals |
| 003 | exit 1 | (b) fixed by restating `hpos` in `sq` form; (a) still failed with `apply Subtype.ext` |
| 004 | exit 0 | (a) fixed by `Prod.ext rfl (Subtype.ext h0.symm)`; full target; std3 |

The official `ExteriorPortRays` is run 004 with the module docstring added; one build, `-001`.
