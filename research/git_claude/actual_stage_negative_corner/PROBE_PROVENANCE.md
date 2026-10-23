# Probe provenance — CL-ACTUAL-STAGE-NEGATIVE-CORNER

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/` (4 modules,
all `-001`, exit 0, zero warnings) and the gate output.

The runner (`build/probes/probe.py`) uses the same `lean` and the same `LEAN_PATH` as `environment/environment.json`,
an 8 GiB / 240 s self-watchdog, and no receipts. It archives EVERY run (`NNN-R1.lean`, a snapshot taken before the
run, plus `NNN-R1.log`). All 5 runs are kept in `build/probes/`.

| run | result | what failed / changed |
|---|---|---|
| 001 | **killed by watchdog (TIME, 240 s)** | first full draft; `rootMark_mem_offSeamSet` used `interval_cases e` and `explicit_ne_corrected _ _ _ b a` |
| 002 | exit 1 | bisect: adjacent case replaced by `sorry`, `interval_cases` replaced by `omega` splits. It finished in 3 s, so the hang was in the removed part. Remaining error: `mem_closure_iff` is ambiguous with `Metric.mem_closure_iff` |
| 003 | exit 0 (with `sorry`) | `_root_.mem_closure_iff`; adjacent case up to the `nodeBlock` equality |
| 004 | exit 0 | adjacent case completed with EXPLICIT arguments to `adjacent_block_equal_iff` and `explicit_ne_corrected`; no `sorry` |
| 005 | exit 0 | `block_rim_iff`, `offSeam_difference_iff`, the rim iff, `corner_eq` and the target; two `mem_diff` deprecation warnings |

Official `StageNegativeCorner` = run 005 with `mem_diff` → `mem_sdiff` and the module docstring added; one build,
`-001`, exit 0, zero warnings.

The gate (`spec/gen_gate.py`, from my accepted `4f238add9` gate, keeping its exact upstream collaring check) passed on
its first build, `-001`.
