# Probe provenance — CL-ACTUAL-STAGE-POSITIVE-BLOCK-COVER

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`: 4 modules, all
`-001`, exit 0, zero warnings. The gate passed on its first build.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as `environment/environment.json` and
archives every run. Both runs are kept in `build/probes/`.

| run | result | what failed / changed |
|---|---|---|
| 001 | exit 0 (1 warning) | `norm_torusCoordinates_snd`, `parentMark_open_iff`, `mem_cut_iff`; a `CompactSpace (FiniteKinkPlumbing.Space sign)` instance check; a deprecated `push_neg` warning |
| 002 | exit 0 | `push_neg` replaced by `le_of_not_gt`; clauses 1–3 and the target, first try; std3 |

The official `StagePositiveBlockCover` is run 002 with the module docstring added; one build, `-001`.
