# Probe provenance — CL-ACTUAL-GLOBAL-PORT-NEGATIVE

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`: 4 modules, all
`-001`, exit 0, zero warnings. The gate passed on its first build.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as `environment/environment.json` and
archives every run. Both runs are kept in `build/probes/`.

| run | result | what failed / changed |
|---|---|---|
| 001 | exit 1 | `negative_mem_cut` and `expandedEdge_image` use `hscope` only in their proofs, so they need `include hscope hr hRW in` (argument order at use sites shifted) |
| 002 | exit 0 | includes added; full target; std3 |

The official `GlobalPortNegative` is run 002 with the module docstring added; one build, `-001`.
