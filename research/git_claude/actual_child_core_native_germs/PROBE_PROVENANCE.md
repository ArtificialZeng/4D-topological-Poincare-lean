# Probe provenance

The runner is `build/probes/probe.py`: the same lean and LEAN_PATH as `environment/environment.json`, no receipts, and a 240 s / 6 GiB self-watchdog. Every run is archived under `build/probes/runs/`.

| run | file | exit | note |
|---|---|---|---|
| 001 | ChildCoreGermTarget | 1 | contract name `Metric.mem_closedBall_zero_iff` unknown → root-level `mem_closedBall_zero_iff` |
| 002 | ChildCoreGermTarget | 0 | unused-variable warning on `hT` → `_hT` |
| 003 | ChildCoreGermTarget | 0 | clean, byte-identical to the frozen source |
| 004 | ChildCoreBlock | 0 | std3; deprecation warnings (`dif_pos`, `push_neg`) |
| 005 | ChildCoreBlock | 0 | `split`/`contradiction` and `simp only [not_exists, not_lt]`; clean, byte-identical to the official source |
| 006 | Explore | 0 | model abbreviations `IPlane`/`ICoord`/`JFour`; signature of `chart_derivative_injective` |
| 007 | ChildCoreGerm | 0 | std3, byte-identical to the official source |

No failed run was discarded.
