# Probe provenance

The runner is `build/probes/probe.py`: the same lean and LEAN_PATH as `environment/environment.json`, no receipts, and a 240 s / 6 GiB self-watchdog. Every run is archived under `build/probes/runs/`.

| run | file | exit | note |
|---|---|---|---|
| 001 | TargetProbe | 0 | frozen target, byte-identical to `source/C3LocalChartTarget.lean` |
| 002 | C3LocalChart | 1 | `timeOpen ×ˢ radialOpen` on `Opens` (no `SProd`), fixed by coercion to `Set ℝ`; unused `r` argument of `sourceIncl_eq` removed |
| 003 | C3LocalChart | 0 | std3; one unused-simp-arg warning (`trans_source`) |
| 004 | TruncC3CanonicalTarget | 0 | same-map target, byte-identical to its official source |
| 005 | TruncC3CanonicalIncidence | 0 | std3, byte-identical to its official source |

- The official `source/C3LocalChart.lean` is run 003 minus that unused simp argument. Its official build has zero warnings.
- No failed run was discarded.
