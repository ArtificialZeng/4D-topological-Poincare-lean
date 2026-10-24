# Probe provenance

The runner is `build/probes/probe.py`: the same lean and LEAN_PATH as `environment/environment.json`, no receipts, and a 240 s / 6 GiB self-watchdog. Every run is archived under `build/probes/runs/`.

| run | file | exit | note |
|---|---|---|---|
| 001 | Explore | 0 | API exploration: `annulus`, chart lemmas, `fVal`, the T2 instance infers, `collarWidth = 1/32` |
| 002 | FullTrackTarget | 0 | docstring damaged by an UNQUOTED shell heredoc (backtick names stripped); Lean statements fine |
| 003 | FullTrackTarget | 0 | module docstring repaired; the Stage 1 def docstring still damaged |
| 004 | FullTrackTarget | 0 | fully repaired, byte-identical to the frozen source |
| 005 | TailAnnulus | 1 | proof OK; the trailing `#synth` used the unqualified `FiniteBranchingPlumbingTower.LevelTree` outside the namespace |
| 006 | TailAnnulus | 0 | `#synth` fixed: `instT2SpaceBlockUnion_torusCollar`, std3; byte-identical to the official source |
| 007 | FullTrackCore | 0 | std3, byte-identical to the official source |
| 008 | FullTrackMain | 0 | std3, byte-identical to the official source |

No failed run was discarded.
