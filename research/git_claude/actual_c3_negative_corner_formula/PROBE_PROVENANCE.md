# Probe provenance

Runs are archived under `build/probes/runs/`; no failed run was discarded.

| run | file | exit | note |
|---|---|---|---|
| 001 | NegativeLocalTarget | 0 | frozen, byte-identical |
| 002 | NegativeLocal | 1 | `Real.pi_gt_three` unknown here; `if_pos`/`if_neg` deprecated |
| 003 | NegativeLocal | 0 | `Real.two_le_pi`, `split_ifs`; lint (`<;> ring`, unused `h1`) |
| 004 | NegativeLocal | 0 | clean, byte-identical |
| 005 | NegativeCornerTarget | 0 | frozen, byte-identical |
| 006 | NegativeCorner | 1 | no-goals after `rw`; `hpos` linarith; `right_track` lacked `r < 1/4` (needed for coefficient ≤ 1); `t • 0` left |
| 007 | NegativeCorner | 0 | fixed; std3, byte-identical |
