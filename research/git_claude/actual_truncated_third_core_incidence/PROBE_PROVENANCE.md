# Probe provenance — CL-ACTUAL-TRUNCATED-C3-INCIDENCE

Probes are NOT evidence; only the `environment/build.py` receipts in `build/` are.
- Runner `build/probes/probe.py`: the same lean and LEAN_PATH as `environment/environment.json`, a self-watchdog, and
  every run archived before it starts.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | Frozen targets. `TruncatedC3Target-001` is byte-identical (freeze `516373f64`). |
| 002-Names | exit 0 | Supplier names, the `Circle` constructor, compact spheres. |
| 003-I | exit 1 | `neg_betaPt`: a stray `mul_comm` reordered `π * I`, so `Complex.exp_pi_mul_I` did not match. Also `letI` style lints, disabled as in root's modules. |
| 004-I | exit 0, 0 warnings | Both targets proved (std3). `TruncatedC3Incidence-001` is byte-identical. |
| 005-GateProbe | exit 0 | Gate. `GateTruncatedC3-001` is byte-identical. |

No run was deleted.
