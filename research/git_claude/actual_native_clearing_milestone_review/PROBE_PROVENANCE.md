# Probe provenance — CL-ACTUAL-NATIVE-CLEARING-MILESTONE-REVIEW

This is a review scope: there are no receipts and no producer.

- **Runner.** `build/probes/probe.py`, copied from my accepted runner. It reads `environment/probe_environment.json`,
  which holds root `87965154a`'s `lean` + LEAN_PATH VERBATIM, and runs with a 6 GiB / 240 s self-watchdog.
- Every run is archived before it starts.

| run | result | purpose |
|---|---|---|
| 001-R1 | exit 0, 0 warnings, std3 | Shows `blockTopology = inferInstance` by `rfl`. Then `clears_with_univ`: the real producer at `U = univ` with only the arc data. |

No run failed, and none was deleted.
