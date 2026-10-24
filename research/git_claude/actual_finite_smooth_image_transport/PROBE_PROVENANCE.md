# Probe provenance — CL-ACTUAL-FINITE-SMOOTH-IMAGE-TRANSPORT

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`: the same `lean` and `LEAN_PATH` as `environment/environment.json` (root
`06e3707c9`'s path verbatim, own objects prepended), a 240 s / 6 GiB self-watchdog, and no receipts. Every run is
archived before it starts.

**Official builds** (all exit 0, zero warnings, std3):
- Target-001 and Raw-001 (freeze `40f9ad226`, committed BEFORE the proof).
- Proof `FiniteSmoothImageTransport`-001.
- **Gate-001**, the accepted gate:
  - ALL7 (private 0, generated 1);
  - closure 28,270; 6 direct USES;
  - per the efficiency clause, no import whitelist or census.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The draft Target. The official Target is byte-identical. |
| 002-M | exit 0, 0 warnings, std3, no `sorryAx` | Whole target and `exact_consumer`, proved on the first attempt. The official proof is byte-identical. |
| 003-GateProbe | exit 0 | The generated gate (no receipt). The official gate is byte-identical. |

No run failed, and none was deleted.
