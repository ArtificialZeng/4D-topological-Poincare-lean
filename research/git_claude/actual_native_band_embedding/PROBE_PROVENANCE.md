# Probe provenance — CL-ACTUAL-NATIVE-BAND-EMBEDDING

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`: the same `lean` and `LEAN_PATH` as `environment/environment.json` (root
`09707401c`'s path verbatim, own objects prepended), a 240 s / 6 GiB self-watchdog, and no receipts. Every run is
archived before it starts.

**Official builds** (all exit 0, zero warnings, std3):
- Target-001 and Raw-001 (freeze `06b7e05ae`, committed BEFORE the proof).
- Proof `NativeBandEmbedding`-001.
- **Gate-001**, the accepted gate:
  - ALL11 (private 0, generated 0);
  - closure 42,731; 8 direct USES;
  - per the efficiency clause, no import whitelist or census.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The draft Target. The official Target is byte-identical. |
| 002-M | exit 0, 0 warnings, std3, no `sorryAx` | Both clauses, proved on the first attempt. `nativeBand_eq_positiveRay` holds by `rfl`. The official proof is byte-identical. |
| 003-GateProbe | exit 0 | The generated gate (no receipt). The official gate is byte-identical. |

No run failed, and none was deleted.
