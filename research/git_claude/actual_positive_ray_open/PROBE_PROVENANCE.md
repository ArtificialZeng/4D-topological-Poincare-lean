# Probe provenance — CL-ACTUAL-POSITIVE-RAY-OPEN

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`: the same `lean` and `LEAN_PATH` as `environment/environment.json` (root
`4ff274fa4`'s path verbatim, own objects prepended), a 240 s / 6 GiB self-watchdog, and no receipts. Every run is
archived before it starts.

**Official builds** (all exit 0, zero warnings, std3):
- Target-001 and Raw-001 (freeze `7d92c9717`, committed BEFORE the proof).
- Proof `PositiveRayOpen`-001.
- **Gate-001**, the accepted gate:
  - ALL18 (private 0, generated 0);
  - closure 39,680; 11 direct USES;
  - per the efficiency clause, no import whitelist or census.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 1 | `TopologicalSpace (MappingCylinder …)` was not synthesized. Root's options `synthInstance.maxSize 4096` and `backward.isDefEq.respectTransparency false` were added. |
| 002-TargetProbe | exit 0, 0 warnings | The draft Target. The official Target is byte-identical. |
| 003-Clause3Check | exit 0 | Scratch run, before freezing: the presentation identity of clause (3) holds by `rfl`. |
| 004-M | exit 1 | `rw [positiveRay_injective …]` hit a dependent-subtype motive error. Replaced by `Subtype.ext (congrArg timeIn …)`. |
| 005-M | exit 0, 0 warnings, std3, no `sorryAx` | Whole target and `exact_consumer`. The official proof is byte-identical. |
| 006-GateProbe | exit 0 | The generated gate (no receipt). The official gate is byte-identical. |

No run was deleted.
