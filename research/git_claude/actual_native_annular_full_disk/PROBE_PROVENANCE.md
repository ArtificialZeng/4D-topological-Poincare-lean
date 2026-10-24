# Probe provenance — CL-ACTUAL-NATIVE-ANNULAR-FULL-DISK

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`: the same `lean` and `LEAN_PATH` as `environment/environment.json` (root
`1800e0943`'s path verbatim, own objects prepended), a 240 s / 6 GiB self-watchdog, and no receipts. Every run is
archived before it starts.

**Official builds** (all exit 0, zero warnings, std3):
- Target-001 and Raw-001 (freeze `3008a3eb5`, committed BEFORE the proof).
- Proof `NativeAnnularFullDisk`-001.
- **Gate-001**, the accepted gate:
  - ALL13 (private 0, generated 0);
  - closure 42,735; 10 direct USES;
  - per the efficiency clause, no import whitelist or census.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The draft Target. The official Target is byte-identical. |
| 002-M | exit 1 | `congrArg Prod.fst ht` inside `Prod.ext`: the expected type made unification pick `p.1 = q.1` instead of the tube-parameter components. |
| 003-M | exit 1 | Same failure with named `have hz : p.1.1 = q.1.1 := congrArg Prod.fst ht` (higher-order unification again). |
| 004-M | exit 1 | `Prod.mk.inj_iff` is not a constant in this Mathlib. |
| 005-M | exit 0, 0 warnings, std3, no `sorryAx` | `obtain ⟨hz, hw⟩ := Prod.mk.inj ht`. The official proof is byte-identical. |
| 006-GateProbe | exit 0 | The generated gate (no receipt). The official gate is byte-identical. |

The three failed runs are distinct attempts, not unchanged retries. Outside Lean, one string-surgery gate generator hit
its own assertion before writing anything; the generator was then written explicitly. No run was deleted.
