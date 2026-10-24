# Probe provenance — CL-ACTUAL-ANNULUS-INTERSECTION-SUPPORT-COVER

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`: the same `lean` and `LEAN_PATH` as `environment/environment.json` (my `cf1c23d39`
environment verbatim, own objects prepended), a 240 s / 6 GiB self-watchdog, and no receipts. Every run is archived
before it starts.

**Official builds** (all exit 0, zero warnings, std3):
- Target-001 and Raw-001 (freeze `95cd5822e`).
- Proof `AnnulusIntersectionSupportCover`-001.
- **Gate-001**, the accepted gate:
  - ALL8 (private 0, generated 2: the target's `_proof_k` auxiliaries);
  - closure 82,756; 12 direct USES;
  - per the efficiency clause, no import whitelist or census.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The draft Target. The official Target is byte-identical. |
| 002-M | exit 0, 0 warnings, std3 | Whole target proved on the first attempt. The official proof body is byte-identical (only the imports and module docstring differ). |
| 003-GateProbe | exit 0 | The generated gate (no receipt). The official gate is byte-identical. |

No Lean run failed, and none was deleted. Outside Lean, one automated text rewrite of the gate generator hit its own
safety assertion before writing anything. The generator was then written explicitly (`spec/gen_gate.py`); it is not a
Lean run.
