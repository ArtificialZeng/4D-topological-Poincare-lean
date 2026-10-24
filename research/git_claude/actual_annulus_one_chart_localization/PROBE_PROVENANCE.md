# Probe provenance — CL-ACTUAL-ANNULUS-ONE-CHART-LOCALIZATION

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`: the same `lean` and `LEAN_PATH` as `environment/environment.json` (my `92f1f4d70`
environment verbatim, own objects prepended), a 240 s / 6 GiB self-watchdog, and no receipts. Every run is archived
before it starts.

**Official builds** (all exit 0, zero warnings, std3):
- Target-001 and Raw-001 (freeze `7e2163386`).
- Proof `AnnulusOneChartLocalization`-001.
- **Gate-001**, the accepted gate:
  - ALL9 (private 0, generated 2: the target's `_proof_k` auxiliaries);
  - closure 82,746; 11 direct-supplier USES;
  - per the efficiency clause, no import whitelist or census.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The draft Target. The official Target is byte-identical. |
| 002-M | exit 0, 0 warnings, std3 | Whole target proved on the first attempt. The official proof body is byte-identical (only the imports and module docstring differ). |
| 003-GateProbe | exit 0 | The generated gate (no receipt). The official gate is byte-identical. |

No run failed, and none was deleted. An ordinary shell slip, outside Lean, is also recorded: `grep -c` exits 1 on a
zero count, which skipped the `TARGET_FREEZE.json` writer in one command chain. It was rerun before the freeze commit;
the builds were unaffected.
