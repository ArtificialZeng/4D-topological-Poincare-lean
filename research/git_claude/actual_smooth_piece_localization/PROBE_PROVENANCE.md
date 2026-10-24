# Probe provenance — CL-ACTUAL-SMOOTH-PIECE-LOCALIZATION

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`: the same `lean` and `LEAN_PATH` as `environment/environment.json` (my `cf1c23d39`
environment verbatim, own objects prepended), a 240 s / 6 GiB self-watchdog, and no receipts. Every run is archived
before it starts.

**Official builds** (all exit 0, zero warnings, std3):
- Target-001 and Raw-001 (freeze `444e962ef`, committed BEFORE the proof).
- Proof `SmoothPieceLocalization`-001.
- **Gate-001**, the accepted gate:
  - ALL7 (private 0, generated 2: the target's `_proof_k` auxiliaries);
  - closure 28,370; 7 direct USES;
  - per the efficiency clause, no import whitelist or census.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The draft Target. The official Target is byte-identical. |
| 002-M | exit 1 | `theorem exact_consumer := …` has no type ("unexpected token ':='"). The main proof elaborated. Fixed by giving the type `smoothPieceLocalizationTarget`. |
| 003-M | exit 1 | `exactRaw` was unknown, because the proof module did not import `SmoothPieceLocalizationRaw`. That import was added. |
| 004-M | exit 0, 0 warnings, std3, no `sorryAx` | Whole target and the named `exact_consumer`. The official proof `source/SmoothPieceLocalization.lean` is byte-identical. |
| 005-GateProbe | exit 0 | The generated gate (no receipt). The official gate is byte-identical. |

No run was deleted. Outside Lean, one automated text rewrite of the previous gate generator hit its own safety
assertion before writing anything; the generator was then written explicitly. It is not a Lean run.
