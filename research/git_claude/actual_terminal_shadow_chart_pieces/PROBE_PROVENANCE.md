# Probe provenance — CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`: the same `lean` and `LEAN_PATH` as `environment/environment.json` (root
`b8153fb6f`'s path verbatim, own objects prepended), a 240 s / 6 GiB self-watchdog, and no receipts. Every run is
archived before it starts.

**Official builds** (all exit 0, zero warnings, std3):
- Target-001 and Raw-001 (freeze `c9b81ad08`).
- Proof `TerminalShadowChartPieces`-001.
- **Gate-001**, the accepted gate:
  - ALL25 (private 0, generated 5: `_proof_k` and `eq_1` auxiliaries);
  - closure 82,716; 13 direct-supplier USES;
  - per the contract's efficiency clause, no import whitelist or supplier census.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The draft Target. The official Target is byte-identical. |
| 002-M | exit 1 | Two errors. (a) `Equiv.iUnion_comp` does not exist; replaced by `e.symm.surjective.iUnion_comp`. (b) Another `choose` syntax in scope swallowed one identifier (`introN failed`, then "unexpected token"); replaced by explicit `Classical.choose`/`choose_spec`. |
| 003-M | exit 1 | `GL` is Mathlib's general-linear-group notation, so `GL j i q` failed. The families were renamed `DLoc`/`GLoc`/`DOut`/`GOut`. |
| 004-M | exit 0, std3, 2 warnings | `linter.style.haveILetI`: `haveI` was used for propositions. |
| 005-M | exit 0, 0 warnings, std3 | `haveI` replaced by `have`. The official proof body is byte-identical (only the import and module docstring differ). |
| 006-GateProbe | exit 0 | The generated gate (no receipt). The official gate is byte-identical. |

No run was deleted.
