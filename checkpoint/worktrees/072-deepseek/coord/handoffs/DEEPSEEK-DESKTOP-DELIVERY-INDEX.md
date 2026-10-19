# DeepSeek desktop — delivery index (machine-readable)

Worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`, state at integration
`40dd7cdc`.  Every row has an actual compile receipt; rows marked *replay* were rebuilt in a fresh
directory from the committed source in rounds 3–9.

| id | deliverable (committed source) | proof commit | evidence | replay |
|---|---|---|---|---|
| DS-025 | `DS-025-top-cell-shell/TopCellShell.lean` | `e8726405` | `DS-025-*` receipts | yes (with DS-026/027 chain) |
| DS-026 | `DS-026-top-cell-isotopy/{ModelIsotopy,TopCellIsotopy,Contract}.lean` | `afdaaf49` | byte-identical spec, official contract type | yes |
| DS-027 | `DS-027-formal-source-isotopy/*.lean` (18 modules incl. `FinalAssembly`) | `a6d01709` | `DS-027-*` (11 receipts) | yes (18/18 exit 0) |
| DS-029 | `DS-029-formal-reversal/FormalPathReversal.lean` | `838f012e` | `DS-029-REVERSAL` | yes (139120 B) |
| DS-030 | `DS-030-sset-iso-transport/SSetIsoHomotopyTransport.lean` | `ed8ed4ef` | `DS-030-SSETISO` | yes (124752 B) |
| DS-033 | `DS-033-square-equivalence/SquareHomotopyEquivalence.lean` | `ffd7a7ee` | `DS-033-EVIDENCE.md` | yes (87872 B) |
| DS-035 | `DS-035-front-point-fibration/DS035PointRestrictionLift.lean` | `9e3f5899` | `DS-035-EVIDENCE.md` | yes (274448 B) |
| DS-040 | `DS-040-compact-null-image/CompactNullImage.lean` | `6fb1aca2` | `build/CompactNullImage-005.json` | yes (103040 B, SHA matches receipt) |

Transferred / bounded: DS-028 gluing (Codex), DS-031 endpoint (Codex completed; section credited
here), DS-034 (Codex `ac11fad2`), DS-036 skeleton (`37429cdf`, with the compiled Codex helpers).
Not dispatched / not implemented: DS-011 proposal.  Open research item: DS-001's general tube
producer.

Standing reports: `DEEPSEEK-DESKTOP-FINAL-SUMMARY.md`, `DS-040-RECONCILIATION-AND-STATUS.md`.

## Round 36 verification

DS-041 replays from the committed source in a fresh directory: 07:26:01Z → 07:26:04Z, exit 0,
olean 131360 bytes (matching the original build), zero errors, and all three terminal axiom lines
printed.  With this, every delivery in the index has been rebuilt from Git at least once.

