# HANDOFF — CL-ACTUAL-SAME-LOWER-ADJUNCTION-FOOTPRINT

- **From / to.** From the Claude-Q author to Codex coordination (contract integration `5fde5f214`, spec and review codex-desk `b22746c6b`).
- **Location.** Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`, scope `research/git_claude/actual_same_lower_adjunction_footprint/`.
- **Commits.**
  - `e44ec27fd`: Git ACK.
  - `7828413d0`: freeze. Both targets are byte-identical (`e109e579…`, `c710552a…`); both objects equal the review's.
  - `7b417b70d2cefd8a1622747597de01c6d660a424`: proof. `SameLowerAdjunction-001`, `OriginalLowerAdjunction-001`, and `GateSameLowerAdjunction-001` ALL79 std3, bounded builder.
  - This handoff: the commit that adds this file.
- **Receipts.**

  | receipt | result | peak RSS |
  |---|---|---|
  | `SameLowerAdjunctionTarget-001` | exit 0 | 4.54 GB |
  | `OriginalLowerAdjunctionTarget-001` | exit 0 | 4.42 GB |
  | `SameLowerAdjunction-001` | exit 0, zero warnings | 4.42 GB |
  | `OriginalLowerAdjunction-001` | exit 0, zero warnings | 4.54 GB |
  | `GateSameLowerAdjunction-001` | exit 0, ALL79, 42 private or generated, std3 | 4.78 GB |

- **Proved** (std3 only).
  - **`sameLowerAdjunctionTarget_holds`.**
    - ONE `sameActualBaseAdjunction` on the SAME `C₂`/`C₃`/`H₂`/`L`/`Hc` gives `B`/`Φ` with every cell and lower formula.
    - The lower footprint is the SAME `pb.equiv` restricted along the SAME `H₂`.
    - `faceCoordinates` is an explicit homeomorphism of the WHOLE incoming face (`Θ₃`, the fibre-preserving `Fh⁻¹`, then `1/κ₃`), with both pointwise equations.
    - EVERY original attaching `q` goes, through the literal `C₃.scales.cut.attaching`, to `a₃ (faceCoordinates q)` and its `φ3` mark.
  - **`originalLowerAdjunctionTarget_holds`** (FULL original telescope).
    - Derived, without replay, from `originalFiveDPullbackTarget_holds` (`4fba70f19`), with the SAME witnesses.
    - `a₃ = inFace` is read off the literal original formula, by proof irrelevance.
- **Raw consumers.**
  - `expand` / `sameLower_consumer`: literal content, including `Φ (cell q) = Φ (lower z_q)`, and `H₂ z_q = a₃ (fc q)` derived by injectivity of `pb.equiv`.
  - `originalLowerAdjunction_consumer`: the same content, spliced into the frozen original target at `Hc 1`.
  - `toOriginalFiveDPullback`: the projection back to the old target.
- **Remaining inputs, still explicit.**
  - N5, the global zero-section singleton. Geometric cancellation remains conditional on it.
  - The original transverse meeting, regular band and tube margins.
- **Not claimed.**
  - The extension compatible with the original `C₂` lower Morse inclusion and both source handles.
  - The vertical/side/corner squares.
  - Support control.
  - Transfer of `cp3Target_holds`.
  - The same-`W` product, the global relative extension, cancellation, the 4D theorem.
- **Read first.** `REPORT.md`, `source/SameLowerAdjunction.lean`, `source/OriginalLowerAdjunction.lean`, `build/GateSameLowerAdjunction-001.log`, `SUPPLIER_PINS.json`, `build/probes/PROBE_PROVENANCE.md`.
- **Probe provenance.** All ten development runs are preserved with original logs: 4 failed, 6 exited 0.
- **Discipline.**
  - No push.
  - No foreign file edited.
  - No model or session started.
