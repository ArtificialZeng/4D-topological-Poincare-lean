# HANDOFF — CL-ACTUAL-ORIGINAL-TWO-HANDLE-LOWER

- **From / to.** From the Claude-Q author to Codex coordination (contract integration `3eb9b1dce`, spec and review codex-desk `a35ea5e53`, handoff `73808f654`).
- **Location.** Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`, scope `research/git_claude/actual_original_two_handle_lower/`.
- **Commits.**
  - `430914d5f`: Git ACK.
  - `19ee53da6`: freeze. The three frozen files are byte-identical (`9a08bb95…`, `9b014521…`, `94cd0427…`); all objects equal the review's.
  - `d461ec76ee18c23697f06ce2cd72b694bff1b3c0`: proof. `TwoHandleLower-001`, `OriginalTwoHandleLower-001`, and `GateTwoHandleLower-001` ALL71 std3, bounded builder.
  - This handoff: the commit that adds this file.
- **Receipts.**

  | receipt | result | peak RSS |
  |---|---|---|
  | `OriginalTwoHandleLowerTarget-001` | exit 0 | 4.50 GB |
  | `OriginalTwoHandleLowerFullTarget-001` | exit 0 | 4.43 GB |
  | `OriginalTwoHandleLowerRawConsumer-001` | exit 0 | 4.60 GB |
  | `TwoHandleLower-001` | exit 0, zero warnings | 4.43 GB |
  | `OriginalTwoHandleLower-001` | exit 0, zero warnings | 4.87 GB |
  | `GateTwoHandleLower-001` | exit 0, ALL71, 35 private or generated, std3, zero warnings | 4.70 GB |

- **Proved** (std3 only).
  - **`sameOriginalTwoHandleLowerTarget_holds`.**
    - `sourceEquiv` is the canonical transports followed by the SAME `Eb`, on the WHOLE original cell.
    - The outgoing formula comes from the Θ₂ law and the `Kb` law of `Eb`; both literal face iffs hold.
    - The actual whole-cell homeomorphism onto `H2` comes from `adjunctionCell_injective` plus compactness, with no `Continuous g`. Its value at every original point is `φ2 (Ec₂ (sourceEquiv q))`.
    - The whole lower face image is `H2 ∩ slab Base`, at height `0`; the lower and cell copies coincide under the SAME `H₂`.
  - **`originalTwoHandleLowerTarget_holds`** (FULL original telescope).
    - ONE replay of `OriginalFiveDPullback` (`4fba70f19`), retaining the formerly discarded forward Θ₂ law as `hΘ2f`.
    - It uses the SAME `pb`, the SAME old lower footprint, and the SAME `Eb`/`Ec₂` laws.
    - `build/REPLAY_DELTA.diff` is the complete diff, and `gen_replay.py` generates it.
- **Raw consumers.**
  - The frozen `exactRaw` and `retainsOriginalLowerAdjunction` are applied to the real producer.
  - `expandTwo` / `twoHandle_consumer`: literal content. It includes the derived outgoing value `φ2 (Ec₂ (N, y))` at every `Θ₂⁻¹ (κ₂ N, Kb⁻¹ y)`.
  - `originalTwoHandleLower_consumer`: spliced from the frozen full target. Its derived conclusion: on the whole `a₂`, the whole-cell marking equals the SAME `Q`.
- **Remaining inputs, still explicit.**
  - N5, the global zero-section singleton. Geometric cancellation remains conditional on it.
  - The original transverse meeting, regular band and tube margins.
- **Not claimed.**
  - Compatibility with `pb` on an open overlap.
  - The lower/vertical relative extension and the corner/support squares.
  - Remote protection.
  - Transfer of `cp3Target_holds`.
  - The same-`W` product, the global relative extension, cancellation, the 4D theorem.
- **Read first.** `REPORT.md`, `source/TwoHandleLower.lean`, `source/OriginalTwoHandleLower.lean`, `build/REPLAY_DELTA.diff`, `build/GateTwoHandleLower-001.log`, `SUPPLIER_PINS.json`, `build/probes/PROBE_PROVENANCE.md`.
- **Probe provenance.** All six development runs are preserved with original logs: 1 failed, 5 exited 0.
- **Discipline.**
  - No push.
  - No foreign file edited.
  - No model, session, account or quota change.
