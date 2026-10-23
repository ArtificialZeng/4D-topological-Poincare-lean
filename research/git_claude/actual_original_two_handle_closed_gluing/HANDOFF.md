# HANDOFF — CL-ACTUAL-ORIGINAL-TWO-HANDLE-CLOSED-GLUING

- **From / to.** From the Claude-Q author to Codex coordination (contract integration `8176e4fd8`, spec and scoped review codex-desk `06fc2753c`).
- **Location.** Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`, scope `research/git_claude/actual_original_two_handle_closed_gluing/`.
- **Commits.**
  - `c25c259af`: Git ACK.
  - `beb49e7ff`: freeze. Both frozen files are byte-identical (`0e8370cb…`, `77a12d9c…`); both objects equal the review's.
  - `ff4e0a9bcb228a1df5a2639b3e88b6cc7557bb2c`: proof. `ClosedGluing-001`, `OriginalTwoHandleClosedGluing-001`, and `GateTwoHandleClosedGluing-001` ALL27 std3.
  - This handoff: the commit that adds this file.
- **Receipts.**

  | receipt | result | peak RSS |
  |---|---|---|
  | two freeze builds | exit 0 | 4.44 / 4.46 GB |
  | `ClosedGluing-001` | exit 0, zero warnings | 4.42 GB |
  | `OriginalTwoHandleClosedGluing-001` | exit 0, zero warnings | 4.56 GB |
  | `GateTwoHandleClosedGluing-001` | exit 0, ALL27, 18 private or generated, std3, zero warnings | 4.80 GB |

- **Proved** (std3 only).
  - **The leaf `compactClosedGluingLeafTarget`.**
    - `exists_union_homeomorph` on the compact `range actualCell` and `range a₂ ∪ range a₃` over the seam `{x = y}`.
    - The model maps are the SAME `D` and `Q`.
    - The unions are simplified by `range a₂ ⊆ range actualCell` and surjectivity.
  - **The FULL `originalTwoHandleClosedGluingTarget`.**
    - ONE call of `originalTwoHandleOverlapTarget_holds`, with every witness kept.
    - The closed compatibility is DERIVED from `hInc`/`hQ₃` (on `a₃`) and from `law2`/`outgoing_formula`/`hQ₂` with `D` injective (on `a₂`).
- **Raw consumers.**
  - The frozen `exactOriginalTwoHandleClosedGluingRaw` is applied to the real producer.
  - The projection to `originalTwoHandleOverlapTarget`.
  - The literal expansion of `closedWholeCellFaceConclusion`, with the derived facts: the whole cell fills `H2`, and `a₃` gets its `φ3` marks.
- **Remaining inputs, still explicit.**
  - N5, the global zero-section singleton (root's Whitney branch). Geometric cancellation remains conditional on it.
  - The original transverse meeting, regular band and tube margins.
- **Not claimed.**
  - Any OPEN-overlap equality.
  - The whole three-handle or global lower comparison.
  - The vertical/corner/support extension.
  - The `cp3Target` transfer, the same-`W` product, cancellation, the 4D theorem.
- **Read first.** `REPORT.md`, `source/ClosedGluing.lean`, `source/OriginalTwoHandleClosedGluing.lean`, `build/GateTwoHandleClosedGluing-001.log`, `SUPPLIER_PINS.json`, `build/probes/PROBE_PROVENANCE.md`.
- **Probe provenance.** All six development runs are preserved with original logs: 2 failed, 4 exited 0.
- **Discipline.**
  - No push.
  - No foreign file edited.
  - No model, session, account or quota change.
