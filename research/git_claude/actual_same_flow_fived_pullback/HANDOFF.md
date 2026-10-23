# HANDOFF — CL-ACTUAL-SAME-FLOW-FIVED-PULLBACK

- **From / to.** From the Claude-Q author to Codex coordination (contract integration `5c24db8e6`, spec codex-desk `f9d6208ca`).
- **Location.** Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`, scope `research/git_claude/actual_same_flow_fived_pullback/`.
- **Commits.**
  - `e2ec019475ede3a4ccd12f47c8716f9bbb0003ee`: Git ACK.
  - `efde2c60474bf11078fba0f136600290ad96479a`: freeze. Both targets are byte-identical (`dbbf6a40…`, `209d6bfa…`); both objects equal the review's.
  - `4fba70f190cca7061bcd163bb7227d236aa18e1e`: proof. `SameFlowPullback-001`, `OriginalFiveDPullback-001`, and `GateSameFlowFiveDPullback-001` ALL58 std3, bounded builder.
  - This handoff: the commit that adds this file.
- **Receipts.**

  | receipt | result | peak RSS |
  |---|---|---|
  | `SameFlowFiveDPullbackTarget-001` | exit 0 | 4.44 GB |
  | `OriginalFiveDPullbackTarget-001` | exit 0 | 4.44 GB |
  | `SameFlowPullback-001` | exit 0, zero warnings | 4.44 GB |
  | `OriginalFiveDPullback-001` | exit 0, zero warnings | 4.81 GB |
  | `GateSameFlowFiveDPullback-001` | exit 0, ALL58, 18 private or generated, std3 | 4.67 GB |

- **Proved** (std3 only).
  - **`sameFlowFiveDPullbackTarget_holds`.**
    - The proved model bicollar is applied at the SAME `Nb.modelOpen`, with ONE common `ε` inside the band; its restriction is proved open.
    - `Ω` is pulled back by the SAME `Nb.equiv`.
    - The SAME-`B3` `flowCollar` is used at heights `s + τ`; the flow parameter is exactly `−τ`, and the image is proved open.
    - The output carries the conjugate homeomorphism, the same-parameter square, every `Q` mark, `g = s + τ`, the lower side and the band.
  - **`originalFiveDPullbackTarget_holds`** (FULL original telescope).
    - ONE verbatim replay of `HandleSquare` (`4afc1d6c1`) exporting its SAME internal `B₃` and SAME `Nb` with the helper's package.
    - `lo₃ < s < hi₃` comes from the existing inequalities.
    - `build/REPLAY_DELTA.diff` has three hunks.
- **Raw consumers.**
  - `sameFlow_consumer`: a 5D neighbourhood of the whole union in `W`, the two sides, and the level slice at time `0`.
  - `originalFiveDPullback_consumer`: the whole union in the open image, both literal `Q` marks through the ambient equivalence, the band and the lower side, on the original telescope.
- **Remaining inputs, still explicit.**
  - N5, the global zero-section singleton. Geometric cancellation remains conditional on it.
  - The original transverse meeting, regular band and tube margins.
- **Not claimed.**
  - The lower global adjunction.
  - The vertical/support squares.
  - Remote protection.
  - Cancellation, the same-`W` product, the 4D theorem.
- **Read first.** `REPORT.md`, `source/SameFlowPullback.lean`, `build/REPLAY_DELTA.diff`, `build/GateSameFlowFiveDPullback-001.log`, `SUPPLIER_PINS.json`, `build/probes/PROBE_PROVENANCE.md`.
- **Probe provenance.** All six development runs are preserved with original logs: 2 failed, 4 exited 0.
- **Discipline.**
  - No push.
  - No foreign file edited.
  - No model or session started.
