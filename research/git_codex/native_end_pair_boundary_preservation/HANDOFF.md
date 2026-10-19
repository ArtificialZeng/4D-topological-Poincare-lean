# Actual end pair preserves both original ends, forward and inverse

- Proof commit: `04c350f6c937aebcbaccd0baae25b961d491ff4f`.
- Author: Codex subagent `/root/progress_deepseek` (not external DeepSeek).
- Scope/worktree: `research/git_codex/native_end_pair_boundary_preservation/`, `/Users/zeng/Lean4D-worktrees/codex`, `agent/codex`.
- Status: AUTHOR_COMPILED_STANDARD3, not independently reviewed or integrated.
- Root predecessor: `6b8e18cd762c58ff9aef6dad33e341955a86e6eb`; the three directly imported mathematical source hashes match that commit.

## New exact actual consumer

Import `NativeEndBoundaryPreservation`, namespace `Poincare4D.NativeEndPairBoundaryPreservation`.

`endRegionPair_ends_iff A i x` and `endRegionPair_symm_ends_iff A i y` prove bottom and top membership iff for the original local pair and its actual inverse. `endCellPastingHomeomorph_ends_iff A x` and `endCellPastingHomeomorph_symm_ends_iff A y` prove the same for root's actual simultaneous finite end-cell attachment homeomorphism, on the same actual W with every interior correction retained in the source baseline.

The original GlobalPair own-end zero/one-face iff is consumed directly. Original region bounds derive bottom height <1/2 and top height >1/2, excluding the opposite end on both local source and target. Globally, root's actual on-region point formula and outside-interiors literal identity supply the result. Inverse end iff follows by the actual homeomorphism inverse law. The existing true range-height iff theorems are reused, not new hypotheses.

## Verification

Official Lean 4.35.0 compiles the saved actual mathematical source on the first attempt and Audit, exit 0, zero warnings. All **12 owned declarations**, including 2 private readings and generated congruence declarations, pass the standard-three transitive axiom gate and unsafe/partial/implementedBy/owned-axiom rejection. Principal exact types and explicit #print axioms reports are in build/Audit-001.log; hashes and receipts in verification.json.

No root source, original pair, set, cell, region, map, model, or prerequisite was changed. No new smoothness, height iff, separation, end-preservation, gluing or flow certificate is assumed. End preservation is setwise membership iff, not pointwise fixation.

This closes original-boundary preservation of the actual finite simultaneous end-cell attachment. It does not claim interior-handle assembly, full handle calculus, 2/3 cancellation, product structure, DET, smoothing, or original Poincaré completion.
