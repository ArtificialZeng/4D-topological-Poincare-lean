# CX-NATIVE-TOP-REGION-FRONTIER handoff

- Proof commit: `3f50f7f502327bd89cd60c85fea0f1ea51e1302f`.
- Author: Codex subagent `/root/progress_deepseek`, not external DeepSeek.
- Scope/worktree: `research/git_codex/native_top_region_frontier/`, `/Users/zeng/Lean4D-worktrees/codex`, branch `agent/codex`.
- State: AUTHOR_COMPILED_STANDARD3, not independently reviewed or integrated.

## Immediate API for DeepSeek/root

Add `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_top_region_frontier/objects` to the existing LEAN_PATH and `import TopNativeRegionFrontier`.

`Poincare4D.NativeTopRegionFrontier.nativeTopPoint_mem_interior_range A p z hz`

proves that the **original** `ActualBoundedEndPair.nativeTopPoint A p z` lies in the W-interior of the original nativeTopPoint range when `hz : morseNorm 4 z.val.1^2+2*z.val.2 < (A.qT p).R₂^2`. It retains the exact original F/A, native W topology and closed endRegion. No T2, smoothness, new nonempty-cap or closed-region open-map assumption is added.

## Bridge and proof

The original top χ has target U. The existing Mathlib `U.openPartialHomeomorphSubtypeCoe` with nonempty witness from p makes a genuine ambient P chart; original source and point values are proved unchanged. A full-W open strict-energy neighborhood uses actual inward height `1-physicalHeight`. Its points are explicitly reconstructed as original endRegion points, proving neighborhood containment in the original range. This supplies the true top CP1 which the DS bottom template alone did not yet express.

Official Lean 4.35.0 compiles the saved final source and Audit with exit 0/zero warnings. All **15 owned declarations**, including private/generated items, pass standard-three transitive axioms and unsafe/partial/implementedBy/owned-axiom rejection. Exact final type, principal #print axioms, receipts and hashes are in build/Audit-001.log and verification.json.

## Ownership and remaining work

The original bottom mathematical proof remains DeepSeek's (`85543b0a4`, author repair/compile `de1abf59035e072f5593c24320786cbaf8a1b312`). This new top bridge/CP1 is root-directed Codex implementation. The private elementary norm-continuity helper is existing mathematics and is not counted as a new result. No DS author file was changed.

DeepSeek owns bottom frontier/kernel/cap consumers and can now derive its top frontier counterparts by consuming this exact theorem. This package does not itself claim frontier equalities, DS078 completion, global pair gluing, cancellation, product, DET, smoothing or original Poincaré completion.
