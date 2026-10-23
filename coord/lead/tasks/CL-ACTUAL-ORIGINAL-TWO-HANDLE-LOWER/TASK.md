# Next Claude proof: whole original index-two handle and original lower-face marking

Status: **FROZEN COMPILED SPECIFICATION; PROOF NOT YET PROVIDED.**

## Deliverables and precise declarations

Prove both:

```lean
Poincare4D.ActualLowerAdjunctionNext.sameOriginalTwoHandleLowerTarget
Poincare4D.ActualOriginalTwoHandleLowerNext.originalTwoHandleLowerTarget
```

Their complete Lean statements are `source/OriginalTwoHandleLowerTarget.lean` and `source/OriginalTwoHandleLowerFullTarget.lean`; they are the specification, not abbreviated prose. Hashes are in `TARGET_FREEZE.json`. `source/OriginalTwoHandleLowerRawConsumer.lean` expands the COMPLETE original theorem and proves that the strengthened result retains the previous original lower-adjunction theorem. Compile a real producer against this exact raw consumer.

The helper accepts intermediate SAME C₂/H₂/p₂/Θ₂/Kb/Eb/Ec₂ and already available laws. The full original theorem must produce those intermediate laws from original data, with **no new original assumptions**. In particular, neither `ActualTwoFaceParameter`, an extended whole-handle chart, a successful actual cancellation, nor an arbitrary-Θ₂ extension is permitted as a new input.

## What to construct

`OriginalTwoHandleLowerData` contains:

1. `sourceEquiv` on the WHOLE original `cellSpace F c₂ (.inl p₂)`; its value is forced to be SAME `Eb` after canonical index transports. The first coordinate is unchanged.
2. The SAME original Θ₂ outgoing formula on the complete closed outgoing face, both incoming/onFace and outgoing membership equivalences.
3. `actualCellEquiv` from the range of the literal original `q ↦ (H₂ (C₂.cut.cellCopy ⟨.inl p₂,q⟩)).val` to actual reference `H2`.
4. Its value at EVERY original q is exactly `ReferencePair.φ2 (Ec₂ (sourceEquiv q))`.
5. The ENTIRE original incoming face maps exactly to `H2 ∩ slab Base`, including iff and image equality.
6. For each original `q` satisfying literal `onFace`, the actual lowerCopy/attaching and cellCopy points coincide under SAME H₂ and have the SAME parameterized model value at height zero.

The full target also keeps SAME `SameLowerAdjunctionFootprint` in the SAME Nb/pb branch. Nothing shrinks original radii or replaces source parameterizations.

## Reuse the actual producer; do not build a second cone

`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_signed_belt_disk_normalization/source/SignedBeltDiskTarget.lean:30–53` already gives SAME Eb on the whole standard handle, first-coordinate and second-norm preservation, its complete outgoing Kb law and attaching-region law. Use this Eb after canonical dimension transports. `actual_signed_reference_cap_transfer/source/OriginalReferenceCapsTarget.lean` already gives SAME Ec₂ first-coordinate preservation. A fresh radial/cone extension of Kb is unnecessary and may break witness identity.

The actual Θ₂ coordinate law is ALREADY an output of:

- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_two_critical_marked_composition/source/CompositionTarget.lean:130–139`.
- Its actual proof is `twoCriticalMarkedCompositionTarget_holds`.
- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_same_flow_fived_pullback/source/OriginalFiveDPullback.lean:62–65` destructs that producer and discards the forward/inverse Θ₂ fields using placeholders immediately before `hmark1`.

Replay the accepted `OriginalFiveDPullback` original-data construction ONCE in your new scope, retaining that forward field as `hΘ₂f`. Keep its chosen B₃ and original HandleSquare assembly. Do not rebuild its suppliers, invoke the original producer twice, or assume an arbitrary exported Θ₂ has the coordinate law. At the terminal branch derive the SAME old lower footprint using `sameLowerAdjunctionTarget_holds`, apply your new helper with the already retained Eb/Ec₂ laws, and add the new output.

## Immediate source API and consumer

- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/all_strata_common_cut_attachment/AllStrataCells.lean`: `cellSpace`, literal `onFace`, `cellMap_embedding`, `cellMap_lower_iff`.
- The sibling `AllStrataAdjunction.lean`: `allCellMap_injective`, `continuous_allCellMap`, actual `adjunction_coherence`, original `lowerCopy`/`cellCopy`.
- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_pointwise_marked_crossing/source/PointwiseCrossing.lean`: index transports and `freeFaceParameter`.
- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/reference_23_pair_model/source/ReferencePairModel.lean`: actual `φ2`, full attaching image `φ2_attach`, and reference `cp3Target_holds`.
- `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_reference_relative_adjunction_next_spec/source/ActualReferenceBaseAdjunction.lean`: same actual base adjunction.

For source-to-actual-cell realization use the actual cellCopy injectivity/topological embedding and compactness of the source, or the existing precise API. The helper does not assume new global `Continuous g`; do not smuggle such a premise into the final target to use a convenience theorem.

The immediate consumer is the future actual lower/vertical relative extension connecting SAME original Morse attachment to the SAME reference handle pair. This whole-cell package gives the required lower-face values. It DOES NOT yet give compatibility with pb on an OPEN overlap; that remains an explicit next geometric obligation. Do not label global extension or actual cancellation complete.

## Scope and acceptance

Suggested exclusive Claude scope: `research/git_claude/actual_original_two_handle_lower/`, to be assigned by root. Existing Claude and Codex suppliers are read-only. This is actual proof work, not another audit. Use original frozen files unchanged, official Lean 4.35, the inherited environment with the new objects directory prepended, bounded source-bound builder, literal raw consumer, and all-owned standard-three-axiom/safety audit. Preserve failed attempts. Report proof/handoff SHAs and exact receipts. Do not push. Request the appropriate worktree index only for your own scope.

Both helper AND full original target must be proved. A helper-only result may be recorded as partial, but cannot mark this task complete. N5 remains explicit; no original Poincare/DET/cancellation claim is authorized by this leaf.


Assigned by Codex under current user authority. Exclusive author: Claude-Q, /Users/zeng/Lean4D-worktrees/claude-q, agent/claude-q. Exclusive new scope: research/git_claude/actual_original_two_handle_lower/. Mathematical implementation choices remain with the author. Start with a Git ACK; no new session, model/account change or provider fallback. Preserve both prior tasks and their receipts. If existing subscription capacity is exhausted, retain WIP and report the concrete provider condition.
