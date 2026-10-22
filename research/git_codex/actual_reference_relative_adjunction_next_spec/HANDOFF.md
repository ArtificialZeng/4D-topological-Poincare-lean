# Ready contract for Claude-Q

## Concrete result already proved

- `Poincare4D.ActualReferenceRelativeAdjunction.sameActualBaseAdjunction`
- `Poincare4D.ActualReferenceRelativeAdjunction.originalBaseAdjunctionTarget_holds`
- `Poincare4D.ActualReferenceRelativeAdjunction.exact_original_base_adjunction_raw`

These use the same original witnesses from `Poincare4D.ActualSignedReferenceCapProof.signedReferencePairRawTarget_holds`, then `DifferentialGeometry.Topology.adjunctionHomeoOfLowerEquiv`. They produce actual base conjugation and the real upper-sublevel quotient, with all cell/lower formulas. The source maps `Ec₂/Ec₃` have not been promoted to ambient maps. The lower/vertical/base footprint squares into the fixed reference pair remain open.

## Next bounded proof

Exact frozen target: `Poincare4D.ActualReferenceRelativeAdjunction.originalReferenceFaceUnionTarget` at `source/OriginalReferenceAdjunctionTarget.lean:138`, hash `af857951544c57a30991f15df2a29fea8fdcc224dbc53b83fe340b6e1df8fe1b`. The actual continuous maps and marked homeomorphism of their union are outputs at lines 199–218. This target is OPEN, and its compilation is not a proof.

Suggested new exclusive Claude-Q scope, **subject to root allocation**:

`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_reference_marked_face_union/`

Freeze a byte-identical target copy or import the frozen object. Prove the exact proposition without changing its telescope, using the same single raw supplier witness branch. Retain richer supplier laws needed for actual face continuity/injectivity, especially `handleReparamLaws`; do not try to derive same-side injectivity from cross incidence alone. The present compact raw target intentionally does not republish every intermediate supplier law.

The needed topological consumer is `DifferentialGeometry.Topology.adjunctionHomeomorphOfFibers` in `DifferentialGeometry/Topology/Attachment/AdjunctionHomeomorph.lean:17`. It requires a quotient map from the sum, same-side injectivity, and exact cross fibres. Prove these for the actual and fixed reference faces, then compose their homeomorphisms with both pointwise laws. Compactness of each complete source face and Hausdorffness of W give the quotient-map route once continuity and surjectivity onto the literal union are supplied. The proposed common seam is `ClosedCell 2 × ClosedCell 2`, with source maps `(N,w) ↦ (N, ξ.symm (ell • signedParameter negative w))` and `(N,w) ↦ ((R.symm (e₂ • N)).val,w)`. Use the already-proved cap target inclusions to establish those are the whole cross fibres.

Continue only this finite gluing leaf. N5 remains an explicit external premise. The actual lower, vertical, and complete base-footprint squares, remote-cell protection, and product/cancellation transfer remain the separate leaves in `LEAF_DAG.json`. No successful relative adjunction, ambient extension, or product is a new premise.

## Short dispatch pointer

Supplier proof `96d2cc560de1caa49975b85a525e8f620625b098`, supplier report `6d5a9fc5d`; next contract at `CD/research/git_codex/actual_reference_relative_adjunction_next_spec/{HANDOFF,TASK,REPORT}.md` and frozen `source/OriginalReferenceAdjunctionTarget.lean`. Root authorized an exclusive empty-index window for this packet's exact-manifest local commit. Use the resulting commit ID reported with the handoff as the contract pointer. Do not present the earlier marked-core review commit as this contract.

Suggested dispatch text: “Continue the frozen `Poincare4D.ActualReferenceRelativeAdjunction.originalReferenceFaceUnionTarget` in a new exclusive `actual_reference_marked_face_union/` scope. Start with HANDOFF/TASK and the exact target. Reuse reference-cap supplier `96d2cc560` once, with the same original W/C₂/C₃/H₂/L/Θ₂/Θ₃/Fh/Hc and measured sign. Prove actual whole-face continuous maps, same-side/cross-fibre laws, and the marked union homeomorphism using `adjunctionHomeomorphOfFibers`. N5 stays explicit; no new ambient-extension, relative-adjunction or product premise. Lower/vertical/base full-footprint extension and remote protection remain separate. Preserve all attempts and audit every owned/private/generated/current declaration.”
