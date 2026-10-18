# Prepared canonical consumers: index two

This is a read-only integration preflight. It adds no proof, performs no target
compilation, and gives no canonical-write authorization. The old index-one
promotion is accepted at 759 canonical sources / 17,975 native name owners.
The five index-two sources have author evidence, but their pending independent
review and subsequent root acceptance are not substituted by that evidence.

All proposed destinations use
`Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.<OriginalModule>`.
The nine names are distinct and have no existing canonical basename or target
object. The only planned umbrella addition is the final IndexTwoDeformation
import. Its genuine source dependency traversal reaches all nine targets.

| Sources | Actual consumer retained by import-only migration |
|---|---|
| MultiCoordinateBlock | For the literal subset of E4 constrained in the selected finite coordinates, constructs the whole-E4 identity extension of an actual boundary-fixed homeomorphism. It proves continuity, inverse identities, actual coordinate-exterior fixation and the displacement bound. |
| MultiCoordinateSupportedFamily | Applies the already accepted full-dimensional radial compactification and joint Alexander construction, then restricts to the same selected-coordinate block. Retains all seven clauses: joint forward/inverse continuity, time0, all physical selected-coordinate boundaries, exterior radius3, central time1 with both source/image norms ≤3/2, and inclusion normalization. Index2 and index3 have literal nonempty four-dimensional models; this does not give an original Emb3 producer. |
| TwoSideDoubling | Both attaching-side coordinates are physical spatial coordinates. Constructs the outside identity extension and proves continuity/injectivity before native invariance of domain. No side-coordinate preservation is assumed of the inside embedding. |
| RelativeTwoSideTorus | Uses the actual cylinder family to obtain a full SidePair×torus homeomorphism, including surjectivity and joint inverse continuity. All four attaching faces are fixed pointwise; SidePair is never reduced modulo the period. The raw cylinder family is still a legitimate intermediate input at this layer. |
| IndexTwoModel | Defines original Emb2 as continuous injective maps of SidePair×closed spatial cube4, with actual attaching-boundary values and union-boundary-preimage equivalence. Builds the actual planar alpha chart, central cube3 inverse, open embedding, and isometric E4 coordinate presentation. |
| IndexTwoConjugatedFamily | Produces an actual open neighborhood of the original inclusion, rather than receiving a chosen cylinder certificate. Constructs the actual alpha inverse conjugation and proves complete side fixation, genuine boundary equivalence, uniform height error and central image bounds from that same original embedding. |
| IndexTwoTorusFamily | Consumes that very conjugated family to construct the relative torus homeomorphism, preserving physical sides, actual forward/inverse parameter continuity, inclusion normalization and the central cover formula. |
| IndexTwoBoundedLift | Produces the small-torus-chart inverse and actual forward/backward full lift. Proves inverse identities, complete side fixation, full product displacement ≤2, original-embedding open parameterization, and literal central agreement. It does not invoke global injectivity of the periodic cover. |
| IndexTwoDeformation | Conjugates the actual bounded lift into the selected-coordinate block, invokes all seven clauses of the supported Alexander producer, and forms the actual deformation `A(p,t).symm ∘ original_e`. Proves the resulting map remains in original Emb2, preserves the whole original physical source boundary, is inclusion on the entire central spatial unit cube at time1, normalizes inclusion for every time, and stays in any prescribed original compact-open neighborhood after an actually constructed parameter shrink. |

The final theorem is
`EdwardsKirbyMultiHandle.exists_original_indexTwo_deformation`:

```lean
(Q : TopologicalSpace.Opens Emb2) (hQ : inclusionEmbedding2 ∈ Q) :
  ∃ (P : TopologicalSpace.Opens Emb2) (hi : inclusionEmbedding2 ∈ P)
    (Ψ : C(P × unitInterval, Emb2)),
    (∀ e, Ψ (e, 0) = e.val) ∧
    (∀ e x, ‖x.2.val‖ ≤ 1 → (Ψ (e, 1)).1 x = inclusion2 x) ∧
    (∀ e t, EqOn (Ψ (e, t)).1 e.val.1 sourceBoundary2) ∧
    (∀ t, Ψ (⟨inclusionEmbedding2, hi⟩, t) = inclusionEmbedding2) ∧
    (∀ e t, Ψ (e, t) ∈ Q)
```

`sourceBoundary2` is the union of both full attaching-side boundaries and the
outer spatial-norm4 face. The center conclusion contains the whole SidePair.
The inclusion really witnesses membership in every produced neighborhood.
No target lift, isotopy, open-image, or final deformation certificate is an
original input. This does not assert arbitrary spatial-relative closed-set
control, the original index3 case, finite-handle fragmentation, global E–K
Theorem5.1, Lees/S2, or the original Poincare theorem.

The preflight source traversal and read-only cache index are preparation, not
an observation of a new Lean loader run. Prior peer gates are verified through
their exact frozen receipts, not repeated. The standalone declaration sum is
only a prediction: all canonical owners, anonymous instance names, and final
totals must be measured after the authorized native build. The preceding
353→352 generated-instance example is not hidden or used to force a count.
