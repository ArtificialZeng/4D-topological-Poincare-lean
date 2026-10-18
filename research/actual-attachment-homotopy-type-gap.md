# Actual child inclusion: precise homotopy-type gap

The mathematical target below is part of the formalization of the existing
proof. Several formerly missing inputs now have checked Lean implementations;
the complete child-inclusion homotopy equivalence is still pending.

## Checked inputs and current boundary

* `AttachingMarkHomotopy.attachingHomotopyEquiv` has forward map exactly the
  actual protected attaching map. Its normal contraction and the actual core
  generator prove this equivalence, without a new geometric hypothesis.
* `ChildOuterCollarAbsorption.absorption` is the actual homeomorphism from the
  child's mapping cylinder to the child. `absorption_free_end` identifies the
  marked end pointwise with `outerMark`.
* `ActualAttachmentCylinderComparison.comparison` transports the actual
  ordinary adjunction by this marked homeomorphism. Its parent branch is fixed
  pointwise, and its cell branch is exactly the actual absorption. This new
  module has passed compilation, all ten public axiom queries and independent
  review; its isolated latest-stable migration is separate.
* `MappingCylinderFreeEndHEP` now contains an explicitly constructed prism
  retraction and the ordinary homotopy extension theorem for the actual child
  outer mark. The author's full public audit has passed; independent review
  is in progress. It does not silently assert extension relative to two path
  endpoints.

The relative deformation, double-cylinder invariance, and actual ordinary
child-inclusion equivalence have now also been completed in
`MappingCylinderFreeEndStrong`, `DoubleCylinderHomotopyEquiv` and
`ActualAttachmentHomotopyType`. The more general actual-collar comparison
`CollaredPushoutHomotopy` supports `FiniteActualPlumbingTower`: its genuine
recursive compact quotients have derived last-child equivalences, actual
child-core fillings and whole previous-stage nullhomotopies. All 135 modules
and 2544 axiom queries passed the unified official Lean 4.35.0 gate.

The outstanding work is now the complete compact four-manifold boundary
structure, framing, the required infinite tower and relative Casson-handle
standardness, and application to the original manifold. The complete
Poincare Lean theorem is still absent. The analysis below records the
original routes; its descriptions of the comparison steps as missing are
historical and superseded by the checked implementations above.

Write `A = OuterTorus`, `B = Space childNegative`, `X = Space parentNegative`, `i = outerMark childNegative`, `f = ActualPlumbingAttachment.attachingMap parentNegative`, and `P = AdjunctionSpace i f`. The desired conclusion is that the **actual** `childInclusion : B → P` is a homotopy equivalence. It does not follow merely from the already proved nullhomotopy of the parent inclusion.

## Correct mathematical conditions

A closed Hurewicz cofibration `i` and a homotopy equivalence `f` suffice: compare the spans `B ← A → A` and `B ← A → X`, with vertical maps `id_B`, `id_A`, and `f`. The homotopy gluing lemma gives the desired equivalence of ordinary pushouts, with forward map exactly the child inclusion. No manifold recognition, simple connectivity, or CW approximation is needed. The relevant primary statement is [May–Ponto, *More Concise Algebraic Topology*, §2.1, Lemma 2.1.3 and Corollary 2.1.4, printed pp. 26–27](https://www.math.uchicago.edu/~may/PAPERS/116.pdf). The latter compares the double mapping cylinder with an ordinary pushout when one attaching leg is a cofibration. This citation verifies the external theorem; it is not an available Lean theorem.

The actual `f` should be proved an equivalence directly. Let `p(z,w)=circleCoordinate(z)` and `s(c)=(circleCoordinate.symm(c),normalZero)`. Normal contraction gives `s ∘ p ≃ id_A` and `p ∘ s = id`. The exact `BoundaryTubeMarking.attachMap_core` identifies `f ∘ s` with `BoundaryPeriodicGenerator.spaceCircle`, whose homotopy equivalence is already proved. Thus `f ≃ spaceCircle ∘ p`, yielding an equivalence with forward map exactly `f`. This is a short missing consumer proof, not a new geometric premise.

## A completely explicit HEP from the existing child collar

The existing `GlobalPlumbingCollar.collar childNegative : A × I → B` is a closed embedding. Its half-open image is the actual open outside region with base norm greater than 2; the endpoint at time zero is exactly `i`. Consequently its relative frontier away from the marking is only the time-1 face. This real coordinate fact is stronger than just a closed embedding with image containing the marking.

One can retract `B × I` onto `(B × {0}) ∪ (i(A) × I)` without invoking an NDR structure. In collar coordinates `(a,s,t)`, use two closed regions:

* If `t(1−s) ≤ s`, send the point to bottom time zero and collar depth `(s−t(1−s))/(1−t(1−s))`.
* If `s ≤ t(1−s)`, send it to the marking point `i(a)` at side time `t−s/(1−s)`.

The first denominator is at least `1/2` on its region; the second is at least `1/2` on its region. The formulas agree on the overlap, fix the bottom and side, and give `(c(a,1),0)` on the collar's time-1 face. Extend by `(x,0)` outside the collar. Closed-cover pasting and the actual collar inverse prove continuity. Composing this retraction with any compatible bottom map and side homotopy proves the full HEP. This gives an actual route from the child collar to cofibration; it does not assume HEP as a field.

## Shortest existing API route

An even shorter comparison may bypass the general HEP layer. The reference theorem

`DifferentialGeometry.Topology.Collar.exists_attachment_homeomorph`

in `DifferentialGeometry/Topology/Collar/Attachment.lean` constructs `MappingCylinder i ≃ₜ B` from the actual compact collar and an open initial subcollar. Its free endpoint `(a,1)` maps **exactly** to `i(a)`; its original-`B` branch is an explicit collar rescaling. Choose, for example, collar scale `ε=1`, `δ=1/2`, and `a=1/8`; the required smaller open collar is proved from the actual norm formula, or from the relative-open collar image and its open neighborhood. Attach `X` along the free endpoint and transfer this homeomorphism through the actual adjunction. This identifies the actual double mapping cylinder with the ordinary pushout under the marked `A`. It avoids proving a general cofibration API merely for this comparison.

The remaining genuine algebraic-topology work is homotopy invariance of the double cylinder under `f`. A naïve inverse built from an arbitrary homotopy inverse `g` has a seam-coherence problem: the homotopies `gf ≃ id_A` and `fg ≃ id_X` need not satisfy the required triangle compatibility. A proof must build the compatible two-parameter homotopy (or prove the standard cofibration/gluing lemma), rather than simply state that the two homotopies descend.

## Exact local library inventory

* `Topology/Attachment/MappingCylinder.lean`: actual `MappingCylinder`, `mappingCylinderOriginal`, `mappingCylinderProduct`, `mappingCylinderRetract`, `mappingCylinderHeight`, seam identities, and embedding/closed-embedding results. It contains no mapping-cylinder deformation homotopy or general gluing equivalence theorem.
* `Topology/Attachment/MappingCylinderGluing.lean`: `mappingCylinderDesc` and pointwise formulas; `mappingCylinderHomeomorphOfClosedCover` requires actual closed embeddings, collision control, and a covering equality. These are useful quotient constructors, not homotopy invariance.
* `Topology/Collar/Attachment.lean`: the actual collar absorption theorem above. `Attachment/Reparametrization.lean` provides `adjunctionHomeomorphOfCellEquiv` and boundary reparameterization for transporting the resulting homeomorphism.
* `Topology/Homotopy/BallHomotopyExtension.lean`: `exists_continuous_ball_homotopy_extension` is specifically the ball/sphere pair. It cannot be applied to this solid-torus marking without a real reduction. `BallPrism.lean` is a model for the explicit prism retraction proof, not a general HEP theorem.
* `Topology/Homotopy/DeformationRetract.lean`: `StrongDeformationRetract.toHomotopyEquiv` consumes an already constructed relative deformation. It does not derive one from a homotopy equivalence and a collar.
* Mathlib `Topology/Homotopy/Equiv.lean`: composition, products, and explicit homotopy equivalence constructors suffice for the short actual `f` consumer. No topological Hurewicz-cofibration or ordinary-pushout gluing theorem was found by searches for `cofibration`, `NDR`, `homotopy extension property`, or homotopy-pushout phrases in the reference topology tree and Mathlib topology tree. Abstract model-category cofibration classes elsewhere do not provide this topological instance or the missing geometric proof.

The substantive next kernel should therefore be either the actual collar-to-prism HEP followed by a proved gluing theorem, or actual collar absorption followed by a proved double-cylinder homotopy-invariance theorem. Proving only `f` is an equivalence and naming a gluing field would leave the main gap unchanged. Even a completed child-inclusion equivalence does not establish stage manifold structure, framing, Euclidean Casson-handle interior, or the four-dimensional Poincaré endpoint.
