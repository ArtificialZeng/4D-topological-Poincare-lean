# After the actual periodic tube: shortest genuine next step

> Current update, 2026-10-16: complete one-step H4 charts, actual attachment homotopy invariance, all finite linear signed tower H4 atlases, and exact physical-boundary identification are now proved in the canonical stable196 baseline. The plan below is historical. Framing, general branching/infinite Casson-handle relative standardness, and final original-manifold recognition still require proofs.


> Implementation update: the protected whole tube, exact outer-torus parameter map, actual compact Hausdorff attachment, whole-parent nullity, retained outer collar and actual parent inward collar described below are now formalized in the 126-module rc3 stage. The actual attaching map is a homotopy equivalence, and the actual child collar absorbs a mapping cylinder. See `STATUS.md`, `research/build435/attachment-integration.json` and `research/actual-attachment-homotopy-type-gap.md`. The discussion below retains the earlier construction plan; required zero-framing comparison, full attachment edge charts, coherent pushout homotopy invariance and the complete original Lean formalization remain incomplete. The user's final version target is now latest official Lean v4.35.0, with isolated migration in `stable435/`.

Read-only research, 2026-10-16. No frozen Lean source was edited and no large
build or original comparator was run. This updates the **tube gap only** in
[casson-handle-core-entry.md](casson-handle-core-entry.md); its general
Casson-handle and final-theorem limitations still apply.

## What is now actually available

[BoundaryPeriodicTube.lean](../formal435/Poincare4D/BoundaryPeriodicTube.lean)
constructs `tube n : loopCircle × closedBall 0 (radius n) → BoundarySpace n`,
proves `isClosedEmbedding_tube`, `tube_center`, and an actual open embedded
restriction `interiorTube`. All core local inverse obligations are discharged.
Its central inclusion is the actual `BoundaryPeriodicGenerator` homotopy
equivalence. This is a real solid-torus neighborhood with a specific product
parametrization; no comparison with a required zero framing is asserted.

[GlobalSelfPlumbing.lean](../formal435/Poincare4D/GlobalSelfPlumbing.lean)
defines the child's actual `OuterTorus = sphere 0 3 × closedBall 0 r`,
`outerMark`, its closed embedding and its retained marked-region homeomorphism.
[GlobalPlumbingCollar.lean](../formal435/Poincare4D/GlobalPlumbingCollar.lean)
provides `collar`, `collar_zero`, `collarHomeomorph`, and
`outerMark_subset_interior_range_collar`. This is a genuine collar at the
**child's outer attaching solid torus**. It is not a proved inward collar at
the **parent's new generator tube**.

## First construct the actual attachment; do not wait for a normal form

1. Construct an explicit homeomorphism
   `E : child.OuterTorus ≃ₜ loopCircle × closedBall 0 δ`.
   For `(z,w)`, send its first factor to the circle coordinate of `z/3`,
   and its second to `(δ/r) • w`. Its inverse is `(θ,v) ↦ (3•exp(2πθ),(r/δ)•v)`.
   The actual APIs are `AddCircle.homeomorphCircle one_ne_zero`,
   `BoundaryPhaseCoordinates.phaseCircleHomeomorph`, and positive radius
   scaling; closed-disk scaling needs its actual norm/inverse proof.
   Keep orientation and the full normal coordinate explicit.
2. Compose E with the parent's actual tube and then boundary inclusion:
   `φ : child.OuterTorus → parent.Space` is an actual closed embedding.
   Form the actual quotient `AdjunctionSpace child.outerMark φ`.
   The actual compact Hausdorff pieces and attaching embeddings permit
   `Manifold.Attachment.adjunction_t2Space` and the two closed-inclusion
   theorems in `Topology/Manifold/Attachment/AdjunctionSeparation.lean`.
   Compactness follows from the continuous quotient of their compact sum.
   This constructs a genuine attachment of four-dimensional **pieces**;
   compact Hausdorffness alone does not recognize the result as a 4-manifold.
3. Prove the exact central marking identity with
   `GlobalPlumbingFilling.coreDisk_boundary` / `attachingCoreParameter`.
   `attachedCoreFilling` then supplies the actual child disk filling, and the
   parent's proved generator homotopy equivalence kills its entire old map.
   This algebraic step does not need a zero-framing claim. It also does not
   supply a manifold chart or one/two-handle cancellation.

For retaining the original attaching pair, first shrink the parent's tube
away from the old outer marking, preferably its retained compact collar.
The core's local part misses that collar by
`GlobalPlumbingCollar.disjoint_collar_localInclusion`; the outside part can
be bounded below radius 2 using `gamma_core_re`, `gamma_core_im`, and
`0≤t(1−t)≤1/4`. A compact tube-lemma argument then gives a positive disk
radius with the **whole** smaller tube disjoint from that collar. Do not infer
this whole-image statement merely from central-circle disjointness. The
public chosen-tube specification does not expose a range-in-periodicFamily
clause, so shrink the actual continuous tube or prove a stronger existence
consumer rather than silently using an unavailable range contract.

## The smallest missing four-dimensional chart argument

The parent tube is presently a 3D boundary open chart, not a 4D inward collar.
The child's outer collar alone cannot supply the missing parent side. The
shortest explicit candidate is to restrict `GlobalPlumbingRetraction` to a
short time on the non-outer lateral boundary containing the tube. This still
requires a **new proof of injectivity and open neighborhood image**; an SDR
is not an embedding or a collar theorem.

There is a useful concrete calculation to prove, rather than assume. Here
`R=2r` and `C=R/(R−r)=2`. For a local lateral point with physical radii
`max(a,b)=A∈[r,R]`, `min(a,b)=r`, the existing homotopy has radii
`((1+t)A−2tr, (1−t)r)` in the corresponding ordered branches. For `t<1`,
read t from the smaller radius and then recover A and both phases. At A=R
this fixes the base radius and contracts the normal radius, exactly matching
`outsideHomotopy` on both signed ports. Prove the full quotient inverse and
relative openness, then restrict to the compact tube. The existing SDR
fixes outer base radius 3 and is **not** a collar of the whole boundary.

Glue this proved parent half-collar to the actual child outer half-collar.
At the interior of the attaching torus obtain explicit R^3×R charts; at its
T^2 edge prove the actual corner-gluing/flattening charts. Away from the
attachment retain the known interior charts. A compact manifold-with-boundary
recognition also needs charts on all remaining boundary faces, including
outer-face corners. Smooth compatibility and rounding are additional work
if claiming Freedman's smooth statement. None follows solely from the
current topological interior atlas, T2, or boundary tube.

## Zero framing is a separate, presently unproved comparison

Primary source: Freedman, *The topology of four-dimensional manifolds*, JDG
17 (1982), 357–453, [printed pp.376–377, PDF pp.20–21](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=20).
The local PDF has SHA-256
`e1f8fa0954129889038b709a41e5583488e8527831351558af176b8326a713c7`;
these two scan pages were freshly rendered and visually checked in this pass.
The text distinguishes the zero parallel longitude, measured by signed
intersection of the core with a normal displacement, from the naive
self-plumbing inverse parametrization: the latter contributes twice the
signed kink count. Thus the child's raw `outerMark` normal product must
**not** simply be called the source's required zero framing.

There are two comparisons to make explicit: the child's corrected outer
longitude relative to its actual immersed disk, and the parent's chosen
periodic tube longitude relative to the standard zero-framed linking circle
of its one-handle. Define actual push-offs and prove the relative
intersection/peripheral invariant, tracking orientation and the signed
plumbing model. The periodic product by itself determines neither comparison.
`Topology/Manifold/ClosedSolidTorusTwist.lean` supplies actual twists by an
integer, preserving the central circle; it can implement a **computed**
correction after rescaling/reordering the disk and circle factors. It does
not prove that the required integer is 0, nor license importing ±2 without
the actual signed-model comparison.

Freedman's [p.378, PDF p.22](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=22)
uses zero-framed simple linking circles for the recursive finite towers;
[p.381, PDF p.25](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=25)
explains why zero framing matters to the limiting attaching-pair/end data.
No framing, collar, cancellation, or Euclidean-limit premise should be added
to the original final Poincaré theorem to bypass these construction proofs.
