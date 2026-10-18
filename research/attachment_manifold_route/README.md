# Actual attachment: the remaining manifold construction

This directory proves the partial-boundary **edge model**, then records the
remaining comparison with the actual plumbing attachment. The frozen main
sources, their statements, and their hypotheses are unchanged. All new Lean
files use official Lean 4.35.0 and the isolated stable dependency tree.

## What is now proved

`EdgeSlice.lean` defines the actual ordinary adjunction

```
Q = {(x,y) | 0 ≤ x ∧ 0 ≤ y},    H = {(u,v) | 0 ≤ v},
EdgeSlice = (Q ⊔ H) / ((s,0) in Q ~ (s,0) in H, s ≥ 0).
```

`Poincare4D.AttachmentManifoldRoute.edgeSliceHomeomorph : EdgeSlice ≃ₜ H`
is an explicit homeomorphism. On the child it is `(x,y) ↦ (y,√x)`;
on the parent it is `p ↦ (-(squareRoot p).y,(squareRoot p).x)`.
The inverse is pasted on the two **closed** half-planes. Their overlap agrees
by the actual adjunction relation; the two inverse identities are proved.
This includes the origin, where a differential argument would not apply.

`AdjunctionProduct.lean` proves, for every locally compact space `T`,

```
AdjunctionSpace (i × id_T) (f × id_T) ≃ₜ AdjunctionSpace i f × T.
```

Continuity of the inverse uses the actual quotient map and the locally
compact product theorem. It is not an assumed interchange of quotient and
product. Applying it with `T = ℝ × ℝ` gives

```
edgeFourHomeomorph : EdgeFour ≃ₜ (H × (ℝ × ℝ)),
EdgeFour = AdjunctionSpace (childRay × id) (parentRay × id).
```

The child/parent formulas are exact equalities on both actual quotient
inclusions. This is a four-dimensional edge model with its actual quotient
topology. It is **not yet a chart on `ActualPlumbingAttachment.Next`**.
The square-root maps only assert topological regularity, as required for C⁰.

## Existing geometry that can supply the actual comparison

The statements below were read in the stable sources, rather than inferred
from their names.

* `ActualPlumbingAttachment.Next p c` is the ordinary adjunction of the
  actual child `outerMark c` to the actual parent `attachingMap p`.
  Its compactness, Hausdorffness, and both closed embeddings are proved.
* `BoundaryTubeMarking.boundaryMark` is exactly the protected tube composed
  with `torusCoordinates`; `attachMap` then applies the boundary subtype
  inclusion. `torusCoordinates` uses the actual sphere-to-circle map and
  the positive disk scaling `w ↦ (δ/r) • w`.
* `BoundaryProtectedTube.radius_lt` gives `0 < δ < δ₀`, and
  `tube_eq_original` identifies the protected tube with the original tube
  restricted to the closed radius-δ disk. Thus **every edge point** of the
  protected tube lies in the larger original `interiorTube` open chart.
  This gives boundary coordinates on both sides of the attaching disk edge.
* The protected whole tube avoids the whole retained compact collar.
  `GlobalPlumbingInwardCollar.collarHomeomorph` and
  `isOpenEmbedding_collarToSpace` identify `Side × Ico 0 1` with the actual
  open off-core, off-old-collar region `Q`.
* `OuterCornerChart.outerCornerMap` is an actual open embedding of the
  unflattened two-deficit/two-phase source into the child. It describes
  the corner `‖base‖ = 3`, `‖normal‖ = r`, including both boundary faces.

Only the smaller protected tube is proved to avoid the old collar. Do not
assert this for the entire larger original tube. Instead, pull back the
open `Side` through `interiorTube` at the chosen edge point and restrict the
coordinate neighborhood. The actual whole Side collar supplies the inward
coordinate on this restricted open boundary neighborhood.

The marked collar restricted to `OuterTorus × Ico 0 1` alone is insufficient
at an attaching edge: it contains no transverse points outside the closed
attaching disk. The larger tube chart above is essential.

## The next narrow proof, without a manifold oracle

At an attaching edge, use the following coordinates before any flattening:

1. Child: `x = r − ‖normal‖ ≥ 0`, `y = 3 − ‖base‖ ≥ 0`, and two short
   phase coordinates. The existing corner source stores base deficit
   first, so explicitly swap its two deficit coordinates.
2. Parent boundary: use the larger tube chart and set
   `s = r − (r/δ) * ‖transverse‖`. Allow `s < 0`, since the larger tube
   has points beyond the protected radius δ. Add the actual inward collar
   coordinate `t ≥ 0` and the corresponding two phase coordinates.
3. Prove from `torusCoordinates` that the attaching trace is exactly
   `(x,0,angles) ~ (s=x,t=0,angles)`. The circle-coordinate and positive
   disk-scale formulas must establish the angle agreement; arbitrary chart
   compatibility is not an admissible substitute.
4. Choose small matching neighborhoods on both pieces. Prove their union
   is saturated for the actual attachment relation and its quotient image
   is open by checking the **full** quotient preimage in both summands.
5. Construct the actual restricted-attachment/`EdgeFour` comparison and
   prove both inverse identities. The actual cross-branch equality
   criterion `adjunction_cell_eq_lower_iff` controls injectivity. Restrict
   `edgeFourHomeomorph` to the corresponding open set and convert its target
   to the standard `EuclideanHalfSpace 4` model.

Steps 3–5 are not proved in this directory. They are the precise missing
actual-edge-chart obligation, not a field added to a proposed stage.
Away from the attachment, branch maps restricted to open complements have
open images by the same full-preimage argument. Interior attaching-disk
points instead glue two half-lines to a real line; they need the analogous
actual seam comparison. These three classes must cover every actual point
before assembling `ChartedSpace` and its C⁰ manifold instance.

## Why the existing generic library does not finish this step

* `Topology/Attachment/Basic.lean` provides the actual quotient map,
  continuous descent, coherence, and cross-branch equality criterion.
* `Topology/ClosedCover.lean` provides `ContinuousMap.liftClosedCover`;
  it is used for the proved inverse above.
* Mathlib `Topology/CompactOpen.lean` provides
  `IsQuotientMap.continuous_lift_prod_left`; its locally compact unchanged
  factor is explicitly supplied in `AdjunctionProduct`.
* `Manifold/BoundaryCollar/SeamAtlas.exists_boundaryAttachment_signed_seam`
  requires `IsManifold … ∞`, compact **whole canonical boundary**, and the
  whole-boundary mapping-cylinder attachment. The existing plumbing result
  is C⁰, and the present attaching solid torus is only part of the boundary.
* `Manifold/GluingAtlas.exists_smooth_atlas_ofTransitionMaps` uses open
  overlap data and smooth transition maps. The two closed ordinary-adjunction
  branch inclusions do not satisfy its open-inclusion premises.
* `Topology/Collar/AttachmentSeam` constructs a continuous mapping-cylinder
  seam and gives a realization formula under explicit realization data.
  It does not already prove the partial ordinary-adjunction edge chart.

## Finite actual towers

`FiniteActualPlumbingTower.Linear.presentation` defines the actual recursion;
it does not store manifold or collar conclusions. To extend the one-step
atlas argument, prove that the last-child inclusion restricted to its open
off-core/off-old-collar `Q` has open image in the current stage. Its full
quotient preimage on the preceding stage is empty, since `Q` avoids the
incoming child outer mark. Closed embedding or pointwise disjointness alone
would not imply this open-neighborhood statement. Transport the actual
normalized boundary/collar coordinates on `Q`, and apply the same seam and
edge comparisons to the next child. Preserve this invariant by induction.

`RetainedAttachmentCollar` already preserves an actual open neighborhood of
the original outer mark, so that collar need not be assumed anew. A homotopy
equivalence of stages supplies no chart and is not used for this purpose.
The existing linear single-kink finite tower is the scope of this route;
general branching handles, required zero framing, the infinite Casson-handle
manifold, and the final Poincaré theorem are not conclusions here.

## Verification

`evidence/verification.json` records actual official-stable compilation,
every explicit public declaration's axiom query, and source/dependency hashes.
Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. No frozen
main source is modified. The new models have no manifold, edge-chart,
homotopy-extension, or framing premise.
