# R16 H2 A2a lane

## Frozen output and actual inputs

The frozen A2a deliverable is `Poincare4D.H2R5.BoundaryCollar U`, declared in
`H2R5TargetR21.lean:81` and used as the type of `H2F.SlabLayout.collar` in
the accepted R2 frame. Its fields are the continuous map
`C((P ⊕ U) × Set.Icc (0 : ℝ) 2, W U)`, a proof of `IsEmbedding map`,
and the identities `map (Sum.inl p, 0) = bottom (U : Set P) p` and
`map (Sum.inr u, 0) = top (U : Set P) u`, with zero taken in the interval
subtype. `H2FStatementsR2` imports this structure. Its `A2TargetR2` concerns
the downstream slab and push identities and remains A2b scope.

The parameters are the actual puncture `P` with its topology and the actual
open cap `U : Opens P` already fixed at realization entry. The cylinder
`W U` is literally `{(p,t) | t < 1 ∨ p ∈ U}` in `P × unitInterval`.
`ProperCobordism.bottom` and `ProperCobordism.top` construct the two actual
face inclusions. `CappedBoundary.cappedChartedSpace` and
`CappedBoundary.isManifold_capped` supply the inherited smooth atlas.
`AnchoredOutput seed` is produced by `H1FC.h1Target_of_i3_i4_i5` once I3–I5
are supplied. The A2a construction quantifies over the cap itself and needs
neither H1 output nor raw shells, layouts, or slab witnesses.

## Construction

Use `(p, a/8)` on the bottom and `(u.val, 1 - a/8)` on the top for
`a ∈ [0,2]`. The bottom membership follows from `a/8 ≤ 1/4 < 1` and the
top membership from `u.property`. Prove embedding of each branch by products
of the identity or subtype inclusion with an affine interval embedding.
Use `Homeomorph.sumProdDistrib` and the disjoint open height separators
`t < 1/2` and `1/2 < t` to combine the branches. For the supplemental
smooth compatibility certificates, use the open-subtype smooth inclusion
and lift lemmas for the actual cap, product smoothness and the standard
interval chart. Give the exact height identities for the actual cylinder
projection. The frozen structure itself requires no additional smooth or
height field.

## A2b interface

Fix one value of `BoundaryCollar U` as `S.collar` for
`S : H2F.SlabLayout L` on the same `W U`. All four carved pieces for chunk
`i` use this exact collar. Each `CarvedSlab S.collar Z` requires a compact
base in `P ⊕ U`, a nondegenerate subinterval of `[0,2]`, image formulas
for the carrier and its two endpoint faces, and full collar lines for its
side. `SlabPushR2 S i` needs the single joint map and its range for the
support predicate `x.val ∉ range S.collar.map`, plus start and
closed-embedding conditions on the supplied whole-shell push. A2b supplies
the footprints and the push.

## Result

T1 and T2 are complete. `A2XCollar` constructs `boundaryCollar U` and
proves disjointness, exact ranges, and the open neighborhood property.
`A2XSmooth` proves smoothness of the joint map and split differentials on
both strips. The official `A2XAudit` build checked the exact frozen type,
the A2b input specialization, and the allowed axiom closure. See
`HANDOFF.md` for the named receipts and the A2b interface.
