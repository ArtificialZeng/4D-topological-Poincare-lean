# Quantitative actual disjoint flat-cell cover: the tiny-cell gap is now proved

New source modules:

- `formal435/Poincare4D/ScaledCubicalGrid.lean`;
- `formal435/Poincare4D/QuantitativeCubicalCover.lean`.

These extend the concrete grid and inward/second-avoidance construction in
`research/finite_flat_cell_cover/`. The missing quantitative control described
in that earlier checkpoint is supplied by these new theorems.

## Full proved S4 statement

`exists_finite_disjoint_small_flat_cell_cover_sphere4_refining` assumes:

- A⊂S4 is sigma-compact, has the explicit `HasFlatCellNeighborhoods` condition,
  and is nowhere dense;
- C⊂A is compact;
- V_α is any family of ambient open sets covering C;
- ε>0.

It constructs a finite family ξ_i:R4→S4 of **actual full-domain open embeddings**
such that:

1. C lies in the union of ξ_i(ball(0,1));
2. ξ_i(closedBall(0,1)) are pairwise disjoint;
3. every ξ_i(sphere(0,1)) misses all of A;
4. every ξ_i(closedBall(0,1)) has diameter strictly less than ε;
5. for every i there is an α with ξ_i(closedBall(0,1))⊂V_α.

There is no hidden initial-cell-partition, desired-cover, movement-existence,
Baire-conclusion, uniform-chart-continuity, or puncture-existence hypothesis.
The generic chart version requires an actual chart containing C; in the S4
version the chart and a puncture outside closure(A) are constructed from nowhere
density. `exists_finite_disjoint_small_flat_cell_cover_sphere4` specializes the
open cover to one prescribed open U⊃C and gives containment of every closed cell
in U.

## How the quantitative obligations are actually proved

The scaled concrete grid retains its whole-space Euclidean charts, disjoint
interiors, nowhere-dense skeleton, and coverage away from that skeleton. Every
pair of points in a scaled open tile is less than its mesh apart.

`exists_mesh_and_movement_control` chooses a positive mesh m and a positive
movement tolerance η from the actual compact chart preimage of C. Specifically:

- compact φ^{-1}(C) fits strictly inside a coordinate ball of radius R;
- compact C has a positive thickening margin inside the open image φ(ball(0,R));
- inverse η-small displacement puts H^{-1}(C) inside this image;
- continuity of φ on the compact closed ball of radius R+1 gives a genuine
  uniform coordinate tolerance there;
- choosing m≤1 and below that tolerance keeps every tile meeting H^{-1}(C)
  in this larger coordinate ball;
- forward η-small displacement then puts each perturbed tile meeting c∈C
  inside a chosen small ambient ball around c.

A Lebesgue number for the requested open cover and ε determine the target
radius. The first supported avoidance uses the actual selected η and m.
The finite subcover is indexed only by tiles **known to meet C**, each with a
chosen point of intersection. This is necessary for the small-ball estimates;
there are no uncontrolled unused tiles in the output.

Finally the previously constructed inward/second-avoidance kernel produces closed
cells contained in those already controlled open tiles. Thus no bound on the
second perturbation is needed: containment preserves both open-cover refinement
and the diameter bound. The second perturbations fix C and clear the new
boundaries off all of A.

## Verification and remaining scope

Both new modules build on Lean 4.35.0-rc3 with no warnings. All twelve public
constructions and theorems were checked by `#print axioms`; their transitive
axioms are limited to `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`
or new axiom is used. Actual evidence: `build.log`, `axioms.log`,
`AxiomAudit.lean`, and `verification.json`. Existing verified modules and
aggregates were not edited.

This discharges the actual tiny-disjoint-flat-cell cover obligation needed for
the large-fiber compact set, including varying-point fiber-neighborhood
refinement. It does not by itself produce the large stretching cell B', the
required stretching homeomorphism, the full admissible local replacement, its
iteration, or the original Poincare theorem. The explicit flat-neighborhood
condition is still the controlling geometric input; no equivalence with every
literature convention for tameness is asserted.
