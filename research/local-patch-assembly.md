> Subsequent completed assembly, 2026-10-16: the actual finite-cell induction
> is now `FiniteAdmissibleShrinking.exists_finite_right_shrinking`. The infinite
> alternating/closed-neighborhood/recursive-limit construction is now proved in
> `AlternatingShrinking`, ending in `nearHomeomorphism_of_flat_singularValues`.
> The relative finite/infinite version is also complete in
> `RelativeFiniteShrinking` / `RelativeSphereShrinking`; the latter fixes the
> original map over any closed regular target set. `RelativeShrinkingComplements`
> restricts the actual approximants to complement and puncture homeomorphisms.
> These sources build and have standard-only transitive axiom audits. See
> `research/finite_admissible_shrinking`, `research/alternating_shrinking`, and
> `research/sphere-shrinking-semantic-audit.md`. The remaining-step descriptions
> below are historical snapshots, not the current completion status.

# Actual local shrinking: current assembly boundary

This note records known source-level formalization steps, not a new mathematical
result, a completed infinite shrinking theorem, or a Poincare proof.

## Complete actual single-cell step

`AdmissibleDiagram.automaticSingleCell` starts from a primitive admissible
diagram on three standard four-spheres, an actual outer flat chart, a compact
core strictly inside its unit ball, whole-cell regularity for the target base
map, and the stated relation-neighborhood rectangle. It constructs:

- an actual inner closed cell and an actual new admissible diagram;
- unchanged source base map and a relation contained in the given neighborhood;
- the exact left-only singular-set change `A' = A \ U`, clearing the core;
- exact base-fiber and relation preservation over sets disjoint from the outer cell.

There are no input fields assuming a future shrinking step, no assumed retaining
cell or stretching map, no assumed inverse-image-cell extension, and no assumed
new common-part graph. The actual constructions use `StretchingGeometry`,
`FlatReplacementCellMap`, `LocalReplacementCommonGraph`, and
`AdmissibleLocalReplacement`.

`FlatReplacementCellMap` constructs the source disk with the proved regular
flat-boundary Schoenflies theorem, constructs the regular target cell and
boundary lift, and then uses Alexander extension with the correct inverse
boundary identity. The source is explicitly already a standard sphere, as
required for this sphere-shrinking argument.

`InnerFlatCell.exists_compatible_inner_chart` retains the original outer cell
and the whole chart range while clearing the inner sphere off the actual
sigma-compact obstacle. It never assumes flatness of the obstacle's closure.
The inner cell is concentric in the newly constructed chart, making its use
in retained radial expansion legitimate.

## Complete actual finite-cell selection

`QuantitativeCubicalCover` constructs the finite pairwise disjoint flat closed
cells, with arbitrary small diameter and refinement of an arbitrary open cover
of the compact core. It uses an actual Euclidean cubical grid, compact local
uniform-continuity estimates, controlled first avoidance, a finite selection of
cells meeting the core, inward shrink, and a second boundary-clearing avoidance.
Whole-chart uniform continuity is not assumed.

`AdmissibleTopology` derives the compact large-value part and an actual open
fiber-rectangle cover from the primitive diagram. `AdmissibleCellCover` refines
that cover by the actual small disjoint cells; their entire closed images
avoid the target singular closure and satisfy the rectangle condition. Each
large-value trace is compact and strictly inside its cell.

`AdmissibleDiameter` proves that removing a positive-scale large-value set from
the left-only singular part controls all right relation fibers. On the common
singular part, the exact actual common homeomorphism already forces singleton
right fibers. This avoids an incorrect requirement that every intermediate
one-cell patch shrink fibers in all the other cells as well.

`AdmissibleTranspose` constructs the genuine diagram with sides reversed,
including the inverse common homeomorphism. It is available for the subsequent
alternating shrinking iteration.

## Remaining finite-to-infinite connection

The single-cell operation has not yet been iterated over the selected finite
family. That proof must keep the other cells regular for the current target
map, preserve their whole preimages and original rectangle bounds, and maintain
the exact left-part deletion invariant. Protected inverse-image data is stronger
than pointwise equality on a domain subset and must actually be used when
comparing singular fibers. The final half-scale diameter theorem can then apply.

After finite replacement is proved, the genuine admissible shrinking lemma must
be alternated with transposition and closed-relation thickening to construct the
nested sequence used by `RelationLimit`. A completed Theorem 9.1 would still be
only one part of the Casson-handle/proper-h-cobordism route toward the original
four-dimensional recognition theorem. No publication or submission is claimed.

Individual module build logs and audits are in matching `research/` directories;
the latest unified build and source fingerprints are authoritative in
`research/build435/main-verification.json`.
