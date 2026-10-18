# Actual infinite sphere shrinking

`formal435/Poincare4D/AlternatingShrinking.lean` proves the complete sphere
near-homeomorphism conclusion under this project's explicit flat-neighborhood
hypothesis:

`nearHomeomorphism_of_flat_singularValues f hf hsurj hflat hND : NearHomeomorphism f`

Here `f : DiagramSphere -> DiagramSphere` is an actual continuous surjection,
`hflat` states `HasFlatCellNeighborhoods (SingularValues f)`, and `hND` states
nowhere density of those singular values. Sigma-compactness of the singular
set is derived from continuity on the compact sphere in the actual initial
diagram, rather than imposed as a future shrinking-step field.

## Construction and convergence

For an actual admissible diagram inside an actual open relation neighborhood:

1. Apply the proved finite right-shrinking theorem.
2. Construct a closed relation neighborhood preserving the strict right-fiber
   diameter bound, with an inner open neighborhood.
3. Transpose the actual diagram, apply the proved finite right-shrinking theorem
   in the swapped inner open neighborhood, and transpose back.
4. Construct a closed neighborhood preserving the resulting strict left-fiber
   diameter bound. It is contained in the first inner open neighborhood and
   therefore also inherits the first right-fiber bound.

This yields an actual admissible diagram and open/closed relation stage, small
in both fiber directions. No finite-step oracle is an input to any public
result; the code calls `exists_finite_right_shrinking` directly.

The stages are recursively constructed with radii `1/(n+1)`. Their closed
relations are nested because each next closed relation lies in the previous
open relation, which lies in its closed relation. Each closed relation has both
projections full, because it contains the relation of its actual admissible
diagram. Both fiber-diameter bounds tend to zero at the exact rate expected by
`RelationLimit.exists_unique_homeomorph_of_shrinking_relations`.

The compact closed-relation limit theorem constructs the homeomorphism and
its inverse continuity. Its graph is inside the initial arbitrary open
relation neighborhood. Applying this with
`Omega = {(x,y) | dist (f x) y < epsilon}` gives the stated uniform
near-homeomorphism conclusion.

## Scope

Both domain and codomain are explicitly the already standard four-sphere.
The theorem does not identify an unknown four-manifold with that sphere and
therefore is not the complete topological four-dimensional Poincare benchmark.
It proves the sphere shrinking component for the explicitly formalized
`HasFlatCellNeighborhoods` input; it does not silently identify that predicate
with every literature use of tame zero-dimensionality.

The theorem requires surjectivity explicitly. It does not infer surjectivity
merely from the condition that the set of multiple fibers is nowhere dense.

## Verification

Lean 4.35.0-rc3 builds the module with zero warnings. Both public theorem checks
in `research/AlternatingShrinkingAxiomAudit.lean` report only `propext`,
`Classical.choice`, and `Quot.sound`. The source and direct-dependency hashes
and commands are recorded in `verification.json`. A fresh independent semantic
review is being performed by the finite-step author on the frozen source.
