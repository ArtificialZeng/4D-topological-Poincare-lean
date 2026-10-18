# Actual relative infinite sphere shrinking

`Poincare4D.RelativeSphereShrinking` proves uniform homeomorphism approximation
of an actual continuous surjection between already standard four-spheres,
with exact agreement over any closed regular target set. Its principal result is
`exists_homeomorph_approximating_flat_singularValues_fixing_closed`.

The map must have nowhere dense singular values with the explicitly formalized
`HasFlatCellNeighborhoods` property. Sigma-compactness is derived by the actual
initial admissible diagram. The regularity premise is
`Disjoint C (SingularValues f)`, and the conclusion for each positive epsilon is
an actual homeomorphism `e` satisfying both
`dist (f x) (e x) < epsilon` for every `x` and
`e x = f x` whenever `f x` belongs to `C`.

## Fixed graph and actual finite steps

The general theorem
`RelativeSphereShrinking.exists_homeomorph_in_open_relation_fixing_graph`
retains a marked subgraph `G` of an actual admissible relation. Both endpoints
of every marked pair have the same current base value in the closed regular
target set. Each stage directly calls the proved
`exists_relative_finite_right_shrinking` twice, with a transposition between
the calls. It does not assume a shrinking-step oracle.

The first actual finite step preserves every marked pair because its old
left base value lies in `C`. Its left base map remains unchanged. Upon
transposing, the relation's base equality proves that the swapped marked pair
also has base value in `C`. The second actual finite step thus preserves the
swapped graph. Transposing back preserves the original graph, and the new
relation's base equality transports its regular base marking to the new left
map. This tracking does not require the later left base map to equal the
initial map `f`.

Closed relation neighborhoods are selected inside the previously constructed
open neighborhoods. They contain the actual current diagram and therefore
contain `G`. The two finite steps and two neighborhood selections give both
fiber diameter bounds. Recursion with radius `1/(n+1)` supplies nested closed
relations with full projections and vanishing fiber diameters. The actual
closed-relation limit theorem constructs a homeomorphism whose graph contains
every marked pair. Choosing
`G = {(x,y) | f x = y and y belongs to C}` gives exact agreement with `f` over
the complete preimage of `C`.

## Marked restricted-map wrapper

`disjoint_singularValues_of_marked_preimage_homeomorph` derives regularity from
an actual homeomorphism `k : (f preimage C) ≃ₜ C` together with its explicit
marking `(k x).val = f x.val`. The marking makes injectivity apply to the
actual map `f`, rather than to an unrelated homeomorphism between those
underlying spaces. The final theorem
`exists_homeomorph_approximating_flat_singularValues_fixing_marked_homeomorph`
uses this derived regularity.

## Verification and scope

Lean 4.35.0-rc3 builds the module successfully in 3439 jobs, with no warnings.
All four public declaration axiom checks report only `propext`,
`Classical.choice`, and `Quot.sound`; the source contains no `sorry` or new
axiom. Commands and source hashes are recorded in `verification.json`.

An independent agent has also reviewed the frozen source semantically, checked
it directly with Lean, repeated all four public axiom checks, and confirmed
that its twelve recorded source/dependency hashes remained unchanged. This
review passed without corrections; its report is
`research/relative-sphere-shrinking-semantic-audit.md`, with independent evidence
in `research/relative_sphere_shrinking_semantic/`.

Domain and codomain are already the standard four-sphere. This module proves
the relative sphere-shrinking component under the precise formalized flat
singularity premise. It does not construct the Casson-handle gap quotient,
identify an arbitrary four-manifold with a sphere, or assert the complete
four-dimensional Poincare benchmark.
