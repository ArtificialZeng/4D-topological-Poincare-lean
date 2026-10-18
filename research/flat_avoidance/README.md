# Sigma-compact flat-neighborhood avoidance

Source: `formal435/Poincare4D/FlatAvoidance.lean`.

The principal theorem is
`Poincare4D.FlatAvoidance.exists_small_avoidance_of_flat_sigmaCompact`.
Its precise hypotheses are:

* `X` is a compact metric space;
* the obstacle `A` is sigma-compact;
* `A` has `HasFlatCellNeighborhoods`, meaning the actual collared Euclidean
  chart and boundary-avoidance data defined in `FlatCellBasis.lean`;
* the set `B` being moved is nowhere dense;
* `U` is open and `B ⊆ U`;
* `ε > 0`.

The conclusion is an actual homeomorphism `H : X ≃ₜ X` fixing every point
outside `U`, with `Disjoint (H '' B) A`, forward displacement below `ε`, and
inverse displacement below `ε`.

In particular, the theorem does **not** impose `A ⊆ U`, `closure B ⊆ U`,
compactness of `B`, or local compactness of the whole sigma-compact obstacle.
The module also proves density and closeness to any initial supported
homeomorphism in both directions.

## Proof obligations discharged

1. The intersection `A ∩ U` is sigma-compact: an open set in a metric space is
   a countable union of closed sets, and intersecting these with the compact
   pieces of `A` yields a countable compact decomposition.
2. Every resulting compact piece `C_n ⊆ A ∩ U` inherits
   `HasClopenCellBasis` from the flat-neighborhood condition of `A`; the basis
   is not required of the whole nonclosed obstacle.
3. The actual finite-chart and disjoint-region construction proves density
   for each `C_n`. The verified Baire argument simultaneously avoids all
   `C_n` by the compact nowhere-dense set `closure B`.
4. Every supported homeomorphism preserves `U`, since it fixes its complement.
   Therefore `H '' B ⊆ U`; avoidance of `A ∩ U` already implies avoidance of
   all of `A`. No containment of `closure B` in `U` is used.

The local geometric input remains the explicit collared flat-neighborhood
condition. No unproved equivalence with every literature convention for
tameness is asserted, and no four-dimensional recognition theorem follows
from this module alone.

## Verification

`lake build Poincare4D.FlatAvoidance` succeeded on Lean 4.35.0-rc3, 3187 jobs,
with no warnings or errors. The five declarations were independently queried
with `#print axioms`: only `propext`, `Classical.choice`, and `Quot.sound`.
No `sorry`, `admit`, new axiom, `opaque`, or `unsafe` declaration occurs in
the module.

`build.json` retains the command, version, and source hashes of this module
and its six local dependencies. Actual output is in `build.log` and
`axioms.log`, with `AxiomAudit.lean` and `axioms.json` supplying the audit
inputs and summary.
