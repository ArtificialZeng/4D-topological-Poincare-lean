# Actual avoidance from the explicit local cell basis

The source module is `formal435/Poincare4D/TameAvoidance.lean`.

## Proved statements

1. Closed subsets inherit `HasClopenCellBasis`: their chart traces are closed
   subsets of the original compact traces.
2. If `A` has that basis, `O` is open, `A ∩ O` is compact, and `B` is nowhere
   dense, there is an actual homeomorphism fixing `X \ O` and carrying `B`
   disjointly from `A ∩ O`. Compactness selects finitely many basis charts;
   the proved finite-chart move theorem clears their union even with overlaps.
3. For compact `A` in an open support region `U`, the local basis yields an
   actual homeomorphism fixing `X \ U`, moving `B` off all of `A`, and having
   forward and inverse displacement smaller than any specified positive `ε`.
   The proof uses the verified finite disjoint small-region cover, performs
   the finite-chart construction inside each region, and combines those
   disjoint supports. The bound is independent of the number of chart moves.
4. That actual construction proves the dense avoidance premise of the Baire
   step for each compact basis obstacle.
5. A countable family of compact obstacles with this basis admits dense
   simultaneous avoidance and an actual supported homeomorphism with both
   displacement bounds below `ε`.
6. The same conclusion holds for a sigma-compact obstacle `A` carrying the
   explicit basis: every compact set in its decomposition is closed and
   inherits the basis, so item 5 applies.

The ambient space in items 3–6 is compact metric; the set `B` in items 2–3
need only be nowhere dense. The Baire statements use compact nowhere-dense
`K`, as required for the open avoidance conditions.

There is no remaining movement or density assumption in these results.
`HasClopenCellBasis` is explicit Euclidean open-embedding and compact-trace
data, defined separately in `CellNeighborhoodBasis.lean`. This worker does not
claim an unproved equivalence between that input and every convention for
tame zero-dimensional sets, nor does this module prove four-dimensional
manifold recognition.

## Verification

`lake build Poincare4D.TameAvoidance` succeeded on Lean 4.35.0-rc3, 3183 jobs,
with no errors or warnings. All eight declarations were checked with
`#print axioms`; their only axioms are `propext`, `Classical.choice`, and
`Quot.sound`. No `sorry`, `admit`, new axiom, `opaque`, or `unsafe` declaration
occurs in this module.

`build.json` records the exact command, Lean version, and SHA-256 hashes of
the module and its four local dependencies. `build.log`, `AxiomAudit.lean`,
`axioms.log`, and `axioms.json` retain the actual verification evidence.
The worker did not modify the main aggregate import.

## Strength audit of the whole-obstacle basis

`BasisStrengthAudit.lean` proves that `HasClopenCellBasis A` implies
`WeaklyLocallyCompactSpace A`, and in a Hausdorff ambient space implies
`LocallyCompactSpace A`. Every basis chart gives a compact open neighborhood
in the obstacle subspace. This shows why imposing this basis directly on a
nonclosed sigma-compact obstacle can be unnecessarily strong: a rational-line
type sigma-compact zero-dimensional set need not be locally compact.

The countable compact-family theorem avoids that issue. The subsequent
`FlatAvoidance.lean` uses `HasFlatCellNeighborhoods A` and derives the compact
trace basis only for the individual compact pieces, rather than for all of
`A`. The strength audit compiled without warnings or errors, with only the
three standard axioms; see `basis-strength.log` and `basis-strength.json`.
