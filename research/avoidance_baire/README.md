# Supported avoidance: verified Baire step

Source: `formal435/Poincare4D/AvoidanceBaire.lean`.

The module proves the following statements for a compact metric space `X` and
an arbitrary support region `U`.

* If `K` is compact and `A` is closed, the set of supported inverse pairs with
  `Disjoint (h '' K) A` is open. The proof first derives a positive uniform
  forward tolerance from compactness of `h '' K`; no inverse tolerance is
  needed for this part.
* Avoidance of a sigma-compact obstacle is a `Gδ` condition.
* For any countable family of compact obstacles, density of the individual
  avoidance sets implies density of simultaneous avoidance. The Baire-space
  instance comes from the proved complete inverse-pair model.
* Arbitrarily small supported postcomposition suffices for individual density.
  The supplied geometric move need only control forward displacement; inverse
  displacement follows from bijectivity, and uniform continuity of the initial
  inverse proves closeness in the two-coordinate metric.
* Compactness and nowhere density are preserved under the initial
  homeomorphism, allowing an input stated uniformly over compact nowhere-dense
  sets. The interface `dense_avoidanceSet_of_local_homeomorphs` accepts actual
  homeomorphisms and an outside-`U` fixing condition.
* Dense avoidance yields actual homeomorphisms uniformly close in both
  directions to any initial supported homeomorphism, including the identity.

## Remaining geometric input

`dense_avoidanceSet_iUnion_of_compact_nowhereDense_moves` requires, for each
individual compact obstacle `A i`, every compact nowhere-dense set `B`, and
every positive `δ`, a homeomorphism supported in `U` with forward displacement
less than `δ` whose image of `B` avoids `A i`.

`dense_avoidanceSet_of_isSigmaCompact` and
`exists_small_avoidance_homeomorph` express the same requirement for each
compact subset `C ⊆ A` of a sigma-compact obstacle. None of these interfaces
assumes simultaneous avoidance of the whole sigma-compact set.

The module does not prove that an arbitrary zero-dimensional compact obstacle
admits these geometric moves. Tameness and the finite local chart construction
are separate inputs still to be connected by the parent task.

## Verification

* Lean 4.35.0-rc3, official local toolchain.
* `lake build Poincare4D.AvoidanceBaire`: exit 0, 1963 jobs, no warnings.
* All 22 declarations checked with `#print axioms`: only `propext`,
  `Classical.choice`, `Quot.sound`; no errors or warnings.
* No `sorry`, `admit`, new `axiom`, `opaque`, or `unsafe` declaration in the
  module.

Exact command, source hash, version, and compiler output are retained in
`build.json`, `build.log`, `axioms.json`, `axioms.log`, and `AxiomAudit.lean`.
The main aggregate import was not modified by this worker.
