# Preserving compact image containment during separation

Source: `formal435/Poincare4D/PerturbationMargins.lean`.

`exists_inverse_margin` proves the generic metric-space statement: if `K` is
compact and `K ⊆ interior (p '' B)`, there is a positive `δ` such that every
actual homeomorphism `H` whose inverse is `δ`-close to `p.symm` on `K` still
satisfies `K ⊆ interior (H '' B)`. The set `B` is arbitrary, and compactness
of the ambient space is not required. `exists_uniform_inverse_margin` gives
the convenient formulation with uniform control on the whole space.

The proof transports `K` by `p.symm` to a compact subset of `interior B`,
constructs a positive thickening contained in that open set, and uses inverse
closeness to keep `H.symm '' K` in the same interior. Homeomorphisms transport
interiors exactly, giving the required image containment.

`exists_close_mutual_separation_preserving_compact` combines that margin
with the verified mutual-separation theorem. Under its existing compact
metric ambient, sigma-compact flat-neighborhood nowhere-dense obstacle, and
open support hypotheses, it constructs an actual `H` satisfying all of:

* `H` fixes the complement of the prescribed support;
* `closure A` is disjoint from `H '' A`;
* `A` is disjoint from `closure (H '' A)`;
* `K ⊆ interior (H '' B)`;
* the forward and inverse maps are uniformly within `ε` of the specified
  initial supported map.

The proof requests the separation perturbation with tolerance `min ε δ`.
The image set in the containment conclusion is the **new** `H '' B`; no
equality with a separately fixed old image set is asserted.

## Verification

`lake build Poincare4D.PerturbationMargins` succeeded with Lean 4.35.0-rc3,
3189 jobs, no warnings or errors. All three declarations were audited with
`#print axioms`; only `propext`, `Classical.choice`, and `Quot.sound` occur.
The source contains no `sorry`, `admit`, new axiom, `opaque`, or `unsafe`
declaration.

The exact command, version, and module/dependency hashes are in `build.json`.
Compiler output and axiom input/output are in `build.log`, `AxiomAudit.lean`,
`axioms.log`, and `axioms.json`. The main aggregate was not changed.
