# Original native endpoint horizontal seeds for arbitrary joint H

Owner: Codex proof-engineering subagent (not external Claude), `agent/codex`.
Exclusive scope: `research/git_codex/native_end_horizontal_seed/`.
Consumer: the actual original-W moving-level spatial-field partition.

Proof and actual verification commit: `0c97199f4d46fa3425a627d3062e8e1c1f3b43ec`.

## Actual endpoint producer statements

`Poincare4D.NativeEndHorizontalSeed.exists_bottom_joint_horizontal_seed`
and `exists_top_joint_horizontal_seed` take:

- the original P with its actual Euclidean4 smooth atlas and IsManifold ∞;
- original U and literal `W := CappedCylinder U` with its ORIGINAL native-Icc model;
- ANY joint native-C∞ `H : W × ℝ → ℝ`, a time s₀ and original endpoint p;
- noncriticality of the original E4 bottom/top RESTRICTION at that point/time.

They produce a full ambient-product OPEN `O ⊆ W × ℝ` containing the original
`(bottom p,s₀)` / `(top p,s₀)`, together with an ACTUAL spatial field
`V : ∀ z : W×ℝ, TangentSpace nativeModel z.1` satisfying:

1. Its spatial section `z ↦ ⟨z.1,V z⟩` is jointly smooth on O.
2. The original H slice derivative applied to V at the original endpoint/time
   is exactly -1, hence nonzero.
3. The ORIGINAL height derivative applied to V is zero at EVERY z in O,
   not only along the boundary.

There is NO desired-field premise, NO collar/baseline/constant-shift formula
for H, and NO assumption that the whole W or its native model is boundaryless.
No T2 assumption is needed by this seed producer. The top base is the original
open U, with the actual inherited IsManifold structure explicitly supplied.
The rate is asserted only at the base point: later generic normalization
shrinks the neighborhood and normalizes the actual joint rate.

## Genuine construction and chain rule

For a genuine partial product diffeomorphism e and fixed endpoint t₀, set
`f(x) := H(e(x,t₀),s₀)`. The actual face belongs to e.source for EVERY base x,
so this restriction is globally smooth on that original base. Canonical
`exists_open_unitSpeedVectorField_at_noncritical` constructs Vp with df(Vp)=-1.
Use the literal horizontal lift `(Vp,0)` and pull it through `e.symm` to W.

The public canonical `inverse_mfderiv_partialDiffeomorph` identifies the inverse
in mpullback with de. Mathlib `mfderiv_prod_left` identifies the face derivative
with `v ↦ (v,0)`. Two actual chain rules then give dg(V)=df(Vp)=-1 at the original
point. This works for arbitrary H: it does not infer a product formula in a
collar from a boundary restriction. The actual original height equals the
product's interval coordinate, whose horizontal derivative is zero throughout
the product chart. The spatial field is smooth on the actual open preimage of
the base neighborhood. Extend it constantly in the external time parameter;
the actual joint open set is that neighborhood times ALL of ℝ.

## Existing proof reuse and exact provenance

- Public `RegularSlabFields.horizontalLift` is reused directly.
- The short private lift-smoothness and pullback-rate proofs from
  `RegularSlabFields.lean` are reproduced locally with attribution; the original
  source is not edited. No 70-line collar-dependent horizontalLift_value proof
  is duplicated.
- Public canonical inverse_mfderiv and Mathlib fixed-face derivative supply
  the new arbitrary-H point calculation.
- Actual bottom/top product-chart setup follows the existing native
  `CappedNativeEndDependence.lean`, preserving the same chart and original W.
- Exact read-source paths and hashes appear in `provenance.json`.

The only external mathematical hypotheses in the endpoint terminals are those
listed above. All local fields and their open neighborhoods are produced by
actual Lean proofs, not named certificates. This source does not require a
smooth structure on W that has not already been assumed on the original P.

## Verification and scope

Official Lean4.35 receipts `ProductEndHorizontalSeed-004`,
`NativeEndHorizontalSeed-003` and `Audit-001` all returned exit0. The audit
checks all SEVEN owned declarations across both mathematical modules. Each final
successful source has zero warnings and the endpoint terminals depend only on
propext/Classical.choice/Quot.sound. The owned audit covers both modules,
including generated/private constants, rejects unsafe/partial/implementedBy
and owned axioms, and prints the full actual types. Exact successful receipts,
source hashes and audited count are recorded in VERIFICATION.json and build/.
Failed author attempts remain separate from final successful verification.

This is the original native endpoint seed needed by the ongoing generic local
normalizer and actual global spatial-field partition. It does not itself
normalize on the neighborhood, build the global field, solve an ODE, construct
a flow or product, cancel handles, or complete DET/smoothing/Poincare. No
existing author source, architecture or module completion estimate was changed.
