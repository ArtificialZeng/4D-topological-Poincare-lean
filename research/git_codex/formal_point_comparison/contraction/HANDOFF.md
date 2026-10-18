# Actual ambient formal contraction

Author source compiled; no Git action or integration claim.

Source: `AmbientFormalContraction.lean`, SHA-256 `8b957a741f42b07e44514f79465580711caba86decfdbc3566940b3bef5d4aad`.
Official Lean 4.35 complete-source build: `build/run-04.json` / `.log`, exit 0,
zero warnings/errors. Seven actual terminal axiom queries returned only
`propext`, `Classical.choice`, `Quot.sound`. Earlier failed elaboration logs
remain preserved; they are not accepted build evidence.

Namespace: `LashofAmbientFormalContraction`. Primary original-input API:

```lean
contract (R : FormalRepresentative (E := E) A E Q ({0} : Set E))
  (hR : Convex ℝ (R.domain : Set E)) :
  FormalRepresentative (E := E) (A × unitInterval) E Q ({0} : Set E)
```

`contract_domain` retains R.domain. `contract_zero_agrees_original` proves
actual `UniformlyAgree ((contract R hR).reparam (atTime 0)) R`.
No compactness, Hausdorffness, or injectivity assumption on A is introduced.
E is a real normed space and Q has the original `ChartedSpace E Q`.

For direct source calculations use
`contractRepresentative U hU h0 f F`, where F is the original ambient BMR
on `LashofFormalSpatialGerms.FamilyBundle A E U`, and
`point U a x y`, where x:U but y:E is completely arbitrary.

- `contract_source_iff`: actual source is the inverse image of F.source under
  the continuous ambient map L.
- `contract_source_zero_iff` / `contract_apply_zero`: zero-time restriction
  has the exact original source and values, throughout the ambient total space.
- `contract_source_one_iff` / `contract_apply_one`: at time 1 the original
  point is `point U a ⟨0,h0⟩ (y-x.val)`. There is no hidden y∈U or y−x∈U
  requirement; source membership is exactly membership of that point in F.source.
- `contract_source_origin_iff` / `contract_apply_origin`: every time fixes
  the same entire ambient zero fibre, with exact source membership and values.
- `contract_base_zero`, `contract_base_one`, `contract_base_origin` retain the
  corresponding original base formulas. `contract_zero_germ` gives the quotient
  zero endpoint for the explicit U/f/F form.

The continuous point map is
`((a,t),x;(x,y)) ↦ ((a,(1−t)x);((1−t)x,(1−t)x+y−x))`.
It is built on ambient τE throughout. The base contraction need not be
injective; the physical fibre translation is injective on each fixed base.
The proof reuses the old FormalDiskContraction base contraction and convexity
lemmas, then uses existing `BundleMapRepresentative.comp` with a genuine
translation BMR. No τU adapter, replacement tangent bundle, new topology,
or assumed formal deformation is used.

For immediate reuse prepend this directory's `build/objects` and copy the
exact inherited `LEAN_PATH` from `build/run-04.json`. The only added read-only
reference prefix is `formal_disk_comparison/evidence/objects`, containing the
existing FormalDiskContraction object. No reference source was rebuilt.

This supplies the ambient contraction for the upcoming two-contraction point
comparison. It does not prove the two normalized endpoints equal, concatenate
the two homotopies, construct a simplicial inverse, or claim differential
homotopy equivalence. Root owns the common-domain shrinking work; DS027 remains
a separate ambient-isotopy consumer and was not touched.
