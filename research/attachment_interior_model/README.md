# Actual boundary-attachment interior model

`InteriorHalfLineGluing.lean` is frozen at SHA256
`7d627dc58d5c9acf13229da51a83e2c41263b49420e557e59b969c3ce0ee3f7f`.
Official Lean 4.35.0 compiled the complete source and produced its `.olean`
with no diagnostics. All **48 explicit public declarations** were queried;
the only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`.
The six source/dependency hashes were unchanged before and after verification.
See `verification.json`, `source.log`, `axioms.log`, `AxiomAudit.lean`, the hash
manifests, and reproducible `run_verification.py`.

The namespace is `Poincare4D.AttachmentInteriorModel`.

## Actual quotient and its two continuous inverses

`HalfLine` is the actual closed subtype `Set.Ici (0 : ℝ)`.
`zeroPoint : Unit → HalfLine` is the constant endpoint map, and

```lean
InteriorSlice := AdjunctionSpace zeroPoint zeroPoint
sliceHomeomorph : InteriorSlice ≃ₜ ℝ
```

The actual child inclusion maps to the nonnegative real coordinate `s`;
the actual parent inclusion maps to `-s`. Their quotient descent is proved
from the reference library's actual adjunction relation. The inverse is
pasted on the two closed real half-lines using the existing
`ContinuousMap.liftClosedCover`. Its overlap is handled by the actual
zero-point adjunction coherence. Quotient induction proves the other
inverse. Both copies of the endpoint and all values through zero are
included; no local-injectivity or manifold hypothesis is supplied.

## Genuine four-dimensional piece adjunction

For `E3 := EuclideanSpace ℝ (Fin 3)` and `E4 := EuclideanSpace ℝ (Fin 4)`,

```lean
InteriorFour :=
  AttachmentManifoldRoute.AdjunctionProduct.ProductSpace zeroPoint zeroPoint E3
interiorModel : InteriorFour ≃ₜ E4
```

This is the actual adjunction of the two products `HalfLine × E3` along
`Unit × E3`. It is not just a product renamed as an adjunction.
`interiorModel` uses the already proved `AdjunctionProduct.productHomeomorph`,
whose unchanged factor is genuinely locally compact `E3`; then it uses
`sliceHomeomorph` and the explicit `Fin.cons` / `Fin.tail` coordinate
homeomorphism. There is no assumed interchange of quotient and product.

Public exact formulas:

- `interiorModel_child`, `interiorModel_parent` give the entire output vector.
- `interiorModel_child_zero`, `interiorModel_parent_zero` give normal
  coordinates `s` and `-s`.
- `interiorModel_child_succ`, `interiorModel_parent_succ` preserve each of
  the three Cartesian tangential coordinates.
- `normal_zero_iff_gluedTrace` holds on the entire actual quotient: coordinate
  zero vanishes exactly on the actual image of the glued trace
  `z ↦ childInclusionFour (zeroPoint (), z)`.
- `chartedSpace` and `isManifold_zero` derive a full Euclidean C⁰ chart
  for this concrete model from the proved homeomorphism.

The glued trace is interior in this full Euclidean model, including when all
three tangential coordinates vanish. There is no polar-phase exclusion of
a normal-disk center.

## Reference reuse and scope

A read-only search through the reference topology/attachment/collar modules
and Mathlib did not locate a specialized two-half-line adjunction theorem.
The reference `Attachment.Union.adjunctionHomeomorphUnionImage` requires a
compact child, which cannot be applied to the whole unbounded half-line.
This source instead reuses the genuine reference quotient/descent/coherence
API, the existing finite closed-cover pasting theorem, and the previously
proved actual quotient/product homeomorphism. It adds only the small
explicit signed-coordinate model and its finite-coordinate conversion.

This is the **boundary-attachment interior model**. An actual neighborhood
of `ActualPlumbingAttachment.Next` still needs to be compared with the model:
matching collar/attaching coordinates, saturation and openness of both full
quotient preimages, and both comparison inverses. This source does not claim
those missing comparisons, a manifold atlas on an entire attached stage,
framing, an infinite Casson handle, or the final Poincaré theorem. Its
unchanged Cartesian tangential factor is designed to cover attaching-disk
centers, complementing the separate partial-boundary edge model.

No main147 source, original reference source, or historical RC3 source was
changed.
