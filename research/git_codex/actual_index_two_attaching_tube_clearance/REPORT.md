# Actual index-two attaching tube — bounded result

Task `CX-ACTUAL-INDEX-TWO-ATTACHING-TUBE-CLEARANCE` was specified with two
checkpoints. CP1 is proved and compiled. CP2, as written, asks to put the
original attaching circle and its own belt in one literal regular level; the
Morse formulas show that premise is impossible for this chart. The exact
same-level consumer must use the index-three attaching sphere transported by
the actual regular-band family. That correct same-band route is already
provided by `CX-ACTUAL-TUBE-PARALLEL-AMBIENT-ISOTOPY` (proof
`7478865e6aca70062a1ad0fd0305243d04fddae6`), which consumes DeepSeek DS092.

## CP1: proved

`indexTwo_attachingTube_ambient_contMDiff` proves smoothness of the complete
original `B³ × S¹` Morse tube into its target model. The coordinate conversion
theorem gives smoothness in the actual native five-dimensional model.
Under the explicit regularity hypotheses on the interior and both physical
boundary faces of the literal level `c - handleHeight D`,
`actual_indexTwo_attachingTube_smooth` proves the whole tube is smooth into
that actual level. The original zero-section attaching circle is handled by
the corresponding ambient and actual-level theorems.

These are statements about the actual chart and actual regular level; they do
not assume the ambient cobordism is boundaryless.

## CP2: exact specification obstruction

The source proves `indexTwo_attaching_level_below_own_belt_level` from the
positive Morse handle height and positive normal radius:

```text
c - handleHeight D < c + (handleRadius D)^2 / 2.
```

The two actual images are consequently disjoint, as recorded by
`indexTwo_attaching_circle_disjoint_own_belt`. Thus same-level curve-avoiding
transversality cannot be applied to this chart's *original* attaching circle
and *own* belt. This is a mismatch in the requested geometry, not a compiler
failure and not an obstruction to the overall theorem. The correct same-level
pair is supplied after actual band transport, in the referenced ambient
isotopy module.

## Validation

- Lean: pinned official Lean 4.35.0 from `environment.json`.
- `ActualIndexTwoAttachingTube.lean`: final receipt `build/ActualIndexTwoAttachingTube-021.json`, exit 0, source stable; SHA256 `981481f23edd530f3744bb042d8dce5aa15149f8f0c616e970910599dee0d83a`.
- `Audit.lean`: `build/Audit-002.json`, exit 0, source stable; SHA256 `b4c4490bdfb7099ca230e625018f3ddfb0d97a1a7dda8738545c20139679296d`.
- `#print axioms` for all seven audited declarations reports only `propext`, `Classical.choice`, and `Quot.sound`.
- The source has no `sorry`, `admit`, or custom axiom. Lean emitted style/unused-section-variable warnings; the build passed with those warnings.

## Scope

This is a compiled CP1 contribution plus a proof that the original CP2
contract is incompatible with the literal levels. It does not prove a
Whitney disk or move, handle cancellation, DET, a proper product, or the
four-dimensional Poincaré theorem.
