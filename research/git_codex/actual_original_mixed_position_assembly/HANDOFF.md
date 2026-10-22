# Exact original mixed-position producer

Entry import: `OriginalMixedPositionMain`.

```lean
Poincare4D.ActualOriginalMixedPositionAssembly.originalRelativeMixedPositionTarget_holds
  : Poincare4D.ActualNativeDualClearingNext.originalRelativeMixedPositionTarget
```

Literal expanded original consumer:
`Poincare4D.ActualOriginalMixedPositionAssembly.actual_original_relative_mixed_position`
in import `OriginalMixedPositionRaw`.

The conclusion is the existing original target at
`actual_native_dual_clearing_next_spec/source/OriginalMixedPositionTarget.lean:69–98`.
No custom replacement original target or extra hypothesis is introduced.
The initial conditional assembly is retained as
`originalRelativeMixedPositionTarget_of_producers`, with exactly the two
existing producer targets as functional premises. Main discharges them with:

- `Poincare4D.ActualFixedSheetProtectedPreparation.fixedSheetProtectedPreparationTarget_holds`
  (`ProtectedPreparationMain`, root commit `b18486ebf665d6ced57ac22383cfcfc5760d887c`).
- `Poincare4D.ActualProtectedMixedTripleExclusion.protectedMixedTripleExclusionTarget_holds`
  (`ProtectedMixedTripleCore`, commit `248274fa66fab6cbc0d98093c76f0c905d6b1df8`,
  successful receipt `ProtectedMixedTripleCore-002`).

Actual main and raw receipts are `OriginalMixedPositionMain-001` and
`OriginalMixedPositionRaw-001`, each exit0/std3/zero warnings. Final all-owned
`AuditOriginalMixedAssembly-002` passed ALL5/std3/safety/zero warnings. All 107
byte/provenance checks are recorded in `VERIFICATION.json`; the two direct
producer commits are bound in `SUPPLIER_PINS.json`. No supplier recompilation
is needed to consume this result.

The same original W.collar, F, N, normal slice and both side parameterizations
appear in the result. The final disk is self-generic, and all its interior
hits on the original first sphere are finite, natively complementary, and
have unique disk preimages on the entire lens. It retains a thinner open germ
of the full original frontier and actual relative replacement/homotopy.

The disk remains allowed to have self double points away from this fixed
sphere. This result does not construct an embedded disk, an embedded sphere,
a geometric dual, a Whitney move, DET, Casson standardness, handle cancellation
or an ambient product. Those require their own subsequent exact producers.

The source assembly supplies original sets and movability itself; callers do
not supply a bump cover, a successful parameter, an arbitrary compact residual,
a final Bnew or a successful FamilyPosition. For exact proof locations, see
REPORT.md and the source-bound successful receipts.
