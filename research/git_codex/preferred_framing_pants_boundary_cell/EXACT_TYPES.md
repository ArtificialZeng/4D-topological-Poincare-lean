# Exact compiled terminal types

```lean
theorem Poincare4D.PreferredFramingPantsBoundaryCell.sourceBoundary_abelian_null
    (s : Bool) : Poincare4D.ActualCorrectedLongitudeAbelianNull.SourceBoundaryAbelianNull s

-- Original target, unchanged:
def Poincare4D.ActualCorrectedLongitudeAbelianNull.SourceBoundaryAbelianNull (s : Bool) : Prop :=
  Abelianization.of (Poincare4D.ActualCorrectedLongitudeAbelianNull.sourceBoundaryElement s) = 1

theorem Poincare4D.PreferredFramingPantsBoundaryCell.correctedLongitude_abelian_null
    (s : Bool) :
    Abelianization.of (Poincare4D.PreferredFramingTraceObligation.correctedLongitudeElement s) = 1
```

The final proof has only `s : Bool` as input. The existing source surface, source circle and original source-circle-zero basepoint are retained. The exact full types, definition bodies, transitive axiom sets and the actual marked closed-pants boundary relation are printed in `build/AuditPantsBoundaryCell-001.log`.
