# Full original finite marking is now available

Four mathematical sources frozen in `source-freeze.json`; author fresh4/all19
PASS is `evidence/verification.json`. Official Lean 4.35.0, empty complete-source
diagnostics, only standard axioms. Author object overlay: `evidence/objects`.
Independent acceptance remains pending; the full torus independent review
is running separately. All source and object inputs are recorded by the gate.

Import `ActualFiniteMarkedPair` and use:

```
Poincare4D.CassonFiniteStandardPair.exists_actual_finite_marked_pair
  (sign : Fin 1 → Bool) :
  ∃ H : FiniteSingleCancellation.Filled sign ≃ₜ OriginalCompactHandle,
    ∀ p : FiniteKinkPorts.OuterTorus 1,
      H (correctedInclusion sign p) =
        (⟨p.1, sphere_subset_closedBall p.1.property⟩, p.2)
```

`OriginalCompactHandle` is the closed complex bidisk with radii
`FiniteKinkPorts.outerRadius 1` and `GlobalSelfPlumbing.normalRadius`.
`correctedInclusion` is literally the parent inclusion into
`CoreFramedTubeBridge.CorrectedNext sign zeroCount childSigns` after
`FiniteCorrectedOuterMark.correctedMark sign`.

This supplies pointwise data for preserving the actual same parameterized
attaching maps in a family adjunction. It does not identify the older raw
parent tubes or prove arbitrary finite-parent cancellation. The parallel
`casson_general_consumer` worker owns that next consumer, and must retain
those distinctions.
