# DS180 actual proof handoff

Mathematical author: DeepSeek. Exact module `NativeFullLevelSmoothLifting`,
namespace `Poincare4D.ActualRegularMiddleLevelSmooth`, importing the fixed
`AmbientSmoothLevelAtlas` (`b448b10ef1497a9253edc239ef8af58060f7f501`). No
imported mathematical source was edited.

## Exact result

`ambientSmoothLevel_contMDiff_iff` proves, for the SAME canonical
`ambientSmoothLevelChartedSpace I A Bd D`,

```lean
ContMDiff J (𝓡∂ 4) ∞ f ↔ ContMDiff J I ∞ (fun x => (f x).val)
```

for every subtype-valued `f : X → {x : M // A x}`. The theorem has exactly the
requested typeclasses and parameters; there is no desired smoothness, embedding,
atlas-compatibility, or ambient `IsManifold` premise. The `IsManifold` instance
for the constructed level is proved internally by `ambientSmoothLevel_isManifold`
and is not an assumption of the theorem.

## Proof correspondence

- Forward: compose the native `ambientSmoothLevel_inclusion_smooth` with the
  assumed smooth level map.
- Reverse: ambient smoothness gives continuity of the subtype-valued map. At
  `x`, the chart `C = D (f x)` gives the neighbourhood `f ⁻¹' C.chart.source`.
  On that neighbourhood `C.chart (f y)` equals `C.forward (f y).val`, and
  `source_domain` supplies the forward-domain membership. `ContMDiffOn.comp`
  gives smoothness of the charted composite directly on this source
  neighbourhood; no openness of the forward domain is assumed. The actual
  chart inverse is smooth at `C.chart (f x)` because the constructed atlas is a
  genuine smooth manifold, and local inversion restores `f`.

## Actual verification

- Main: `build/NativeFullLevelSmoothLifting-001` — official Lean 4.35.0, exit 0,
  empty log, zero warnings.
- Audit: `build/Audit-001` — exit 0, all-owned scan `COUNT 1`, only
  `propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe, partial, or
  implementedBy declaration; exact `#check` type and `#print axioms` recorded.
- Every persistent changed Lean source is compiled and listed: the main module
  and `Audit.lean`. No probe source persists.

## Scope

This supplies the initial smoothness criterion for the SAME actual full-level
atlas to the next smooth inverse-face-coordinate consumer. It does not prove the
whole finiteSlab atlas comparison, a full collar diffeomorphism, triad Morse,
cancellation, or the original theorem.
