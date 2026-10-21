# Actual meridian evaluation and infinite order

Status: AUTHOR_COMPILED_NEW31_STD3. Independent semantic acceptance PENDING;
human expert NOT_REVIEWED. Only new source files were written. The six existing
mathematical modules and their prior gates remain unchanged and were neither
rebuilt nor re-audited.

For BOTH plumbing signs, on the SAME actual
`Exterior (oneSign s)` with common basepoint `peripheralBase (oneSign s)`, the
existing global `wholeDetector` now has a proved actual meridian evaluation:

```
wholeDetector_meridianLoop s t :
  wholeDetector s (meridianLoop (oneSign s) t) =
    phaseCoordinate (baseCircleLoop t) *
      wholeDetector s (peripheralBase (oneSign s)).
```

`ActualMeridianDetector.lean` derives this from the literal whole-detector
outside restriction, with the actual meridian's fixed outer base coordinate
and rotating positive normal parameter. The two actual outside base factors
are constant along this meridian; its normal phase is computed from the
existing exact phase rotation formula. No degree, detector, meridian-detection,
framing, or manifold certificate is an input.

It then constructs the actual based maps

```
basedDetectorCircle s x = wholeDetector s x / wholeDetector s basepoint
basedDetectorAngle s = phaseCoordinate.symm ∘ basedDetectorCircle s.
```

Their base values are exactly 1 and 0 respectively. Mapping the ORIGINAL
`meridianLoop`, with its original endpoint casts, and casting only by the proved
basepoint equality gives `meridianDetectedLoop s : Path (0 : loopCircle) 0`.
The terminal

```
meridianDetectedLoop_eq_standard s : meridianDetectedLoop s = baseCircleLoop
```

is equality of actual paths, not only equal coordinate winding.

`ActualMeridianCharacter.lean` constructs

```
MeridianGroup s =
  FundamentalGroup (Exterior (oneSign s)) (peripheralBase (oneSign s))

meridianCharacter s : MeridianGroup s →* Multiplicative Z.
```

It uses the actual based `FundamentalGroup.mapOfEq` of `basedDetectorAngle s`,
followed by Mathlib's native `AddCircle.windingNumberIso` at p=1 and basepoint
zero. It reuses Mathlib's evaluation of `zsmulLoop 1 0 1`; it does not reprove
the fundamental group of a circle or introduce a new winding convention.
The actual Circle/AddCircle bridge is the existing `phaseCoordinate`.

The genuine original meridian element is

```
meridianElement s = FundamentalGroup.fromPath <meridianLoop (oneSign s)>.
```

Its new compiled consumers are

```
meridianCharacter_meridian s :
  meridianCharacter s (meridianElement s) = Multiplicative.ofAdd (1 : Z)

meridianCharacter_zpow s j :
  meridianCharacter s ((meridianElement s)^j) = Multiplicative.ofAdd j

meridian_zpow_injective s :
  Function.Injective (fun j : Z => (meridianElement s)^j)

meridian_zpow_eq_one_iff s j :
  (meridianElement s)^j = 1 <-> j = 0.
```

Thus the actual meridian has infinite order in the actual punctured-boundary
pi1 for each original sign. There is no free character or assumed positive
degree hidden in these statements.

Official Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiles the exact current new
sources in `ActualMeridianDetector-003` and `ActualMeridianCharacter-005`, both
exit 0 with empty logs. `AuditMeridian-001` checks ONLY these two newly owned
mathematical modules: 22 + 9 = 31 constants, including private/generated names
and generated facts in imported namespaces. Every transitive axiom lies in
`propext`, `Classical.choice`, `Quot.sound`; owned axiom/unsafe/partial/
implementedBy are rejected. Explicit terminal axiom printouts pass as well.
Source, receipt, log, driver and environment hashes are in `READY_MERIDIAN.json`.

Still not proved in this checkpoint: an exported abelianization/peripheral
longitude relation, invariance of the actual boundary under arbitrary parent
homeomorphisms, a raw/corrected full-trace no-go theorem, paper tower recognition,
geometric control, or the original Freedman/Poincare theorem. No original
definition or global target was changed. No Git, global state, UI/model,
imported source, old source, or old receipt operation was performed.
