# Actual raw and corrected longitude character checkpoint

AUTHOR_COMPILED_NEW60_STD3. Human expert: NOT_REVIEWED. Independent semantic review: PENDING. The original Freedman theorem remains NOT_COMPLETE.

For each Boolean plumbing sign `s`, put `σ = if s then -1 else 1`. The SAME previously constructed `meridianCharacter s`, on the SAME actual group `FundamentalGroup (Exterior (oneSign s)) (peripheralBase (oneSign s))`, now satisfies:

- `meridianCharacter_longitude`: its value on the original actual `longitudeLoop (oneSign s)` is `Multiplicative.ofAdd (2*σ)`. Thus `s=false` gives +2 and `s=true` gives -2.
- `meridianCharacter_twistedLongitude`: on the actual outer longitude with integer normal rotation `k`, its value is `Multiplicative.ofAdd (k+2*σ)`.
- `meridianCharacter_correctedLongitude`: its value on the genuine canonical corrected longitude is `1`, i.e. integer winding zero.

`correctedLongitudeMap` takes values in the actual core-deleted boundary `Exterior (oneSign s)`. `correctedLongitudeMap_original` identifies its quotient value pointwise with `FiniteCorrectedOuterMark.correctedMark` evaluated on `((circleCoordinate 1).symm θ, positiveNormal.val)`. The normal radius is the positive original radius `normalRadius = 1/8`. `correctedLongitudeMap_base` and the typed `correctedLongitudeLoop` use the same `peripheralBase` as the original longitude and meridian. No degree, character value, detector, or compatibility hypothesis is an input.

The actual `wholeDetector_outside` formula gives the normal phase times the product of the two actual port phases, raised to `σ`. The new phase homotopy replaces each center ±1 by `(1-t)` times that center; the outer base point has norm 8, so the complex difference remains nonzero. The homotopy fixes phase 1 at the common basepoint, and ends at the unshifted outer phase. Its target is the circle image of the actual detector, not a claimed homotopy of longitudes in the actual exterior. It yields a based homotopy from the actual detected `k`-twisted longitude to the native `AddCircle.zsmulLoop 1 0 (k+2*σ)`. The existing native `windingNumber_zsmulLoop` then computes the SAME global character. The canonical correction is proved to be `-2*σ`, giving zero.

New mathematical sources:

- `source/ActualLongitudePhaseHomotopy.lean` (actual outside formula and fixed-basepoint phase homotopy).
- `source/ActualLongitudeCharacter.lean` (actual loops, image homotopy, raw and corrected character evaluations).

Official Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` compilation: `ActualLongitudePhaseHomotopy-005` and `ActualLongitudeCharacter-002`, both exit 0 with empty logs. The one new owned gate `AuditLongitude-001` exits 0 and covers all 60 private/generated declarations (25+35), with only `propext`, `Classical.choice`, `Quot.sound`; no axiom, unsafe, partial, or implementedBy declaration. All earlier attempts, sources, receipts, and gates remain present. The frozen old eight mathematical sources and their successful receipts are hash-checked unchanged, and were neither rebuilt nor owned-reaudited here.

Primary provenance: original actual boundary, outer coordinate and corrected marking definitions; previously compiled actual whole detector and meridian character; Mathlib's native fundamental group of `AddCircle`. The framing motivation remains Freedman 1982 printed p.377 (local source lines858–869): raw product linking `2Σsign` versus preferred framing zero. These character calculations do not identify the preferred Kirby framing.

Precisely NOT proved: `λ = μ^(2σ)` in the exterior fundamental group or its abelianization, triviality of the corrected longitude class, injectivity of this character, the preferred parent Kirby framing, any no-go/refutation of `RawCorrectedFullTraceQuestion`, Theorem 5.1, or the original Freedman theorem. The next faithful consumer can use the actual corrected longitude's zero value under this concrete global character; a peripheral group relation or framing-transport theorem still requires a separate actual geometric proof.

Machine-readable evidence and source/receipt hashes: `build/READY_LONGITUDE.json`.
