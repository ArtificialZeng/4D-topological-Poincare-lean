# Retraction of the actual original lens onto the unchanged complement

## Exact result

Import `LensRetractionConsumer`; namespace `Poincare4D.ActualLensSourceComplementRetraction`.

`OriginalComplement τ ε` is literally the subtype of the existing `ActualWholeWhitneyBoundarySection.complexLens` whose points are outside the EXISTING `ActualPrescribedFramingConsumerSpec.relativePatchInterior τ ε`. No alternate disk, convenient source homeomorphism, weakened removed set, or chosen frame is substituted.

`lensComplementRetractionTarget_holds` and `lensComplementRetractionTarget_expanded` prove the frozen raw statement:

```
∀ τ ε, 0 < ε →
  (∀ q ∈ ClosedBoundaryTwistPatch.rectangle,
    ActualGlobalBoundaryTwistInsertion.sourceMap τ ε q ∈ complexLens) →
  ∃ R : complexLens → OriginalComplement τ ε,
    Continuous R ∧ ∀ z : OriginalComplement τ ε, R z.val = z
```

The literal original native consumer `actual_fitting_lens_retraction room τ ε U V hf` takes the full original A/E/W/F/N/B telescope and `hf : ActualNativeTwistFitting.fittingData room U τ ε V`. It extracts BOTH ε positivity and whole-rectangle containment from hf, and supplies the retraction. There is no extra successful retraction, frame, extension or complement-contractibility premise.

## Actual construction

1. Reuse the existing C4 `sourceMap`/`inverseSource`, `sourceHomeomorph`, their exact two inverse identities, and `source_lens_side`. In these actual coordinates every lens point has v≥0.
2. On the closed upper half-plane define `halfPoint`: on `[0,1]×[0,2]` use the already-proved three-side retraction point; outside the rectangle use the original point itself.
3. The two closed pieces are the rectangle and `outside = {u≤0 ∨ 1≤u ∨ 2≤v}`. They cover the half-plane. Their intersection is exactly contained in the three original sides; the existing full pointwise retraction identity proves equality of both formulas there. `ContinuousOn.union_of_isClosed` proves continuity, including the bottom-edge endpoints. A gluing theorem on the full plane would incorrectly force bottom-edge fixation; this proof deliberately uses the genuine upper half-plane.
4. `inverse_outside_iff` proves outside is EXACTLY the complement of the original relative strip `sourcePoint '' {0<u ∧ u<1 ∧ 0≤v ∧ v<2}` at lens points. The original `sourcePoint` is definitionally the C4 `sourceMap`, and their genuine inverse identities eliminate all image ambiguities.
5. Push `halfPoint` forward by the SAME C4 `sourceMap`. When the inside branch is used, actual native fitting containment puts the resulting three-side point in the original complexLens; on the outside branch it is the original point. This yields `lensRetract`, `continuous_lensRetract`, and `lensRetract_fixed`.

The bottom edge interior is part of the removed relative strip and may move. The left/top/right sides and EVERY other point of the unchanged complement are fixed. The result is continuous only; no smoothness of the piecewise retraction is asserted.

## Real consumer and remaining gap

The old/new actual normal-coordinate comparison on the untouched original disk can now be extended continuously by composition with this retraction. The packet does not construct the comparison from quotient frames, prove smooth relative approximation, alter `SmoothNormalCoordinateData`, prove the canonical relative Euler difference, or prove framing correction/DET/the full Freedman theorem. Those remain downstream obligations.

## Verification and preservation

`LensRetractionTarget` was successfully compiled and hash-frozen before the first Core attempt. The five modules (Target, HalfPlaneRetraction, Core, literal native Consumer, Audit) have official Lean 4.35 source/object/build bindings. The audit checks every owned public/private/generated declaration, transitive std3, forbidden axiom/unsafe/partial/implementedBy declarations, and exact raw versus expanded target types. Selected successes have zero warnings. All failed snapshots/logs/receipts remain retained. No upstream source or prior sealed three-side packet was edited, and no dependency bank was rebuilt.

`FINAL_VERIFICATION.json`, `TARGET_FREEZE.json`, `SUPPLIER_PINS.json` and `HOST_COMMIT_FILES.txt` are the review/host evidence. This packet changes no completion percentage.
