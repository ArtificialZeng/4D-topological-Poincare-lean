# CX-CODEX1-ACTUAL-RELATIVE-NORMAL-MATCHING

Root dispatch from exact spec dcb459c6b0d37c1b8ea78ff45ddaac3e607231ce. C1 preceding actual_relative_normal_coordinates is host committed 2e7f67c0694567cc901a3816fcd0710c312975e6; that primary target is still OPEN. Existing C1 session 01a15ff2-bd22-7bc2-94f8-0486edd06cf7, new exclusive actual_relative_normal_matching. No ordinary review wait, no new models/Git/foreign writes.

# C1 continuation: actual relative normal-coordinate matching

Status: precise continuation contract; not started by this spec author. Owner: existing Codex CLI #1. Exclusive NEW author scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_relative_normal_matching/`. Preserve all sealed supplier bytes and all other authors. No integration/state/STATUS changes or model dispatch from this document.

## Original target — unchanged

Freeze a new Target module importing the pinned original `PrescribedRelativeEulerTarget` and aliasing **exactly** `Poincare4D.ActualPrescribedFramingConsumerSpec.relativeCoordinateMatchingTarget` under the original telescope. Compile that freeze before Core. Do not introduce comparison, free frame, successful extension, smaller relative subset, orientation or integer-value premises. The original target's existing `G : RelativeTwistGeometry ...` remains explicitly conditional geometry.

The following is copied verbatim from the current frozen original source; its ambient telescope is the original source's telescope, not new implicit variables:

```lean
def relativeCoordinateMatchingTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta),
    ∃ D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he),
      RelativeCoordinateAgreement G e he D D'

```

Final producer must have this exact proposition as its type, plus a literal expanded raw consumer. Its real downstream consumer is `prescribedRelativeEulerTarget`: root owns Euler excision separately. This task must not prove or rename the Euler target, change the prescribed boundary section, or infer framing-zero/DET/cancellation.

## Already proved — consume, do not redo

1. C1 `actual_relative_normal_coordinates`, author **2e7f67c0694567cc901a3816fcd0710c312975e6**: actual smooth relative approximation on a closed compact source, invertibility-preserving matrix approximation, native smooth reframe with all data fields, integer-data constructor, and `smooth_relative_inserted_integer_correction_on_disk`. ALL37/13 PASS; primary target OPEN. Import `RelativeDiskCorrection`.
2. CD actual lens complement retraction, author **7cad73ad832abd1acaf80e9cf376c6348bb14ff1**: `ActualLensSourceComplementRetraction.actual_fitting_lens_retraction`, import `LensRetractionConsumer`. It retracts the SAME original complexLens onto the ENTIRE original unchanged complement, fixing every point. It is continuous only; its smoothness is not required below. Do not redo it or the earlier three-side retraction.
3. C3 `ActualSmoothNormalTrivialization.actualSmoothNormalCoordinatesTarget_holds`: obtain free NEW genuine smooth coordinate data for B'.beta using original rank/interior facts. `ActualIntegerFramingData.coordinate_restrict` connects arbitrary supplied old D.integer.diskCoordinates to its own genuine smooth `coordinates`; the old coordinates must not be replaced by a freshly chosen frame.

## Executable proof DAG

### RM1: actual entire-complement closedness and coherent open equality region

Let `A0 : Set ℂ := {z | z ∈ complexLens ∧ z ∉ relativePatchInterior τ ε}`. Prove `IsClosed A0` and A0⊆complexLens. Do not assert the relative strip is open in the whole complex plane: it includes the bottom physical boundary. Instead consume `lens_inverse_nonneg` and `inverse_outside_iff` from the retraction packet. On complexLens the complement is exactly the inverseSource preimage of the closed union `{u≤0} ∪ {1≤u} ∪ {2≤v}`. The source homeomorphism and sourceMap/sourcePoint agree literally; use G.fitting for ε>0 and source containment. Compactness/closedness of complexLens closes ambient A0.

Choose free new `C0 : SmoothNormalCoordinateData B'.beta B'.smooth complexLens` from the existing genuine producer. Obtain source contractibility from `sameSourceDiskHomeo e` using the same pattern as the already compiled integer producer. Write `Cold := D.integer.coordinates`.

Use ONE coherent open set

`U0 := Cold.room.omega ∩ C0.room.omega ∩ interior {z | B'.beta z = B.beta z}`.

Prove `IsOpen U0` and `A0 ⊆ U0` from both room.contains fields and G.outside_germ. Every z∈U0 has equality of the two original maps on a neighborhood. This gives both equality of base points and equality of the actual native derivatives, via `Filter.EventuallyEq.mfderiv_eq`. Do not use tangentSpaceCast across unequal base points; Mathlib explicitly says that cast is only mathematically meaningful when the points are equal.

### RM2: genuine old/free-new quotient comparison on U0

Construct a single total function `g : ℂ → NormalMatrix` whose restriction to U0 is the REAL-linear coordinate comparison **old ∘ new⁻¹**. A coherent explicit construction uses its two columns: take each actual NEW C0.frame vector, transport it to the OLD base using the proved equality of bases, take its OLD normal quotient class, and read it through Cold's smooth global trivialization. Extend the formula arbitrarily outside U0 only to give a total function; no smoothness there is required.

Prove, rather than assume:

- `ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞ g U0`;
- `∀ z∈U0, Function.Bijective (g z)`;
- for every z∈A0 and EVERY old ambient tangent vector v,
  `D.integer.diskCoordinates(mk v).2 = g z ((diskTrivialization C0)(mk (tangentSpaceCast oldBeta newBeta v))).2`.

Required justification: local equality of derivatives identifies their actual derivative-range quotients; the transported C0 basis is a basis in the OLD quotient. Do not identify the quotients merely from equal map values. For smoothness use C0.frame_smooth, local base-map equality, `quotientSection_contMDiffAt` for the OLD quotient, and `globalTrivialization_smooth Cold`; convert two smooth columns to a smooth real matrix. A globally defined cast field is acceptable only after its native tangent-bundle smoothness is proved locally on U0 by genuine equality. Coordinatewise E4 smoothness is insufficient. Finally use D.integer.coordinate_restrict and diskTrivialization_restrict C0; do not assume the two disk trivializations are definitionally the same.

Proof-friendly sublemma: over any common open room on which two smooth immersions are equal, their two given genuine smooth normal coordinate systems have the actual smooth invertible comparison with the all-vector identity. That sublemma is to be PROVED here, not added to the primary target.

### RM3: continuous extension over the SAME whole source

Obtain `R : complexLens → OriginalComplement τ ε` with continuous R and R fixing the entire complement by `actual_fitting_lens_retraction room τ ε U V G.fitting`. Let `f` on complexLens be `g ∘ (Subtype.val ∘ Subtype.val ∘ R)`; outside complexLens choose an arbitrary value. Prove `ContinuousOn f complexLens`, `∀z∈complexLens, Bijective(f z)`, and `EqOn f g A0` by the exact fixed-point equation. No global continuous extension to ℂ, no derivative of R, and no repeat three-side construction is needed.

### RM4: consume the already proved smooth upgrade and close the exact primary

Apply `smooth_relative_inserted_integer_correction_on_disk` to original B/B'/theta/room/G/e/he, C0, A0,U0,f,g and the facts just produced. It constructs genuine new `ActualIntegerFramingData` with smooth coordinates; use its all-quotient-vector equation and RM2 to derive the original `RelativeCoordinateAgreement` on the ENTIRE unchanged complement.

Do not stop at another conditional smooth-upgrade wrapper. If a Lean API subleaf still fails, preserve exact raw primary OPEN and checkpoint the precise failure; never replace the main producer with an rfl alias, a desired comparison hypothesis, or a smaller relative set.

## Validation and handoff

Use the preceding C1 official-4.35 build.py/verify_packet.py/seal_packet.py workflow in the NEW scope, adding only these exact direct suppliers to the local import environment. Preserve old scope and all failed receipts. Freeze exact Target first; compile each new owned module and the literal expanded original consumer; run ALL-owned (including private/generated) std3 plus axiom/unsafe/partial/implementedBy/sorry guards. No whole-bank rebuild or unrelated source hash census. Export the final primary proof only when actual Kernel checking succeeds. Provide REPORT, TARGET_FREEZE, FINAL_VERIFICATION, selected source/object/receipt bindings and an exact HOST_COMMIT_FILES manifest without objects. Record original primary status and all still-conditional G geometry explicitly.

Mathematical correspondence: equality of germs gives naturality of the normal quotient; the retract supplies continuous relative GL(2,R) extension; the already proved relative approximation gives smooth coordinates. This is a source-faithful application of the sealed constructions, not a claimed new published theorem and not the subsequent relative Euler identity.
