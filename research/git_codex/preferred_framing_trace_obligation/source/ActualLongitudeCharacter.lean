import ActualLongitudePhaseHomotopy

/-! Actual raw and corrected outer longitudes evaluated by the SAME global
meridian character. No peripheral group relation is asserted. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.PreferredFramingTraceObligation
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing FramingInvariant unitInterval
open FiniteOuterTorusTwist (phaseCoordinate)
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def twistedLongitudeMap (s : Bool) (k : ℤ) : C(loopCircle,Exterior (oneSign s)) :=
  (outerPunctured (oneSign s)).comp
    ⟨fun θ => (θ,rotatedNormal normalRadius k positiveNormal θ),
      continuous_id.prodMk (rotatedNormal normalRadius k positiveNormal).continuous⟩

theorem twistedLongitudeMap_base (s : Bool) (k : ℤ) :
    twistedLongitudeMap s k 0 = peripheralBase (oneSign s) := by
  change outerPunctured (oneSign s) (0,rotatedNormal normalRadius k positiveNormal 0) = _
  rw [rotatedNormal_zero]
  rfl

def twistedLongitudeLoop (s : Bool) (k : ℤ) :
    Path (peripheralBase (oneSign s)) (peripheralBase (oneSign s)) :=
  (baseCircleLoop.map (twistedLongitudeMap s k).continuous).cast
    (twistedLongitudeMap_base s k).symm (twistedLongitudeMap_base s k).symm

theorem wholeDetector_twistedLongitudeMap (s : Bool) (k : ℤ) (θ : loopCircle) :
    wholeDetector s (twistedLongitudeMap s k θ) = longitudePhaseHomotopy s k (0,θ) := by
  change wholeDetector s (outerPunctured (oneSign s)
    (θ,rotatedNormal normalRadius k positiveNormal θ)) = _
  rw [wholeDetector_outer_formula,normalPhase_rotatedNormal]
  simp [positiveNormal,normalPhase_positivePoint,longitudePhaseHomotopy]

theorem basedDetectorAngle_twistedLongitudeMap (s : Bool) (k : ℤ) (θ : loopCircle) :
    basedDetectorAngle s (twistedLongitudeMap s k θ) = longitudeAngleHomotopy s k (0,θ) := by
  change phaseCoordinate.symm (wholeDetector s (twistedLongitudeMap s k θ) /
    wholeDetector s (peripheralBase (oneSign s))) = _
  rw [wholeDetector_twistedLongitudeMap,wholeDetector_base_eq_one]
  simp only [div_one]
  rfl

def detectedTwistedLongitudeLoop (s : Bool) (k : ℤ) : Path (0 : loopCircle) 0 :=
  ((twistedLongitudeLoop s k).map (basedDetectorAngle s).continuous).cast
    (basedDetectorAngle_base s).symm (basedDetectorAngle_base s).symm

def detectedTwistedLongitudeHomotopy (s : Bool) (k : ℤ) :
    (detectedTwistedLongitudeLoop s k).Homotopy
      (AddCircle.zsmulLoop 1 0 (k+2*signExponent s)) where
  toFun p := longitudeAngleHomotopy s k (p.1,baseCircleLoop p.2)
  continuous_toFun := (longitudeAngleHomotopy s k).continuous.comp
    (continuous_fst.prodMk (baseCircleLoop.continuous.comp continuous_snd))
  map_zero_left t := (basedDetectorAngle_twistedLongitudeMap s k (baseCircleLoop t)).symm
  map_one_left t := by
    rw [longitudeAngleHomotopy_end,baseCircleLoop_apply]
    change (k+2*signExponent s) • ((t : ℝ) : loopCircle) =
      (((k+2*signExponent s) • ((t : ℝ)*1)+0 : ℝ) : loopCircle)
    rw [←AddCircle.coe_zsmul]
    simp
  prop' t u hu := by
    rcases hu with rfl | rfl
    · change longitudeAngleHomotopy s k (t,baseCircleLoop 0) = detectedTwistedLongitudeLoop s k 0
      rw [baseCircleLoop.source,(detectedTwistedLongitudeLoop s k).source]
      exact longitudeAngleHomotopy_base s k t
    · change longitudeAngleHomotopy s k (t,baseCircleLoop 1) = detectedTwistedLongitudeLoop s k 1
      rw [baseCircleLoop.target,(detectedTwistedLongitudeLoop s k).target]
      exact longitudeAngleHomotopy_base s k t

def twistedLongitudeElement (s : Bool) (k : ℤ) : MeridianGroup s :=
  FundamentalGroup.fromPath ⟦twistedLongitudeLoop s k⟧

theorem basedDetectorAngle_map_twistedLongitude (s : Bool) (k : ℤ) :
    FundamentalGroup.mapOfEq (basedDetectorAngle s) (basedDetectorAngle_base s)
      (twistedLongitudeElement s k) =
      FundamentalGroup.fromPath ⟦AddCircle.zsmulLoop 1 0 (k+2*signExponent s)⟧ := by
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath ⟦detectedTwistedLongitudeLoop s k⟧ = _
  exact congrArg FundamentalGroup.fromPath
    (Quotient.sound ⟨detectedTwistedLongitudeHomotopy s k⟩)

/-- The SAME actual global character reads both outer base factors and the
actual integer normal rotation. No character degree is an input. -/
theorem meridianCharacter_twistedLongitude (s : Bool) (k : ℤ) :
    meridianCharacter s (twistedLongitudeElement s k) =
      Multiplicative.ofAdd (k+2*signExponent s) := by
  change AddCircle.windingNumberIso (0 : loopCircle)
    (FundamentalGroup.mapOfEq (basedDetectorAngle s) (basedDetectorAngle_base s)
      (twistedLongitudeElement s k)) = _
  rw [basedDetectorAngle_map_twistedLongitude]
  have h : AddCircle.windingNumber
      (FundamentalGroup.fromPath ⟦AddCircle.zsmulLoop 1 0 (k+2*signExponent s)⟧) =
        k+2*signExponent s := AddCircle.windingNumber_zsmulLoop (p:=1) 0 _
  exact congrArg Multiplicative.ofAdd h

theorem twistedLongitudeLoop_zero (s : Bool) :
    twistedLongitudeLoop s 0 = longitudeLoop (oneSign s) := by
  apply Path.ext
  funext t
  change outerPunctured (oneSign s)
      (baseCircleLoop t,rotatedNormal normalRadius 0 positiveNormal (baseCircleLoop t)) =
    outerPunctured (oneSign s) (baseCircleLoop t,positiveNormal)
  have h : rotatedNormal normalRadius 0 positiveNormal (baseCircleLoop t) = positiveNormal := by
    apply Subtype.ext
    apply Subtype.ext
    simp [rotatedNormal_coe]
  rw [h]

def longitudeElement (s : Bool) : MeridianGroup s :=
  FundamentalGroup.fromPath ⟦longitudeLoop (oneSign s)⟧

/-- Positive plumbing s=false gives +2; negative plumbing s=true gives -2. -/
theorem meridianCharacter_longitude (s : Bool) :
    meridianCharacter s (longitudeElement s) =
      Multiplicative.ofAdd (2*(if s then (-1 : ℤ) else 1)) := by
  have h := meridianCharacter_twistedLongitude s 0
  simpa only [twistedLongitudeElement,twistedLongitudeLoop_zero,longitudeElement,
    zero_add,signExponent] using h

theorem correction_oneSign_eq_neg_twice_sign (s : Bool) :
    FiniteCorrectedOuterMark.correction (oneSign s) = -2*signExponent s := by
  cases s <;> norm_num [FiniteCorrectedOuterMark.correction,oneSign,signExponent]

def correctedLongitudeMap (s : Bool) : C(loopCircle,Exterior (oneSign s)) :=
  twistedLongitudeMap s (FiniteCorrectedOuterMark.correction (oneSign s))

/-- Literal canonical correctedMark at the actual fixed positive normal radius,
with the same original quotient value, not merely equal normal winding. -/
theorem correctedLongitudeMap_original (s : Bool) (θ : loopCircle) :
    ((correctedLongitudeMap s θ).val : FiniteKinkPlumbing.Space (oneSign s)) =
      FiniteCorrectedOuterMark.correctedMark (oneSign s)
        ((FiniteOuterCoordinates.circleCoordinate 1).symm θ,positiveNormal.val) :=
  FiniteCorrectedOuterMark.correctedParallel_apply (oneSign s) positiveNormal θ

theorem correctedLongitudeMap_base (s : Bool) :
    correctedLongitudeMap s 0 = peripheralBase (oneSign s) :=
  twistedLongitudeMap_base s _

def correctedLongitudeLoop (s : Bool) :
    Path (peripheralBase (oneSign s)) (peripheralBase (oneSign s)) :=
  twistedLongitudeLoop s (FiniteCorrectedOuterMark.correction (oneSign s))

def correctedLongitudeElement (s : Bool) : MeridianGroup s :=
  FundamentalGroup.fromPath ⟦correctedLongitudeLoop s⟧

/-- The genuine corrected outer longitude has value ZERO under the SAME
actual global character. This is not a claim that its pi1 class is trivial. -/
theorem meridianCharacter_correctedLongitude (s : Bool) :
    meridianCharacter s (correctedLongitudeElement s) = 1 := by
  change meridianCharacter s
    (twistedLongitudeElement s (FiniteCorrectedOuterMark.correction (oneSign s))) = _
  rw [meridianCharacter_twistedLongitude,correction_oneSign_eq_neg_twice_sign]
  have h : -2*signExponent s+2*signExponent s = 0 := by ring
  rw [h]
  rfl

end Poincare4D.PreferredFramingTraceObligation
