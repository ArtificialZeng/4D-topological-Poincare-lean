import ActualWholeDetector
import Poincare4D.NativeWindingTransport

/-! The actual global detector evaluated on the actual common-base meridian.
Normalization gives a based circle map and exactly the standard positive loop. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.PreferredFramingTraceObligation
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing FramingInvariant unitInterval

def detectorBaseFactor (s : Bool) : Circle :=
  oneBaseFactor s (FiniteKinkPorts.outerMark
    ((FiniteOuterCoordinates.circleCoordinate 1).symm 0,positiveNormal.val)).1

theorem wholeDetector_outer_fixedBase (s : Bool) (w : PuncturedDisk normalRadius) :
    wholeDetector s (outerPunctured (oneSign s) (0,w)) =
      normalPhase normalRadius w * detectorBaseFactor s :=
  wholeDetector_outside s (outerOutsideLift (oneSign s) (0,w))

theorem wholeDetector_base (s : Bool) :
    wholeDetector s (peripheralBase (oneSign s)) = detectorBaseFactor s := by
  change wholeDetector s (outerPunctured (oneSign s) (0,positiveNormal)) = _
  rw [wholeDetector_outer_fixedBase]
  simp [positiveNormal,normalPhase_positivePoint]

/-- Exact evaluation on every point of the actual meridian circle. -/
theorem wholeDetector_meridianMap (s : Bool) (θ : loopCircle) :
    wholeDetector s (meridianMap (oneSign s) θ) =
      FiniteOuterTorusTwist.phaseCoordinate θ * wholeDetector s (peripheralBase (oneSign s)) := by
  change wholeDetector s (outerPunctured (oneSign s)
    (0,rotatedNormal normalRadius 1 positiveNormal θ)) = _
  rw [wholeDetector_outer_fixedBase,normalPhase_rotatedNormal,wholeDetector_base]
  simp [positiveNormal,normalPhase_positivePoint]

/-- The actual based path, including its original endpoint casts. -/
theorem wholeDetector_meridianLoop (s : Bool) (t : I) :
    wholeDetector s (meridianLoop (oneSign s) t) =
      FiniteOuterTorusTwist.phaseCoordinate (baseCircleLoop t) *
        wholeDetector s (peripheralBase (oneSign s)) :=
  wholeDetector_meridianMap s (baseCircleLoop t)

def basedDetectorCircle (s : Bool) : C(Exterior (oneSign s),Circle) where
  toFun x := wholeDetector s x / wholeDetector s (peripheralBase (oneSign s))
  continuous_toFun := by
    simp only [div_eq_mul_inv]
    exact (wholeDetector s).continuous.mul continuous_const.inv

@[simp] theorem basedDetectorCircle_base (s : Bool) :
    basedDetectorCircle s (peripheralBase (oneSign s)) = 1 := by
  simp [basedDetectorCircle]

theorem basedDetectorCircle_meridianMap (s : Bool) (θ : loopCircle) :
    basedDetectorCircle s (meridianMap (oneSign s) θ) =
      FiniteOuterTorusTwist.phaseCoordinate θ := by
  change wholeDetector s (meridianMap (oneSign s) θ) /
    wholeDetector s (peripheralBase (oneSign s)) = _
  rw [wholeDetector_meridianMap]
  simp

theorem basedDetectorCircle_meridianLoop (s : Bool) (t : I) :
    basedDetectorCircle s (meridianLoop (oneSign s) t) =
      FiniteOuterTorusTwist.phaseCoordinate (baseCircleLoop t) :=
  basedDetectorCircle_meridianMap s (baseCircleLoop t)

def basedDetectorAngle (s : Bool) : C(Exterior (oneSign s),loopCircle) :=
  (FiniteOuterTorusTwist.phaseCoordinate.symm : C(Circle,loopCircle)).comp (basedDetectorCircle s)

@[simp] theorem basedDetectorAngle_base (s : Bool) :
    basedDetectorAngle s (peripheralBase (oneSign s)) = 0 := by
  apply FiniteOuterTorusTwist.phaseCoordinate.injective
  change FiniteOuterTorusTwist.phaseCoordinate
    (FiniteOuterTorusTwist.phaseCoordinate.symm
      (basedDetectorCircle s (peripheralBase (oneSign s)))) = _
  rw [Homeomorph.apply_symm_apply,basedDetectorCircle_base,phaseCoordinate_zero]

theorem basedDetectorAngle_meridianMap (s : Bool) (θ : loopCircle) :
    basedDetectorAngle s (meridianMap (oneSign s) θ) = θ := by
  change FiniteOuterTorusTwist.phaseCoordinate.symm
    (basedDetectorCircle s (meridianMap (oneSign s) θ)) = _
  rw [basedDetectorCircle_meridianMap,Homeomorph.symm_apply_apply]

theorem basedDetectorAngle_meridianLoop (s : Bool) (t : I) :
    basedDetectorAngle s (meridianLoop (oneSign s) t) = baseCircleLoop t :=
  basedDetectorAngle_meridianMap s (baseCircleLoop t)

def meridianDetectedLoop (s : Bool) : Path (0 : loopCircle) 0 :=
  ((meridianLoop (oneSign s)).map (basedDetectorAngle s).continuous).cast
    (basedDetectorAngle_base s).symm (basedDetectorAngle_base s).symm

/-- The actual normalized detector sends the actual meridian to ONE positive
standard generator, by path equality, without any degree/winding input. -/
theorem meridianDetectedLoop_eq_standard (s : Bool) :
    meridianDetectedLoop s = baseCircleLoop := by
  ext t
  exact basedDetectorAngle_meridianLoop s t

end Poincare4D.PreferredFramingTraceObligation
