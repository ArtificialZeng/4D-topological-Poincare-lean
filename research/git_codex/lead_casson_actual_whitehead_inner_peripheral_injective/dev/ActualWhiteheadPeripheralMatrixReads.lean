import ActualWhiteheadPeripheralWindingTools
import ActualWhiteheadPeripheralLoops

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Real Topology
open scoped unitInterval
open BingShrinking.Whitehead (locθ₀)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def oldCorePhaseDetector (b : Bool) : C(Real.Angle × Real.Angle,Real.Angle) :=
  (oldCoreExteriorDetector b).comp (phaseLiftedInnerBoundary b)

def ownCorePhaseDetector (b : Bool) : C(Real.Angle × Real.Angle,Real.Angle) :=
  (ownCoreExteriorDetector b).comp (phaseLiftedInnerBoundary b)

theorem ownCore_meridian_winding (b : Bool) :
    angularLoopWinding (innerMeridianGenerator.map (ownCorePhaseDetector b).continuous) =
      if b then -1 else 1 := by
  exact (angularLoopWinding_eq_of_pointwise (b := ownMeridianDetectorLoop b)
    (fun t => ownCoreExteriorDetector_meridian_read b (meridianPhase t))).trans
      (ownMeridianDetector_winding b)

/-- The same meridian, kept on the full adjacent tube when evaluating
against the fixed old core. Its circle bounds the actual radial disk. -/
private def oldCoreMeridianFilling (b : Bool) : C(unitInterval × unitInterval, SignedLiftComplement b) :=
  ⟨fun p => ⟨continuousLiftedTube b (tubeRadial (p.1,meridianMarkedParam (meridianPhase p.2))),
    continuousLiftedTube_avoids_oldCore b _⟩,
    ((continuousLiftedTube b).continuous.comp (continuous_tubeRadial.comp
      (continuous_fst.prodMk (continuous_meridianMarkedParam.comp
        (continuous_meridianPhase.comp continuous_snd))))).subtype_mk _⟩

private def oldCoreMeridianFamily (b : Bool) : C(unitInterval × unitInterval,Real.Angle) :=
  ⟨fun p => signedAngleDetector b (oldCoreMeridianFilling b p),
    (continuous_signedAngleDetector b).comp (oldCoreMeridianFilling b).continuous⟩

private theorem oldCoreMeridianFamily_periodic (b : Bool) (s : unitInterval) :
    oldCoreMeridianFamily b (s,1) = oldCoreMeridianFamily b (s,0) := by
  apply congrArg (signedAngleDetector b)
  apply Subtype.ext
  change continuousLiftedTube b (tubeRadial (s,meridianMarkedParam (meridianPhase 1))) =
    continuousLiftedTube b (tubeRadial (s,meridianMarkedParam (meridianPhase 0)))
  rw [meridianPhase_endpoints]

private theorem oldCoreMeridianFamily_one (b : Bool) (t : unitInterval) :
    oldCoreMeridianFamily b (1,t) = oldCorePhaseDetector b (innerMeridianGenerator t) := by
  apply congrArg (signedAngleDetector b)
  apply Subtype.ext
  change continuousLiftedTube b (tubeRadial (1,meridianMarkedParam (meridianPhase t))) =
    continuousLiftedTube b (meridianMarkedParam (meridianPhase t))
  rw [tubeRadial_one]

private theorem oldCoreMeridianFamily_zero (b : Bool) (t : unitInterval) :
    oldCoreMeridianFamily b (0,t) = oldCoreMeridianFamily b (0,0) := by
  apply congrArg (signedAngleDetector b)
  apply Subtype.ext
  change continuousLiftedTube b (tubeRadial (0,meridianMarkedParam (meridianPhase t))) =
    continuousLiftedTube b (tubeRadial (0,meridianMarkedParam (meridianPhase 0)))
  rw [tubeRadial_zero,tubeRadial_zero]
  rfl

theorem oldCore_meridian_winding_zero (b : Bool) :
    angularLoopWinding (innerMeridianGenerator.map (oldCorePhaseDetector b).continuous) = 0 := by
  calc
    _ = angularLoopWinding (angleFamilyLoop (oldCoreMeridianFamily b) (oldCoreMeridianFamily_periodic b) 1) :=
      angularLoopWinding_eq_of_pointwise (fun t => (oldCoreMeridianFamily_one b t).symm)
    _ = angularLoopWinding (angleFamilyLoop (oldCoreMeridianFamily b) (oldCoreMeridianFamily_periodic b) 0) :=
      angleFamilyLoop_winding_eq (oldCoreMeridianFamily b) (oldCoreMeridianFamily_periodic b) 1 0
    _ = angularLoopWinding (Path.refl (oldCoreMeridianFamily b (0,0))) :=
      angularLoopWinding_eq_of_pointwise (oldCoreMeridianFamily_zero b)
    _ = 0 := angularLoopWinding_const _

/-- Rebase the actual adjacent longitude by continuously shifting its
original increasing source angle. All loops use the same literal normal mark. -/
private def longitudeRebase (p : unitInterval × unitInterval) : Real.Angle :=
  longitudeSource p.2 + (((p.1 : ℝ) * (locθ₀.toReal - adjacentSigma 0) : ℝ) : Real.Angle)

private theorem continuous_longitudeRebase : Continuous longitudeRebase :=
  (continuous_longitudeSource.comp continuous_snd).add (Real.Angle.continuous_coe.comp
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const))

private theorem longitudeRebase_zero (t : unitInterval) : longitudeRebase (0,t) = longitudeSource t := by
  simp [longitudeRebase]

private theorem longitudeRebase_one (t : unitInterval) : longitudeRebase (1,t) = commonLongitudePhase t := by
  change (adjacentSigma t : Real.Angle) + ((1 * (locθ₀.toReal - adjacentSigma 0) : ℝ) : Real.Angle) =
    locθ₀ + ((2 * π * (t : ℝ) : ℝ) : Real.Angle)
  rw [one_mul]
  conv_rhs => rw [← Real.Angle.coe_toReal locθ₀]
  rw [← Real.Angle.coe_add,← Real.Angle.coe_add]
  congr 1
  simp [adjacentSigma]
  ring

private def longitudeRebaseFamily (b : Bool) : C(unitInterval × unitInterval, Real.Angle) :=
  (oldCorePhaseDetector b).comp ⟨fun p => (longitudeRebase p,meridianPhase 0),
    continuous_longitudeRebase.prodMk continuous_const⟩

private theorem longitudeRebaseFamily_periodic (b : Bool) (s : unitInterval) :
    longitudeRebaseFamily b (s,1) = longitudeRebaseFamily b (s,0) := by
  change oldCorePhaseDetector b (longitudeRebase (s,1),meridianPhase 0) =
    oldCorePhaseDetector b (longitudeRebase (s,0),meridianPhase 0)
  simp only [longitudeRebase,longitudeSource_endpoints]

private theorem longitudeRebaseFamily_zero (b : Bool) (t : unitInterval) :
    longitudeRebaseFamily b (0,t) = longitudeDetectorLoop b (originalMeridianNormal (meridianPhase 0)) t := by
  change oldCorePhaseDetector b (longitudeRebase (0,t),meridianPhase 0) =
    signedAngleDetector b (liftedLongitudeRadial b (originalMeridianNormal (meridianPhase 0)) (1,longitudeSource t))
  rw [longitudeRebase_zero]
  apply congrArg (signedAngleDetector b)
  apply Subtype.ext
  exact (liftedLongitudeRadial_one b _ _).symm

private theorem longitudeRebaseFamily_one (b : Bool) (t : unitInterval) :
    longitudeRebaseFamily b (1,t) = oldCorePhaseDetector b (innerLongitudeGenerator t) := by
  change oldCorePhaseDetector b (longitudeRebase (1,t),meridianPhase 0) =
    oldCorePhaseDetector b (commonLongitudePhase t,meridianPhase 0)
  rw [longitudeRebase_one]

theorem oldCore_longitude_winding (b : Bool) :
    angularLoopWinding (innerLongitudeGenerator.map (oldCorePhaseDetector b).continuous) =
      if b then 1 else -1 := by
  calc
    _ = angularLoopWinding (angleFamilyLoop (longitudeRebaseFamily b) (longitudeRebaseFamily_periodic b) 1) :=
      angularLoopWinding_eq_of_pointwise (fun t => (longitudeRebaseFamily_one b t).symm)
    _ = angularLoopWinding (angleFamilyLoop (longitudeRebaseFamily b) (longitudeRebaseFamily_periodic b) 0) :=
      angleFamilyLoop_winding_eq (longitudeRebaseFamily b) (longitudeRebaseFamily_periodic b) 1 0
    _ = angularLoopWinding (longitudeDetectorLoop b (originalMeridianNormal (meridianPhase 0))) :=
      angularLoopWinding_eq_of_pointwise (longitudeRebaseFamily_zero b)
    _ = _ := longitudeDetector_winding b _

end Poincare4D.ActualDesignDatum
