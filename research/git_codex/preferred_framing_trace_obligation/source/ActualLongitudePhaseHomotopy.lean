import ActualMeridianCharacter

/-! The two actual outside port phases on the original outer circle, moved
continuously to the unshifted phase while fixing the actual basepoint. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.PreferredFramingTraceObligation
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing FramingInvariant unitInterval
open FiniteOuterTorusTwist (phaseCoordinate)

theorem one_port_center_norm (b : Bool) : ‖FiniteKinkPorts.center ((0 : Fin 1),b)‖ = 1 := by
  cases b <;> norm_num [FiniteKinkPorts.center,FiniteKinkPorts.centerReal]

theorem outerBase_one_coe (θ : loopCircle) :
    ((FiniteOuterCoordinates.circleCoordinate 1).symm θ : Plane) =
      (8 : ℂ) * (phaseCoordinate θ : Plane) := by
  have hr : FiniteKinkPorts.outerRadius 1 = (8 : ℝ) := by norm_num [FiniteKinkPorts.outerRadius]
  calc
    ((FiniteOuterCoordinates.circleCoordinate 1).symm θ : Plane) =
        FiniteKinkPorts.outerRadius 1 •
          (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0) θ : Plane) :=
      FiniteOuterCoordinates.circleCoordinate_symm_coe 1 θ
    _ = (8 : ℂ) * (phaseCoordinate θ : Plane) := by
      rw [hr]
      norm_num [phaseCoordinate,Complex.real_smul]

def shiftedOuterValue (b : Bool) : C(I × loopCircle,Plane) where
  toFun p := ((FiniteOuterCoordinates.circleCoordinate 1).symm p.2 : Plane) -
    (1-(p.1 : ℝ)) • FiniteKinkPorts.center ((0 : Fin 1),b)
  continuous_toFun :=
    (continuous_subtype_val.comp
      ((FiniteOuterCoordinates.circleCoordinate 1).symm.continuous.comp continuous_snd)).sub
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const)

theorem shiftedOuterValue_ne_zero (b : Bool) (p : I × loopCircle) : shiftedOuterValue b p ≠ 0 := by
  intro h
  have he : ((FiniteOuterCoordinates.circleCoordinate 1).symm p.2 : Plane) =
      (1-(p.1 : ℝ)) • FiniteKinkPorts.center ((0 : Fin 1),b) := sub_eq_zero.mp h
  have hn := mem_sphere_zero_iff_norm.mp ((FiniteOuterCoordinates.circleCoordinate 1).symm p.2).property
  have hb : ‖(1-(p.1 : ℝ)) • FiniteKinkPorts.center ((0 : Fin 1),b)‖ ≤ 1 := by
    rw [norm_smul,one_port_center_norm,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
    linarith [p.1.property.1]
  rw [he] at hn
  have hr : FiniteKinkPorts.outerRadius 1 = (8 : ℝ) := by norm_num [FiniteKinkPorts.outerRadius]
  rw [hr] at hn
  linarith

def shiftedOuterPhase (b : Bool) : C(I × loopCircle,Circle) where
  toFun p := phase (shiftedOuterValue b p) (shiftedOuterValue_ne_zero b p)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (shiftedOuterValue b).continuous.div
      (Complex.continuous_ofReal.comp (shiftedOuterValue b).continuous.norm)
      (fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (shiftedOuterValue_ne_zero b p)))

theorem shiftedOuterValue_start (b : Bool) (θ : loopCircle) :
    shiftedOuterValue b (0,θ) = ((FiniteOuterCoordinates.circleCoordinate 1).symm θ : Plane) -
      FiniteKinkPorts.center ((0 : Fin 1),b) := by
  have ht : ((0 : I) : ℝ) = 0 := rfl
  change ((FiniteOuterCoordinates.circleCoordinate 1).symm θ : Plane) -
    (1-((0 : I) : ℝ)) • FiniteKinkPorts.center ((0 : Fin 1),b) =
      ((FiniteOuterCoordinates.circleCoordinate 1).symm θ : Plane) -
        FiniteKinkPorts.center ((0 : Fin 1),b)
  rw [ht]
  simp

theorem shiftedOuterValue_end (b : Bool) (θ : loopCircle) :
    shiftedOuterValue b (1,θ) = (8 : ℂ) * (phaseCoordinate θ : Plane) := by
  have ht : ((1 : I) : ℝ) = 1 := rfl
  change ((FiniteOuterCoordinates.circleCoordinate 1).symm θ : Plane) -
    (1-((1 : I) : ℝ)) • FiniteKinkPorts.center ((0 : Fin 1),b) = _
  rw [ht]
  simpa only [sub_self,zero_smul,sub_zero] using outerBase_one_coe θ

theorem shiftedOuterPhase_start (b : Bool) (θ : loopCircle) :
    shiftedOuterPhase b (0,θ) = basePortPhase ((0 : Fin 1),b)
      (FiniteKinkPorts.outerMark
        ((FiniteOuterCoordinates.circleCoordinate 1).symm θ,positiveNormal.val)).1 := by
  apply Subtype.ext
  change shiftedOuterValue b (0,θ) / (‖shiftedOuterValue b (0,θ)‖ : ℂ) = _
  rw [shiftedOuterValue_start]
  rfl

theorem shiftedOuterPhase_end (b : Bool) (θ : loopCircle) :
    shiftedOuterPhase b (1,θ) = phaseCoordinate θ := by
  apply Subtype.ext
  change shiftedOuterValue b (1,θ) / (‖shiftedOuterValue b (1,θ)‖ : ℂ) = _
  rw [shiftedOuterValue_end]
  simp

theorem shiftedOuterPhase_base (b : Bool) (t : I) : shiftedOuterPhase b (t,0) = 1 := by
  let a : ℝ := 8-(1-(t : ℝ))*(if b then -1 else 1)
  have ha : 0 < a := by
    cases b <;> dsimp [a] <;> linarith [t.property.1,t.property.2]
  have he : shiftedOuterValue b (t,0) = (a : ℂ) := by
    change ((FiniteOuterCoordinates.circleCoordinate 1).symm 0 : Plane) -
      (1-(t : ℝ)) • FiniteKinkPorts.center ((0 : Fin 1),b) = _
    rw [outerBase_one_coe,phaseCoordinate_zero]
    cases b <;>
      simp [FiniteKinkPorts.center,FiniteKinkPorts.centerReal,Complex.real_smul,a]
  apply Subtype.ext
  change shiftedOuterValue b (t,0) / (‖shiftedOuterValue b (t,0)‖ : ℂ) = 1
  rw [he]
  exact congrArg Subtype.val (phase_positive_real a ha)

theorem detectorBaseFactor_eq_one (s : Bool) : detectorBaseFactor s = 1 := by
  change (basePortPhase ((0 : Fin 1),false) _ * basePortPhase ((0 : Fin 1),true) _)^signExponent s = 1
  rw [←shiftedOuterPhase_start false 0,←shiftedOuterPhase_start true 0,
    shiftedOuterPhase_base,shiftedOuterPhase_base]
  simp

theorem wholeDetector_base_eq_one (s : Bool) :
    wholeDetector s (peripheralBase (oneSign s)) = 1 := by
  rw [wholeDetector_base,detectorBaseFactor_eq_one]

theorem wholeDetector_outer_formula (s : Bool) (θ : loopCircle) (w : PuncturedDisk normalRadius) :
    wholeDetector s (outerPunctured (oneSign s) (θ,w)) = normalPhase normalRadius w *
      (shiftedOuterPhase false (0,θ) * shiftedOuterPhase true (0,θ))^signExponent s := by
  have h := wholeDetector_outside s (outerOutsideLift (oneSign s) (θ,w))
  rw [shiftedOuterPhase_start,shiftedOuterPhase_start]
  exact h

def longitudePhaseHomotopy (s : Bool) (k : ℤ) : C(I × loopCircle,Circle) where
  toFun p := (phaseCoordinate p.2)^k *
    (shiftedOuterPhase false p * shiftedOuterPhase true p)^signExponent s
  continuous_toFun :=
    ((phaseCoordinate.continuous.comp continuous_snd).zpow k).mul
      (((shiftedOuterPhase false).continuous.mul (shiftedOuterPhase true).continuous).zpow (signExponent s))

theorem longitudePhaseHomotopy_end (s : Bool) (k : ℤ) (θ : loopCircle) :
    longitudePhaseHomotopy s k (1,θ) = (phaseCoordinate θ)^(k+2*signExponent s) := by
  change (phaseCoordinate θ)^k *
    (shiftedOuterPhase false (1,θ) * shiftedOuterPhase true (1,θ))^signExponent s = _
  rw [shiftedOuterPhase_end,shiftedOuterPhase_end,mul_zpow,←mul_assoc,←zpow_add,←zpow_add]
  congr 1
  ring

theorem longitudePhaseHomotopy_base (s : Bool) (k : ℤ) (t : I) :
    longitudePhaseHomotopy s k (t,0) = 1 := by
  change (phaseCoordinate 0)^k *
    (shiftedOuterPhase false (t,0) * shiftedOuterPhase true (t,0))^signExponent s = _
  rw [phaseCoordinate_zero,shiftedOuterPhase_base,shiftedOuterPhase_base]
  simp

def longitudeAngleHomotopy (s : Bool) (k : ℤ) : C(I × loopCircle,loopCircle) :=
  (phaseCoordinate.symm : C(Circle,loopCircle)).comp (longitudePhaseHomotopy s k)

theorem longitudeAngleHomotopy_base (s : Bool) (k : ℤ) (t : I) :
    longitudeAngleHomotopy s k (t,0) = 0 := by
  apply phaseCoordinate.injective
  change phaseCoordinate (phaseCoordinate.symm (longitudePhaseHomotopy s k (t,0))) = _
  rw [Homeomorph.apply_symm_apply,longitudePhaseHomotopy_base,phaseCoordinate_zero]

theorem longitudeAngleHomotopy_end (s : Bool) (k : ℤ) (θ : loopCircle) :
    longitudeAngleHomotopy s k (1,θ) = (k+2*signExponent s) • θ := by
  apply phaseCoordinate.injective
  change phaseCoordinate (phaseCoordinate.symm (longitudePhaseHomotopy s k (1,θ))) = _
  rw [Homeomorph.apply_symm_apply,longitudePhaseHomotopy_end]
  simpa only [phaseCoordinate,AddCircle.homeomorphCircle_apply] using
    (AddCircle.toCircle_zsmul θ (k+2*signExponent s)).symm

end Poincare4D.PreferredFramingTraceObligation
