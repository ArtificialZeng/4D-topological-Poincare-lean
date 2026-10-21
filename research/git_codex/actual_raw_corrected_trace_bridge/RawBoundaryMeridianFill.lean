import RawBoundaryAnnulus

/-! Literal transport of each original outside-port normal circle to the
outer rim of the ORIGINAL one-kink boundary, and its normal-disk cap. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualRawCorrectedTraceBridge
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing unitInterval

def portX (b : Bool) : ℝ := if b then -(3/4) else 5/4

theorem portX_eq (b : Bool) :
    (portX b : ℂ) = FiniteKinkPorts.center ((0 : Fin 1),b) + (portBase : Plane) := by
  cases b <;> norm_num [portX, FiniteKinkPorts.center, FiniteKinkPorts.centerReal,
    portBase, portRadius]

def verticalPoint (b : Bool) (t : I) : Plane :=
  (portX b : ℂ) + Complex.ofReal (2*(t:ℝ))*Complex.I

def acrossPoint (b : Bool) (t : I) : Plane :=
  Complex.ofReal ((1-(t:ℝ))*portX b) + 2*Complex.I

def outerPoint (t : I) : Plane := Complex.ofReal (2+6*(t:ℝ))*Complex.I

theorem verticalPoint_mem (b : Bool) (t : I) :
    verticalPoint b t ∈ FiniteKinkPorts.outsideBase 1 := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · calc
      _ ≤ ‖(portX b : ℂ)‖ + ‖Complex.ofReal (2*(t:ℝ))*Complex.I‖ := norm_add_le _ _
      _ ≤ 5/4 + 2 := by
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hx : |portX b| ≤ 5/4 := by cases b <;> norm_num [portX]
        exact add_le_add hx (by
          rw [abs_of_nonneg t.property.1]
          norm_num
          linarith [t.property.2])
      _ ≤ _ := by norm_num [FiniteKinkPorts.outerRadius]
  · intro h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    have ha0 : a.1 = (0 : Fin 1) := Subsingleton.elim _ _
    have hr := Complex.abs_re_le_norm (verticalPoint b t - FiniteKinkPorts.center a)
    have hd : portRadius ≤ dist (verticalPoint b t) (FiniteKinkPorts.center a) := by
      rw [dist_eq_norm]
      apply le_trans _ hr
      rcases a with ⟨k,c⟩
      dsimp at ha0
      subst k
      cases b <;> cases c <;>
        norm_num [verticalPoint, portX, FiniteKinkPorts.center,
          FiniteKinkPorts.centerReal, portRadius]
    exact not_lt_of_ge hd (mem_ball.mp ha)

theorem acrossPoint_mem (b : Bool) (t : I) :
    acrossPoint b t ∈ FiniteKinkPorts.outsideBase 1 := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · change ‖(((1-(t:ℝ))*portX b : ℝ) : ℂ) + 2*Complex.I‖ ≤ _
    calc
      _ ≤ ‖(((1-(t:ℝ))*portX b : ℝ) : ℂ)‖ + ‖(2:ℂ)*Complex.I‖ := norm_add_le _ _
      _ ≤ 5/4 + 2 := by
        have hx : |portX b| ≤ 5/4 := by cases b <;> norm_num [portX]
        have ht : |1-(t:ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (by linarith [t.property.2])]
          linarith [t.property.1]
        simpa only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          mul_one, one_mul, Complex.norm_ofNat, abs_mul] using
          add_le_add (mul_le_mul ht hx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)) (le_refl (2:ℝ))
      _ ≤ _ := by norm_num [FiniteKinkPorts.outerRadius]
  · intro h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    have hi := Complex.im_le_norm (acrossPoint b t - FiniteKinkPorts.center a)
    have hd : portRadius ≤ dist (acrossPoint b t) (FiniteKinkPorts.center a) := by
      rw [dist_eq_norm]
      apply le_trans _ hi
      norm_num [acrossPoint, FiniteKinkPorts.center, portRadius]
    exact not_lt_of_ge hd (mem_ball.mp ha)

theorem outerPoint_mem (t : I) : outerPoint t ∈ FiniteKinkPorts.outsideBase 1 := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · simp only [outerPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [abs_of_nonneg (by linarith [t.property.1])]
    norm_num [FiniteKinkPorts.outerRadius]
    linarith [t.property.2]
  · intro h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    have hi := Complex.im_le_norm (outerPoint t - FiniteKinkPorts.center a)
    have hd : portRadius ≤ dist (outerPoint t) (FiniteKinkPorts.center a) := by
      rw [dist_eq_norm]
      apply le_trans _ hi
      dsimp [outerPoint, FiniteKinkPorts.center]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero]
      norm_num [portRadius]
      linarith [t.property.1]
    exact not_lt_of_ge hd (mem_ball.mp ha)

def portBasePoint (b : Bool) : FiniteKinkPorts.Base 1 :=
  ⟨verticalPoint b 0, verticalPoint_mem b 0⟩

def transportCorner (b : Bool) : FiniteKinkPorts.Base 1 :=
  ⟨verticalPoint b 1, verticalPoint_mem b 1⟩

def transportApex : FiniteKinkPorts.Base 1 := ⟨outerPoint 0, outerPoint_mem 0⟩

def transportEnd : FiniteKinkPorts.Base 1 := ⟨outerPoint 1, outerPoint_mem 1⟩

def verticalPath (b : Bool) : Path (portBasePoint b) (transportCorner b) where
  toFun t := ⟨verticalPoint b t, verticalPoint_mem b t⟩
  continuous_toFun := by unfold verticalPoint; fun_prop
  source' := rfl
  target' := rfl

def acrossPath (b : Bool) : Path (transportCorner b) transportApex where
  toFun t := ⟨acrossPoint b t, acrossPoint_mem b t⟩
  continuous_toFun := by unfold acrossPoint; fun_prop
  source' := by apply Subtype.ext; simp [acrossPoint, transportCorner, verticalPoint]
  target' := by apply Subtype.ext; simp [acrossPoint, transportApex, outerPoint]

def outerPath : Path transportApex transportEnd where
  toFun t := ⟨outerPoint t, outerPoint_mem t⟩
  continuous_toFun := by unfold outerPoint; fun_prop
  source' := rfl
  target' := rfl

/-- An explicit path inside the original punctured outside base. -/
def meridianTransportPath (b : Bool) : Path (portBasePoint b) transportEnd :=
  ((verticalPath b).trans (acrossPath b)).trans outerPath

theorem normalPhase_norm (s : Bool) (θ : loopCircle) :
    ‖(normalPhase s θ : Plane)‖ = normalRadius := by
  simp [normalPhase, normalRadius]

def transportedMeridian (s : Bool) (b : Bool) : C(I × loopCircle, RawBoundary s) :=
  ⟨fun p => ⟨FiniteKinkPlumbing.outsideInclusion (OneSign s)
      (meridianTransportPath b p.1, normalPhase s p.2), by
        rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
        exact Or.inr (normalPhase_norm s p.2)⟩,
    by
      apply Continuous.subtype_mk
      apply (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (OneSign s)).continuous.comp
      apply Continuous.prodMk ((meridianTransportPath b).continuous.comp continuous_fst)
      unfold normalPhase
      apply Continuous.subtype_mk
      exact (KinkyPlumbing.planeTwist s).continuous.comp
        (continuous_const.mul (continuous_subtype_val.comp
          (FiniteOuterTorusTwist.phaseCoordinate.continuous.comp continuous_snd)))⟩

def outerNormalCap (s : Bool) : C(GlobalPlumbingPushOff.NormalDisk, RawBoundary s) :=
  ⟨fun w => ⟨FiniteKinkPlumbing.outsideInclusion (OneSign s) (transportEnd,w), by
      rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
      left
      norm_num [transportEnd, outerPoint, FiniteKinkPorts.outerRadius]⟩,
    ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (OneSign s)).continuous.comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem transportedMeridian_start (s : Bool) (b : Bool) (θ : loopCircle) :
    (transportedMeridian s b (0,θ) : RawSpace s) =
      FiniteKinkPlumbing.outsideInclusion (OneSign s)
        (FiniteKinkPorts.outsidePort ⟨(0,b),(portBase,normalPhase s θ)⟩) := by
  change FiniteKinkPlumbing.outsideInclusion (OneSign s)
    (meridianTransportPath b 0,normalPhase s θ) = _
  rw [(meridianTransportPath b).source]
  congr 1
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  simpa [portBasePoint, verticalPoint, FiniteKinkPorts.outsidePort] using portX_eq b

theorem transportedMeridian_end (s : Bool) (b : Bool) (θ : loopCircle) :
    transportedMeridian s b (1,θ) = outerNormalCap s (normalPhase s θ) := by
  apply Subtype.ext
  change FiniteKinkPlumbing.outsideInclusion (OneSign s)
    (meridianTransportPath b 1,normalPhase s θ) = _
  rw [(meridianTransportPath b).target]
  rfl

end Poincare4D.ActualRawCorrectedTraceBridge
