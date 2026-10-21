import PinnedPantsGeometry
import ActualPantsBoundaryTransport

/-! Faithful local reference source port of the actual round-pants boundary
semicircle/central-strip decomposition. Original source locations:
TwoFillingDetection:584--625,663--666; ClosedTerminalFinitePantsRelations:28--201.
Only the literal paths and their actual quotient relation are included.
Reference authors retain credit; current End/asHom adaptation is local. -/
noncomputable section
set_option autoImplicit false
open Set Metric DifferentialGeometry.Topology
open scoped Topology ContinuousMap unitInterval ComplexConjugate
namespace Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants

def circleRotate (c : Circle) : C(Circle,Circle) := ⟨fun z => c*z,by fun_prop⟩
def pantsQuarter : Circle := Circle.exp (Real.pi / 2)

theorem coe_pantsQuarter : (pantsQuarter : ℂ) = Complex.I := by
  unfold pantsQuarter
  rw [Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I


def circleLoop : Path (1:Circle) 1 where
  toFun t := Circle.exp (2*Real.pi*t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem norm_sub_real_bounds (z : ℂ) (c : ℝ) :
    ‖z‖-|c| ≤ ‖z-c‖ ∧ ‖z-c‖ ≤ ‖z‖+|c| := by
  have h₁ := norm_sub_norm_le z (c:ℂ)
  have h₂ := norm_sub_le z (c:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at h₁ h₂
  exact ⟨h₁,h₂⟩
theorem abs_planarCenter_le (k : ℕ) (j : Fin k) : |planarCenter k j| ≤ 3/2 := by
  unfold planarCenter
  split_ifs <;> norm_num

theorem norm_mul_exp_mul_I (c : ℂ) (θ : ℝ) : ‖c * Complex.exp (θ * Complex.I)‖ = ‖c‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem re_mul_exp_mul_I (c : ℂ) (θ : ℝ) :
    (c * Complex.exp (θ * Complex.I)).re = c.re * Real.cos θ - c.im * Real.sin θ := by
  rw [Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem sin_pi_mul_nonneg (s : I) : 0 ≤ Real.sin (Real.pi * s) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.2.1)
    (mul_le_of_le_one_right Real.pi_pos.le s.2.2)

def pantsArcValue (c : ℂ) (s : I) : ℂ := c * Complex.exp ((Real.pi * s : ℝ) * Complex.I)

theorem continuous_pantsArcValue (c : ℂ) : Continuous (pantsArcValue c) := by
  unfold pantsArcValue
  fun_prop

theorem norm_pantsArcValue (c : ℂ) (s : I) : ‖pantsArcValue c s‖ = ‖c‖ :=
  norm_mul_exp_mul_I _ _

theorem re_pantsArcValue_top (s : I) : (pantsArcValue (3 * Complex.I) s).re < 1 / 2 := by
  rw [pantsArcValue, re_mul_exp_mul_I]
  have := sin_pi_mul_nonneg s
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  norm_num
  linarith

theorem re_pantsArcValue_bot (s : I) : -(1 / 2) < (pantsArcValue (-(3 * Complex.I)) s).re := by
  rw [pantsArcValue, re_mul_exp_mul_I]
  have := sin_pi_mul_nonneg s
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  norm_num
  linarith

theorem pantsArcValue_zero (c : ℂ) : pantsArcValue c 0 = c := by
  simp [pantsArcValue]

theorem pantsArcValue_one (c : ℂ) : pantsArcValue c 1 = -c := by
  simp [pantsArcValue, Complex.exp_pi_mul_I]

def pantsStripValue (s : I) : ℂ := ((6 * s - 3 : ℝ) : ℂ) * Complex.I

theorem re_pantsStripValue (s : I) : (pantsStripValue s).re = 0 := by
  simp [pantsStripValue]

theorem closedPants_mem_of_norm (z : ℂ) (hz : ‖z‖ = 3) : z ∈ planarModel 3 := by
  refine ⟨hz.le, fun j hj => ?_⟩
  have h := (norm_sub_real_bounds z (planarCenter 3 j)).1
  have hc := abs_planarCenter_le 3 j
  linarith

def closedPantsOuter : C(Circle, ClosedPants) :=
  (closedPantsCircle 0).comp (circleRotate pantsQuarter)

theorem coe_closedPantsOuter (t : Circle) :
    ((closedPantsOuter t : ClosedPants) : ℂ) = 3 * Complex.I * t := by
  change planarCircleMap 3 0 (pantsQuarter * t) = _
  simp [planarCircleMap, planarCenter, planarRadius, coe_pantsQuarter]
  ring

theorem re_closedPantsOuter_one : ((closedPantsOuter 1 : ClosedPants) : ℂ).re = 0 := by
  rw [coe_closedPantsOuter]
  simp

abbrev closedPantsBase : ↥(closedPantsLeft ∩ closedPantsRight) :=
  ⟨closedPantsOuter 1,
    show ((closedPantsOuter 1 : ClosedPants) : ℂ).re < 1 / 2 by
      rw [re_closedPantsOuter_one]; norm_num,
    show -(1 / 2) < ((closedPantsOuter 1 : ClosedPants) : ℂ).re by
      rw [re_closedPantsOuter_one]; norm_num⟩

def closedPantsBot : ClosedPants :=
  ⟨-(3 * Complex.I), closedPantsStrip_subset ⟨by simp, by simp, by simp⟩⟩

def closedPantsStripBot : ↥(closedPantsLeft ∩ closedPantsRight) :=
  ⟨closedPantsBot, show (-(3 * Complex.I)).re < 1 / 2 by simp,
    show -(1 / 2) < (-(3 * Complex.I)).re by simp⟩

theorem coe_closedPantsBase : ((closedPantsBase.1 : ClosedPants) : ℂ) = 3 * Complex.I := by
  change ((closedPantsOuter 1 : ClosedPants) : ℂ) = _
  rw [coe_closedPantsOuter, Circle.coe_one, mul_one]

def closedPantsLeftArc : Path (interToLeft closedPantsLeft closedPantsRight closedPantsBase)
    (interToLeft closedPantsLeft closedPantsRight closedPantsStripBot) where
  toFun s := ⟨⟨pantsArcValue (3 * Complex.I) s, closedPants_mem_of_norm _ (by
    rw [norm_pantsArcValue]; simp)⟩, re_pantsArcValue_top s⟩
  continuous_toFun := ((continuous_pantsArcValue _).subtype_mk _).subtype_mk _
  source' := by
    apply Subtype.ext
    apply Subtype.ext
    change pantsArcValue (3 * Complex.I) 0 = ((closedPantsBase.1 : ClosedPants) : ℂ)
    rw [pantsArcValue_zero, coe_closedPantsBase]
  target' := by
    apply Subtype.ext
    apply Subtype.ext
    change pantsArcValue (3 * Complex.I) 1 = -(3 * Complex.I)
    rw [pantsArcValue_one]

def closedPantsRightArc : Path (interToRight closedPantsLeft closedPantsRight closedPantsStripBot)
    (interToRight closedPantsLeft closedPantsRight closedPantsBase) where
  toFun s := ⟨⟨pantsArcValue (-(3 * Complex.I)) s, closedPants_mem_of_norm _ (by
    rw [norm_pantsArcValue]; simp)⟩, re_pantsArcValue_bot s⟩
  continuous_toFun := ((continuous_pantsArcValue _).subtype_mk _).subtype_mk _
  source' := by
    apply Subtype.ext
    apply Subtype.ext
    change pantsArcValue (-(3 * Complex.I)) 0 = -(3 * Complex.I)
    rw [pantsArcValue_zero]
  target' := by
    apply Subtype.ext
    apply Subtype.ext
    change pantsArcValue (-(3 * Complex.I)) 1 = ((closedPantsBase.1 : ClosedPants) : ℂ)
    rw [pantsArcValue_one, coe_closedPantsBase, neg_neg]

def closedPantsStripPath : Path closedPantsStripBot closedPantsBase where
  toFun s := ⟨⟨pantsStripValue s, closedPantsStrip_subset ⟨by
      rw [pantsStripValue, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [s.2.1, s.2.2], by
      rw [re_pantsStripValue]; norm_num, by rw [re_pantsStripValue]; norm_num⟩⟩,
    show (pantsStripValue s).re < 1 / 2 by rw [re_pantsStripValue]; norm_num,
    show -(1 / 2) < (pantsStripValue s).re by rw [re_pantsStripValue]; norm_num⟩
  continuous_toFun := (((by unfold pantsStripValue; fun_prop :
    Continuous pantsStripValue).subtype_mk _).subtype_mk _)
  source' := by
    apply Subtype.ext
    apply Subtype.ext
    change pantsStripValue 0 = -(3 * Complex.I)
    simp [pantsStripValue]
  target' := by
    apply Subtype.ext
    apply Subtype.ext
    change pantsStripValue 1 = ((closedPantsBase.1 : ClosedPants) : ℂ)
    rw [coe_closedPantsBase]
    simp [pantsStripValue]
    norm_num

def closedPantsLoopLeft : Path (interToLeft closedPantsLeft closedPantsRight closedPantsBase)
    (interToLeft closedPantsLeft closedPantsRight closedPantsBase) :=
  closedPantsLeftArc.trans
    (closedPantsStripPath.map (interToLeft closedPantsLeft closedPantsRight).continuous)

def closedPantsLoopRight : Path (interToRight closedPantsLeft closedPantsRight closedPantsBase)
    (interToRight closedPantsLeft closedPantsRight closedPantsBase) :=
  (closedPantsStripPath.map
    (interToRight closedPantsLeft closedPantsRight).continuous).symm.trans closedPantsRightArc

def closedPantsLeftPath : Path closedPantsBase.1 closedPantsBot :=
  closedPantsLeftArc.map (subsetToAmbient closedPantsLeft).continuous

def closedPantsRightPath : Path closedPantsBot closedPantsBase.1 :=
  closedPantsRightArc.map (subsetToAmbient closedPantsRight).continuous

def closedPantsMidPath : Path closedPantsBot closedPantsBase.1 :=
  closedPantsStripPath.map (subsetToAmbient (closedPantsLeft ∩ closedPantsRight)).continuous

theorem closedPantsOuter_circleLoop :
    circleLoop.map closedPantsOuter.continuous =
      closedPantsLeftPath.trans closedPantsRightPath := by
  ext t
  rw [Path.trans_apply]
  split_ifs with h
  · change ((closedPantsOuter (Circle.exp (2 * Real.pi * t)) : ClosedPants) : ℂ) =
      pantsArcValue (3 * Complex.I) _
    rw [coe_closedPantsOuter, Circle.coe_exp, pantsArcValue]
    push_cast
    ring_nf
  · change ((closedPantsOuter (Circle.exp (2 * Real.pi * t)) : ClosedPants) : ℂ) =
      pantsArcValue (-(3 * Complex.I)) _
    rw [coe_closedPantsOuter, Circle.coe_exp, pantsArcValue]
    have he : (((Real.pi * (2 * (t : ℝ) - 1) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [he, Complex.exp_sub, Complex.exp_pi_mul_I]
    field_simp

theorem closedPantsOuter_map_circleLoop :
    FundamentalGroup.map closedPantsOuter 1 (FundamentalGroup.fromPath ⟦circleLoop⟧) =
      FundamentalGroup.fromPath ⟦closedPantsMidPath.symm.trans closedPantsRightPath⟧ *
        FundamentalGroup.fromPath ⟦closedPantsLeftPath.trans closedPantsMidPath⟧ := by
  rw [FundamentalGroup.mul_def]
  apply CategoryTheory.End.ext
  change (⟦circleLoop.map closedPantsOuter.continuous⟧ : Path.Homotopic.Quotient _ _) = _
  rw [closedPantsOuter_circleLoop]
  have hq : ∀ {x y : ClosedPants} (q : Path x y),
      (⟦q⟧ : Path.Homotopic.Quotient x y) = Path.Homotopic.Quotient.mk q := fun q => rfl
  simp only [hq, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk closedPantsMidPath)
    (Path.Homotopic.Quotient.mk closedPantsMidPath).symm, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

theorem map_closedPantsLoopLeft :
    @id (FundamentalGroup ClosedPants closedPantsBase.1) (FundamentalGroup.map
        (subsetToAmbient closedPantsLeft) _ (FundamentalGroup.fromPath ⟦closedPantsLoopLeft⟧)) =
      FundamentalGroup.fromPath ⟦closedPantsLeftPath.trans closedPantsMidPath⟧ := by
  apply CategoryTheory.End.ext
  change (⟦closedPantsLoopLeft.map (subsetToAmbient closedPantsLeft).continuous⟧ :
    Path.Homotopic.Quotient _ _) = _
  rw [closedPantsLoopLeft, Path.map_trans]
  rfl

theorem map_closedPantsLoopRight :
    @id (FundamentalGroup ClosedPants closedPantsBase.1) (FundamentalGroup.map
        (subsetToAmbient closedPantsRight) _ (FundamentalGroup.fromPath ⟦closedPantsLoopRight⟧)) =
      FundamentalGroup.fromPath ⟦closedPantsMidPath.symm.trans closedPantsRightPath⟧ := by
  apply CategoryTheory.End.ext
  change (⟦closedPantsLoopRight.map (subsetToAmbient closedPantsRight).continuous⟧ :
    Path.Homotopic.Quotient _ _) = _
  rw [closedPantsLoopRight, Path.map_trans, Path.map_symm]
  rfl



end Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants
