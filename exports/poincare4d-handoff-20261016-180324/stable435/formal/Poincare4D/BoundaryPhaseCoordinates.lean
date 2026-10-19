import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-! Actual angular coordinates for the unit phase circle and positive-radius
normal circles. The real angle window omits its two endpoints; no global
continuous principal argument or abstract circle equivalence is assumed. -/

noncomputable section

open Set Metric Topology

namespace Poincare4D.BoundaryPhaseCoordinates

abbrev Phase := sphere (0 : ℂ) 1
abbrev AngleWindow := Ioo (-Real.pi) Real.pi

def phaseCircleHomeomorph : Phase ≃ₜ Circle where
  toFun z := ⟨z.1, z.2⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

@[simp] theorem phaseCircleHomeomorph_coe (z : Phase) :
    ((phaseCircleHomeomorph z : Circle) : ℂ) = (z : ℂ) := rfl

@[simp] theorem phaseCircleHomeomorph_symm_coe (z : Circle) :
    ((phaseCircleHomeomorph.symm z : Phase) : ℂ) = (z : ℂ) := rfl

def sphereScale (r : ℝ) (hr : 0 < r) : Phase ≃ₜ sphere (0 : ℂ) r where
  toFun z := ⟨r • (z : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp z.2, mul_one])⟩
  invFun z := ⟨r⁻¹ • (z : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp z.2, inv_mul_cancel₀ hr.ne'])⟩
  left_inv z := by
    apply Subtype.ext
    change r⁻¹ • (r • (z : ℂ)) = _
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv z := by
    apply Subtype.ext
    change r • (r⁻¹ • (z : ℂ)) = _
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  continuous_toFun := ((continuous_const : Continuous (fun _ : Phase => r)).smul
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_const : Continuous (fun _ : sphere (0 : ℂ) r => r⁻¹)).smul
    continuous_subtype_val).subtype_mk _

@[simp] theorem sphereScale_coe (r : ℝ) (hr : 0 < r) (z : Phase) :
    ((sphereScale r hr z : sphere (0 : ℂ) r) : ℂ) = r • (z : ℂ) := rfl

@[simp] theorem sphereScale_symm_coe (r : ℝ) (hr : 0 < r) (z : sphere (0 : ℂ) r) :
    ((sphereScale r hr).symm z : ℂ) = r⁻¹ • (z : ℂ) := rfl

def zeroAngle : AngleWindow := ⟨0, by constructor <;> linarith [Real.pi_pos]⟩

def phaseWindow (c : ℝ) : AngleWindow → Phase :=
  fun u => phaseCircleHomeomorph.symm (Circle.exp (c + (u : ℝ)))

@[simp] theorem phaseWindow_coe (c : ℝ) (u : AngleWindow) :
    (phaseWindow c u : ℂ) = (Circle.exp (c + (u : ℝ)) : ℂ) := rfl

theorem isOpenEmbedding_phaseWindow (c : ℝ) : IsOpenEmbedding (phaseWindow c) := by
  have hs : IsOpenEmbedding (fun u : AngleWindow => c + (u : ℝ)) :=
    (Homeomorph.addLeft c).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact phaseCircleHomeomorph.symm.continuous.comp (Circle.exp.continuous.comp hs.continuous)
  · intro u v huv
    have he : Circle.exp (c + (u : ℝ)) = Circle.exp (c + (v : ℝ)) :=
      congrArg phaseCircleHomeomorph huv
    rw [Circle.exp_add, Circle.exp_add] at he
    have he' : Circle.exp (u : ℝ) = Circle.exp (v : ℝ) := mul_left_cancel he
    have ha := congrArg (fun z : Circle => Complex.arg (z : ℂ)) he'
    rw [Circle.arg_exp u.2.1 u.2.2.le, Circle.arg_exp v.2.1 v.2.2.le] at ha
    exact Subtype.ext ha
  · exact phaseCircleHomeomorph.symm.isOpenMap.comp
      (isLocalHomeomorph_circleExp.isOpenMap.comp hs.isOpenMap)

def centeredArgument (c : ℝ) (z : Phase) : ℝ :=
  Complex.arg ((Circle.exp (-c) : ℂ) * (z : ℂ))

@[simp] theorem centeredArgument_phaseWindow (c : ℝ) (u : AngleWindow) :
    centeredArgument c (phaseWindow c u) = (u : ℝ) := by
  have he : Circle.exp (-c) * Circle.exp (c + (u : ℝ)) = Circle.exp (u : ℝ) := by
    rw [← Circle.exp_add]
    congr 1
    ring
  change Complex.arg ((Circle.exp (-c) : ℂ) * (Circle.exp (c + (u : ℝ)) : ℂ)) = _
  rw [← Circle.coe_mul, he, Circle.arg_exp u.2.1 u.2.2.le]

theorem phaseWindow_eq_iff (c : ℝ) (u v : AngleWindow) :
    phaseWindow c u = phaseWindow c v ↔ u = v :=
  (isOpenEmbedding_phaseWindow c).injective.eq_iff

def phaseWindowHomeomorph (c : ℝ) : AngleWindow ≃ₜ range (phaseWindow c) :=
  (isOpenEmbedding_phaseWindow c).isEmbedding.toHomeomorph

@[simp] theorem phaseWindowHomeomorph_apply_coe (c : ℝ) (u : AngleWindow) :
    ((phaseWindowHomeomorph c u : range (phaseWindow c)) : Phase) = phaseWindow c u := rfl

theorem phaseWindowHomeomorph_symm_arg (c : ℝ) (z : range (phaseWindow c)) :
    (((phaseWindowHomeomorph c).symm z : AngleWindow) : ℝ) = centeredArgument c z := by
  have hz : phaseWindow c ((phaseWindowHomeomorph c).symm z) = (z : Phase) :=
    congrArg Subtype.val ((phaseWindowHomeomorph c).apply_symm_apply z)
  rw [← hz, centeredArgument_phaseWindow]

theorem continuous_centeredArgument_onArc (c : ℝ) :
    Continuous (fun z : range (phaseWindow c) => centeredArgument c z) :=
  (continuous_subtype_val.comp (phaseWindowHomeomorph c).symm.continuous).congr
    (fun z => phaseWindowHomeomorph_symm_arg c z)

@[simp] theorem phaseWindow_zero (c : ℝ) :
    (phaseWindow c zeroAngle : ℂ) = (Circle.exp c : ℂ) := by
  simp [zeroAngle]

theorem phaseWindow_pi_div_two_zero :
    (phaseWindow (Real.pi / 2) zeroAngle : ℂ) = Complex.I := by
  rw [phaseWindow_zero, Circle.coe_exp, Complex.exp_mul_I]
  simp

def radiusWindow (r : ℝ) (hr : 0 < r) (c : ℝ) : AngleWindow → sphere (0 : ℂ) r :=
  sphereScale r hr ∘ phaseWindow c

@[simp] theorem radiusWindow_coe (r : ℝ) (hr : 0 < r) (c : ℝ) (u : AngleWindow) :
    (radiusWindow r hr c u : ℂ) = r • (Circle.exp (c + (u : ℝ)) : ℂ) := rfl

theorem isOpenEmbedding_radiusWindow (r : ℝ) (hr : 0 < r) (c : ℝ) :
    IsOpenEmbedding (radiusWindow r hr c) :=
  (sphereScale r hr).isOpenEmbedding.comp (isOpenEmbedding_phaseWindow c)

@[simp] theorem centeredArgument_radiusWindow (r : ℝ) (hr : 0 < r)
    (c : ℝ) (u : AngleWindow) :
    centeredArgument c ((sphereScale r hr).symm (radiusWindow r hr c u)) = (u : ℝ) := by
  simp only [radiusWindow, Function.comp_apply, Homeomorph.symm_apply_apply,
    centeredArgument_phaseWindow]

@[simp] theorem radiusWindow_zero (r : ℝ) (hr : 0 < r) (c : ℝ) :
    (radiusWindow r hr c zeroAngle : ℂ) = r • (Circle.exp c : ℂ) := by
  simp [zeroAngle]

theorem radiusWindow_pi_div_two_zero (r : ℝ) (hr : 0 < r) :
    (radiusWindow r hr (Real.pi / 2) zeroAngle : ℂ) = Complex.I * (r : ℂ) := by
  rw [radiusWindow_zero, Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.real_smul, mul_comm]

def phaseWindowPair (c d : ℝ) : AngleWindow × AngleWindow → Phase × Phase :=
  Prod.map (phaseWindow c) (phaseWindow d)

theorem isOpenEmbedding_phaseWindowPair (c d : ℝ) :
    IsOpenEmbedding (phaseWindowPair c d) :=
  (isOpenEmbedding_phaseWindow c).prodMap (isOpenEmbedding_phaseWindow d)

end Poincare4D.BoundaryPhaseCoordinates
