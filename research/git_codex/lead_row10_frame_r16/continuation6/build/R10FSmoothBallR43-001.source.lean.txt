import R10FChartShrinkR42

noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace Function
open scoped ContDiff Manifold

namespace Poincare4D.R10F.R43

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "I" => 𝓘(ℝ,E)
def unitOpen (E : Type*) [NormedAddCommGroup E] : Opens E :=
  ⟨ball (0 : E) 1,isOpen_ball⟩

private def radialIn (x : E) : E := (Real.sqrt (1 + ‖x‖^2))⁻¹ • x
private def radialOut (y : E) : E := (Real.sqrt (1 - ‖y‖^2))⁻¹ • y

private theorem radialIn_normSq (x : E) :
    ‖radialIn x‖^2 = ‖x‖^2 / (1 + ‖x‖^2) := by
  have hp : 0 < 1 + ‖x‖^2 := by positivity
  rw [radialIn,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.2 hp)),
    mul_pow, inv_pow,Real.sq_sqrt hp.le,div_eq_mul_inv,mul_comm]

private theorem radialOut_normSq {y : E} (hy : ‖y‖ < 1) :
    ‖radialOut y‖^2 = ‖y‖^2 / (1 - ‖y‖^2) := by
  have hp : 0 < 1 - ‖y‖^2 := by nlinarith [norm_nonneg y]
  rw [radialOut,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.2 hp)),
    mul_pow,inv_pow,Real.sq_sqrt hp.le,div_eq_mul_inv,mul_comm]

private theorem radialIn_mem (x : E) : radialIn x ∈ (unitOpen E : Set E) := by
  have hp : 0 < 1 + ‖x‖^2 := by positivity
  have hs : ‖radialIn x‖^2 < 1 := by
    rw [radialIn_normSq]
    exact (div_lt_one hp).2 (by linarith)
  change radialIn x ∈ ball (0 : E) 1
  exact mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg (radialIn x)])

private theorem radial_left (x : E) : radialOut (radialIn x) = x := by
  have hp : 0 < 1 + ‖x‖^2 := by positivity
  have hs : 1 - ‖radialIn x‖^2 = ((Real.sqrt (1 + ‖x‖^2))⁻¹)^2 := by
    rw [radialIn_normSq,inv_pow,Real.sq_sqrt hp.le]
    field_simp
    ring
  unfold radialOut
  rw [hs,Real.sqrt_sq (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  unfold radialIn
  rw [smul_smul,inv_inv,mul_inv_cancel₀ (Real.sqrt_pos.2 hp).ne',one_smul]

private theorem radial_right {y : E} (hy : ‖y‖ < 1) : radialIn (radialOut y) = y := by
  have hp : 0 < 1 - ‖y‖^2 := by nlinarith [norm_nonneg y]
  have hs : 1 + ‖radialOut y‖^2 = ((Real.sqrt (1 - ‖y‖^2))⁻¹)^2 := by
    rw [radialOut_normSq hy,inv_pow,Real.sq_sqrt hp.le]
    field_simp
    ring
  unfold radialIn
  rw [hs,Real.sqrt_sq (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  unfold radialOut
  rw [smul_smul,inv_inv,mul_inv_cancel₀ (Real.sqrt_pos.2 hp).ne',one_smul]

private theorem norm_squared_smooth : ContDiff ℝ ∞ (fun x : E => ‖x‖^2) := by
  simpa only [Function.comp_def,Prod.fst,Prod.snd,id_eq,real_inner_self_eq_norm_sq] using
    (contDiff_inner (𝕜 := ℝ) (E := E) (n := ∞)).comp
      (contDiff_id.prodMk contDiff_id)

private theorem radialIn_smooth : ContDiff ℝ ∞ (@radialIn E _ _) := by
  have h : ContDiffOn ℝ ∞ (fun x : E => 1 + ‖x‖^2) univ :=
    (contDiff_const.add norm_squared_smooth).contDiffOn
  have hs := h.sqrt (fun x _ => (show 0 < 1 + ‖x‖^2 by positivity).ne')
  apply contDiffOn_univ.mp
  exact (hs.inv (fun x _ => (Real.sqrt_pos.2 (by positivity : 0 < 1 + ‖x‖^2)).ne')).smul
    contDiffOn_id

private theorem radialOut_smooth :
    ContDiffOn ℝ ∞ (@radialOut E _ _) (unitOpen E : Set E) := by
  have h : ContDiffOn ℝ ∞ (fun x : E => 1 - ‖x‖^2) (unitOpen E : Set E) :=
    (contDiff_const.sub norm_squared_smooth).contDiffOn
  have hp (x : E) (hx : x ∈ (unitOpen E : Set E)) : 0 < 1 - ‖x‖^2 := by
    have hlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    nlinarith [norm_nonneg x]
  exact ((h.sqrt (fun x hx => (hp x hx).ne')).inv
    (fun x hx => (Real.sqrt_pos.2 (hp x hx)).ne')).smul contDiffOn_id

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

def smoothUnitBall : E ≃ₘ⟮I,I⟯ unitOpen E where
  toFun := fun x => ⟨radialIn x,radialIn_mem x⟩
  invFun := fun y => radialOut y.val
  left_inv := radial_left
  right_inv := fun y => Subtype.ext (radial_right (mem_ball_zero_iff.mp y.property))
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (unitOpen E) _).mp
    exact radialIn_smooth.contMDiff
  contMDiff_invFun :=
    radialOut_smooth.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun y => y.property)

end Poincare4D.R10F.R43
