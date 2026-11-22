import H2FStatementsR3

noncomputable section
set_option autoImplicit false
open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.H2F

private def expScale : ℝ := Real.exp 1 - 1

private theorem expScale_pos : 0 < expScale := by
  unfold expScale
  exact sub_pos.mpr (by simp)

private def expHeight (t : ℝ) : ℝ := (Real.exp t - 1) / expScale
private def expHeightInv (t : ℝ) : ℝ := Real.log (expScale * t + 1)

private def expRange : Set ℝ := {t | 0 < expScale * t + 1}

private theorem expHeightInv_contDiffAt (t : ℝ) (hp : 0 < expScale * t + 1) :
    ContDiffAt ℝ ∞ expHeightInv t := by
  have hAff : ContDiffAt ℝ ∞ (fun x : ℝ => expScale * x + 1) t :=
    (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
  exact ((Real.contDiffAt_log).2 hp.ne').comp t hAff

private theorem expHeight_arg (t : ℝ) : expScale * expHeight t + 1 = Real.exp t := by
  unfold expHeight
  rw [mul_comm expScale,div_mul_cancel₀ _ expScale_pos.ne']
  ring

/-- Smooth increasing change of the R5.1 height scale. The image is open in
the real line, which is enough to reparameterize the level charts. -/
def expHeightMapR3 : OpenPartialHomeomorph ℝ ℝ where
  toPartialEquiv :=
    { toFun := expHeight
      invFun := expHeightInv
      source := univ
      target := expRange
      map_source' := fun t _ => by
        change 0 < expScale * expHeight t + 1
        rw [expHeight_arg]
        exact Real.exp_pos _
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun t _ => by
        change Real.log (expScale * expHeight t + 1) = t
        rw [expHeight_arg,Real.log_exp]
      right_inv' := fun t ht => by
        change (Real.exp (Real.log (expScale * t + 1)) - 1) / expScale = t
        rw [Real.exp_log ht]
        apply (div_eq_iff expScale_pos.ne').2
        ring }
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const ((continuous_const.mul continuous_id).add continuous_const)
  continuousOn_toFun := ((Real.continuous_exp.sub continuous_const).div_const _).continuousOn
  continuousOn_invFun := fun t ht =>
    (expHeightInv_contDiffAt t ht).continuousAt.continuousWithinAt

theorem expHeightMapR3_strict : StrictMono expHeightMapR3 := by
  intro a b hab
  change expHeight a < expHeight b
  unfold expHeight
  exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr hab) _) expScale_pos

theorem expHeightMapR3_zero : expHeightMapR3 0 = 0 := by
  change expHeight 0 = 0
  simp [expHeight]

theorem expHeightMapR3_one : expHeightMapR3 1 = 1 := by
  change expHeight 1 = 1
  exact div_self expScale_pos.ne'

theorem expHeightMapR3_smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ expHeightMapR3 :=
  ((Real.contDiff_exp.sub contDiff_const).div_const _).contMDiff

theorem expHeightMapR3_inv_smooth :
    ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ expHeightMapR3.symm expHeightMapR3.target := by
  intro t ht
  exact (expHeightInv_contDiffAt t ht).contMDiffAt.contMDiffWithinAt

theorem expHeightMapR3_deriv_surj (t : ℝ) :
    Surjective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) expHeightMapR3 t) := by
  have hd : HasDerivAt expHeight (Real.exp t / expScale) t :=
    ((Real.hasDerivAt_exp t).sub_const 1).div_const _
  change Surjective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) expHeight t)
  rw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv]
  intro y
  let a : ℝ := Real.exp t / expScale
  have ha : a ≠ 0 := (div_pos (Real.exp_pos _) expScale_pos).ne'
  refine ⟨(NormedSpace.fromTangentSpace t).symm
    ((NormedSpace.fromTangentSpace (expHeight t)) y / a),?_⟩
  change (NormedSpace.fromTangentSpace (expHeight t)).symm
    (((NormedSpace.fromTangentSpace (expHeight t)) y / a) * a) = y
  rw [div_mul_cancel₀ _ ha]
  exact (NormedSpace.fromTangentSpace _).symm_apply_apply _

theorem expHeightMapR3_half_ne : expHeightMapR3 (1/2) ≠ 1/2 := by
  change expHeight (1/2) ≠ 1/2
  intro h
  have hcase := (div_eq_iff expScale_pos.ne').mp h
  change Real.exp (1/2) - 1 = (1/2) * (Real.exp 1 - 1) at hcase
  have hs : Real.exp (1/2 : ℝ) * Real.exp (1/2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos : 0 < Real.exp (1/2 : ℝ) - 1 :=
    sub_pos.mpr (by simp)
  nlinarith [sq_pos_of_pos hpos]

end Poincare4D.H2F
