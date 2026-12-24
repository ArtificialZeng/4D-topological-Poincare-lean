import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_01_OutsideT1DetourBudget4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_01_DetourBudgetAndClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_01`: 4D Smooth Exterior-Corridor Tube
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_01_SmoothExteriorTube4D`)

Builds the smooth 4D shifted-Clifford exterior coordinate chart `outCorCliffMap` and the
orthogonal 4D smooth thickened departure tube `outCorSeamTube4D` around `cdxUltra25_seamPath α t`:
1. `outCorCliffMap` & `outCorCliffMap_clear_4d`: extends `extra05E_04C1_meridianModel` to all
   `(θ, φ) ∈ S¹ × S¹` with exact norms `1 + (x ± y) / 64`, `cdxUltra25_radialSq = x^2 + y^2`,
   and uniform avoidance of `T₀` (full `b_B`/`b_A`), `T₁`, `v0ModelNeckAndSlab`, `M_A`, `M_B.core`,
   `v0ModelArchedCrescent` (and full `M_B.framing` when `-(13/16) < x + y`), inside `Metric.ball 0 2`.
2. `outCorSeamTube4D` & `outCorSeamTube4D_embedding`: smooth 4D regular embedding (`ContDiffOn ℝ ∞`,
   bijective `fderiv`, global `InjOn` on `swarmParTorusOpenDom`) orthogonally thickening
   `cdxUltra25_seamPath α t` by `(ε * s) • (sin α, cos α)` from `(-cos α, sin α)` to `(-1, 1/4)`.
3. `outCor_lift_clear_of_model_clear` & `outCorSeamTube4D_lift_clear`: lifts exterior model sets
   into `imgBall` with both control budgets (`cdx25p1_corner_chart_budget_v4`) and manifold clearances.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: 4D Twisted Shifted Clifford Exterior Map & Uniform Clearance -/

section ExteriorCliffordMap

/-- 4D twisted shifted Clifford exterior map extending `extra05E_04C1_meridianModel`
to arbitrary angular coordinates `(θ, φ)` and normal coordinates `(x, y)`. -/
def outCorCliffMap (θ φ : Euc 2) (x y : ℝ) : Euc4 :=
  swarmPsiShift (euc2ProdToEuc4 ((1 + (x + y) / 64) • (-θ), (1 + (x - y) / 64) • (-φ)))

lemma outCorCliffMap_at_anti (x y : ℝ) :
    outCorCliffMap torusAntiE0 torusAntiE0 x y =
      extra05E_04C1_meridianModel (WithLp.toLp 2 ![x, y]) := by
  have hneg : -torusAntiE0 = torusBaseE0 := by
    ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  unfold outCorCliffMap extra05E_04C1_meridianModel
  rw [hneg]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

lemma outCorCliffMap_eq_twist_torusThickMap {θ φ : Euc 2} {x y : ℝ}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hx : |x| < 2) (hy : |y| < 2) :
    outCorCliffMap θ φ x y =
      swarmPsiShift (a4CliffordTwist (torusThickMap θ φ (WithLp.toLp 2 ![x, y]))) := by
  unfold outCorCliffMap; rw [a4CliffordTwist_torusThickMap hθ hφ (by simpa using hx) (by simpa using hy)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

lemma outCorCliffMap_norms {θ φ : Euc 2} {x y : ℝ} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1)
    (h1 : 0 ≤ 1 + (x + y) / 64) (h2 : 0 ≤ 1 + (x - y) / 64) :
    ‖euc4FstCLM (outCorCliffMap θ φ x y)‖ = 1 + (x + y) / 64 ∧
    ‖euc4SndCLM (outCorCliffMap θ φ x y)‖ = 1 + (x - y) / 64 := by
  unfold outCorCliffMap; rw [(swarmPsiShift_norms _).1, (swarmPsiShift_norms _).2]
  exact ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg h1, norm_neg, hθ, mul_one],
         by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg h2, norm_neg, hφ, mul_one]⟩

lemma outCorCliffMap_radialSq {θ φ : Euc 2} {x y : ℝ} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1)
    (h1 : 0 ≤ 1 + (x + y) / 64) (h2 : 0 ≤ 1 + (x - y) / 64) :
    cdxUltra25_radialSq (outCorCliffMap θ φ x y) = x ^ 2 + y ^ 2 := by
  obtain ⟨hn1, hn2⟩ := outCorCliffMap_norms hθ hφ h1 h2
  unfold cdxUltra25_radialSq; rw [hn1, hn2]; ring

/-- Every point of `v0ModelExactNeck` satisfies `cdxUltra25_radialSq z ≤ 1`. -/
theorem outCor_exactNeck_radialSq_le_one {z : Euc4} (hz : z ∈ v0ModelExactNeck) :
    cdxUltra25_radialSq z ≤ 1 := by
  rcases hz with ⟨u, hu, rfl⟩
  have h := v0ModelExactNeck_fst_snd hu; have hr1 := swarmR1_bounds (u.1 2)
  unfold cdxUltra25_radialSq; rw [h.2.1, h.2.2.1]
  have h1 : (swarmR1 (u.1 2) - 1) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1.1, hr1.2]
  have h2 : ((1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2))) - 1) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
    nlinarith [h.2.2.2.1, h.2.2.2.2.1]
  nlinarith

/-- Every point of `v0ModelArchedCrescent` satisfies `cdxUltra25_radialSq z ≤ 1`. -/
theorem outCor_archedCrescent_radialSq_le_one {z : Euc4} (hz : z ∈ v0ModelArchedCrescent) :
    cdxUltra25_radialSq z ≤ 1 := by
  have hb := (v0ModelArchedCrescent_bounds hz).2.2.2.1; unfold cdxUltra25_radialSq; nlinarith

lemma outCor_outerSlab_fst_norm {z : Euc4} (hz : z ∈ v0ModelOuterSlab) :
    ‖euc4FstCLM z‖ = 63 / 64 := by
  rcases hz with ⟨p, hp, rfl⟩
  change ‖(euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 p))).1‖ = _; unfold swarmMeridianBExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hp.2, zero_div, Real.cos_zero, Real.sin_zero, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one]; norm_num

lemma outCor_meridianB_core_fst_norm {z : Euc4} (hz : z ∈ Set.range swarmModelMeridianB.core) :
    ‖euc4FstCLM z‖ = 63 / 64 := by
  rw [swarmModelMeridianB_core_range] at hz; change ‖(euc4ToEuc2Prod z).1‖ = _
  rw [hz.1]; unfold swarmMeridianNormalB; rw [norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one]; norm_num

lemma outCor_meridianB_framing_fst_norm_le {z : Euc4}
    (hz : z ∈ Set.range swarmModelMeridianB.framing) : ‖euc4FstCLM z‖ ≤ 1 - (13 / 16 : ℝ) / 64 := by
  rcases hz with ⟨p, rfl⟩
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  set t : ℝ := (p.2 : Euc 2) 1 / 8
  have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) hw1 2
  have hsin : |Real.sin t| ≤ 1 / 8 := Real.abs_sin_le_abs.trans hw1
  have hr1_nn : 0 ≤ 1 - (Real.cos t + Real.sin t) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one t)).2, (abs_le.mp (Real.abs_sin_le_one t)).2]
  change ‖(euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 p))).1‖ ≤ _; unfold swarmMeridianBExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  change ‖(1 - (Real.cos t + Real.sin t) / 64) • rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hr1_nn, norm_rotAngle2D, norm_torusBaseE0, mul_one]
  linarith [(abs_le.mp hsin).1]

/-- **Uniform 4D Exterior Clearance (`outCorCliffMap_clear_4d`)**:
On `1 < x^2 + y^2`, `-1 < x + y`, `x - y ≤ 0`, `|x|, |y| ≤ 8`, for EVERY `(θ, φ) ∈ S¹ × S¹`,
`outCorCliffMap θ φ x y` stays in `Metric.ball 0 2` and avoids `T₀`, `T₁`, `v0ModelNeckAndSlab`,
`M_A`, `M_B.core`, and `v0ModelArchedCrescent` (plus full `M_B.framing` when `-(13/16) < x + y`). -/
theorem outCorCliffMap_clear_4d (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {θ φ : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) {x y : ℝ} (hx : |x| ≤ 8) (hy : |y| ≤ 8)
    (hRadSq : 1 < x ^ 2 + y ^ 2) (hsum : -1 < x + y) (hdiff : x - y ≤ 0) :
    let z := outCorCliffMap θ φ x y
    z ∈ Metric.ball (0 : Euc4) 2 ∧ z ∉ swarmModelStage.toThickened.thickening ∧
    z ∉ swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ∧ z ∉ v0ModelNeckAndSlab ∧
    z ∉ Set.range swarmModelMeridianA.framing ∧ z ∉ Set.range swarmModelMeridianB.core ∧
    z ∉ v0ModelArchedCrescent ∧
    (-(13 / 16 : ℝ) < x + y → z ∉ Set.range swarmModelMeridianB.framing) := by
  intro z; have hxb := abs_le.mp hx; have hyb := abs_le.mp hy
  have h1_nn : 0 ≤ 1 + (x + y) / 64 := by linarith
  have h2_nn : 0 ≤ 1 + (x - y) / 64 := by linarith
  have hns := outCorCliffMap_norms hθ hφ h1_nn h2_nn
  change ‖euc4FstCLM z‖ = 1 + (x + y) / 64 ∧ ‖euc4SndCLM z‖ = 1 + (x - y) / 64 at hns
  have hRad : 1 < cdxUltra25_radialSq z := by rw [outCorCliffMap_radialSq hθ hφ h1_nn h2_nn]; exact hRadSq
  refine ⟨?_, fun h => (not_le_of_gt hRad) (cdxUltra25_originalTorus_radialSq h),
    fun h => (not_le_of_gt hRad) (cdxUltra25_parTorus_radialSq sgn hα hρ0 hρ h), ?_, ?_,
    fun hB => by linarith [outCor_meridianB_core_fst_norm hB, hns.1],
    fun h => (not_le_of_gt hRad) (outCor_archedCrescent_radialSq_le_one h),
    fun h13 hBf => by linarith [outCor_meridianB_framing_fst_norm_le hBf, hns.1]⟩
  · rw [mem_ball_zero_iff]; have hn := v0_euc4_norm_sq_split z; rw [hns.1, hns.2] at hn; nlinarith [norm_nonneg z]
  · rintro (hN | hS)
    · exact (not_le_of_gt hRad) (outCor_exactNeck_radialSq_le_one hN)
    · linarith [outCor_outerSlab_fst_norm hS, hns.1]
  · rintro ⟨p, hp⟩; have h := swarmModelMeridianA_snd_norm_gt_one p; rw [hp] at h
    change 1 < ‖euc4SndCLM z‖ at h; linarith [hns.2]

/-- Reusable embedding criterion for `swarmPsiShift ∘ f` with a `C^∞` left-inverse `g` on `a4TorusAnnulusDom`. -/
lemma outCor_embedding_of_raw_leftInv {f g : Euc4 → Euc4}
    (hmaps : Set.MapsTo f swarmParTorusOpenDom a4TorusAnnulusDom)
    (hf : ContDiffOn ℝ ∞ f swarmParTorusOpenDom) (hg : ContDiffOn ℝ ∞ g a4TorusAnnulusDom)
    (hinv : ∀ z ∈ swarmParTorusOpenDom, g (f z) = z) :
    ContDiffOn ℝ ∞ (swarmPsiShift ∘ f) swarmParTorusOpenDom ∧
    (∀ z ∈ swarmParTorusOpenDom, Function.Bijective (fderiv ℝ (swarmPsiShift ∘ f) z)) ∧
    Set.InjOn (swarmPsiShift ∘ f) swarmParTorusOpenDom := by
  refine ⟨swarmPsiShift_smooth.comp hf hmaps, fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ hEq => ?_⟩
  · have hd_f : DifferentiableAt ℝ f z := (hf.contDiffAt (isOpen_swarmParTorusOpenDom.mem_nhds hz)).differentiableAt (by simp)
    have hd_g : DifferentiableAt ℝ g (f z) := (hg.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds (hmaps hz))).differentiableAt (by simp)
    have hev : (g ∘ f) =ᶠ[𝓝 z] id := by filter_upwards [isOpen_swarmParTorusOpenDom.mem_nhds hz] with w hw; exact hinv w hw
    have hcomp : (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hd_g hd_f, hev.fderiv_eq, fderiv_id]
    have hf_inj : Function.Injective (fderiv ℝ f z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb; rw [← ha, hab, hb]
    have hd_psi : DifferentiableAt ℝ swarmPsiShift (f z) :=
      (swarmPsiShift_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds (hmaps hz))).differentiableAt (by simp)
    rw [fderiv_comp z hd_psi hd_f]
    exact (swarmPsiShift_bijective_fderiv (hmaps hz)).comp
      ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hf_inj⟩
  · have hraw := swarmPsiShift_injOn (hmaps hz₁) (hmaps hz₂) hEq; rw [← hinv z₁ hz₁, hraw, hinv z₂ hz₂]

end ExteriorCliffordMap

/-! ## Section 2: Smooth 4D Embedded Orthogonal Seam-Departure Tube (`outCorSeamTube4D`) -/

section SmoothSeamTube4D

/-- Determinant factor `1 - cos α - (1/4) sin α` of the orthogonal thickening of
`cdxUltra25_seamPath α t`. Strictly negative for `0 < α ≤ 1 / 16`. -/
def outCorSeamDet (α : ℝ) : ℝ :=
  1 - Real.cos α - (1 / 4 : ℝ) * Real.sin α

/-- Elementary linear lower bound `(3 / 4) * α ≤ Real.sin α` for `0 ≤ α ≤ 1 / 8`. -/
lemma outCor_sin_ge_three_quarters {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 8) :
    (3 / 4 : ℝ) * α ≤ Real.sin α := by
  let f : ℝ → ℝ := fun t => Real.sin t - (3 / 4 : ℝ) * t
  have hmono : MonotoneOn f (Icc 0 (1 / 8)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 8))
      (Real.continuous_sin.sub (continuous_const.mul continuous_id)).continuousOn
      (fun t _ => ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have hd : HasDerivAt f (Real.cos t - (3 / 4 : ℝ) * 1) t :=
      (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).const_mul (3 / 4 : ℝ))
    rw [hd.deriv]; rw [interior_Icc] at ht
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := t), ht.1, ht.2]
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hα0, hα⟩ hα0
  simp only [f, Real.sin_zero, mul_zero, sub_zero] at h0; linarith

lemma outCorSeamDet_neg {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16) :
    outCorSeamDet α ≤ -(1 / 8 : ℝ) * α ∧ outCorSeamDet α < 0 := by
  have hcos : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
  have hsin : (3 / 4 : ℝ) * α ≤ Real.sin α := outCor_sin_ge_three_quarters hα0.le (by linarith)
  unfold outCorSeamDet; constructor <;> nlinarith

/-- Orthogonal 2D affine thickening of `cdxUltra25_seamPath α t`:
`w = (t, s) ↦ cdxUltra25_seamPath α t + (ε * s) • (sin α, cos α)`. -/
def outCorSeamAffine (α ε : ℝ) (w : Euc 2) : Euc 2 :=
  WithLp.toLp 2
    ![-((1 - w 0) * Real.cos α + w 0) + (ε * w 1) * Real.sin α,
      (1 - w 0) * Real.sin α + w 0 / 4 + (ε * w 1) * Real.cos α]

/-- Exact 2D affine inverse of `outCorSeamAffine α ε`. -/
def outCorSeamAffineInv (α ε : ℝ) (p : Euc 2) : Euc 2 :=
  let dx := p 0 + Real.cos α; let dy := p 1 - Real.sin α; let D := outCorSeamDet α
  WithLp.toLp 2
    ![(Real.cos α * dx - Real.sin α * dy) / D,
      (-((1 / 4 : ℝ) - Real.sin α) * dx + (Real.cos α - 1) * dy) / (ε * D)]

lemma outCorSeamAffine_zero_s (α ε t : ℝ) :
    outCorSeamAffine α ε (WithLp.toLp 2 ![t, 0]) = cdxUltra25_seamPath α t := by
  ext i; fin_cases i <;> simp [outCorSeamAffine, cdxUltra25_seamPath]

lemma outCorSeamAffine_leftInv {α ε : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hε0 : 0 < ε)
    (w : Euc 2) : outCorSeamAffineInv α ε (outCorSeamAffine α ε w) = w := by
  have hD : outCorSeamDet α ≠ 0 := (outCorSeamDet_neg hα0 hα).2.ne
  have hεD : ε * outCorSeamDet α ≠ 0 := mul_ne_zero hε0.ne' hD
  have hcs := Real.cos_sq_add_sin_sq α
  ext i; fin_cases i
  · change (Real.cos α * (-((1 - w 0) * Real.cos α + w 0) + ε * w 1 * Real.sin α + Real.cos α) -
      Real.sin α * ((1 - w 0) * Real.sin α + w 0 / 4 + ε * w 1 * Real.cos α - Real.sin α)) /
      outCorSeamDet α = w 0
    have hnum : Real.cos α * (-((1 - w 0) * Real.cos α + w 0) + ε * w 1 * Real.sin α + Real.cos α) -
        Real.sin α * ((1 - w 0) * Real.sin α + w 0 / 4 + ε * w 1 * Real.cos α - Real.sin α) =
        outCorSeamDet α * w 0 := by unfold outCorSeamDet; linear_combination w 0 * hcs
    rw [hnum, mul_div_cancel_left₀ _ hD]
  · change (-((1 / 4 : ℝ) - Real.sin α) * (-((1 - w 0) * Real.cos α + w 0) + ε * w 1 * Real.sin α + Real.cos α) +
      (Real.cos α - 1) * ((1 - w 0) * Real.sin α + w 0 / 4 + ε * w 1 * Real.cos α - Real.sin α)) /
      (ε * outCorSeamDet α) = w 1
    have hnum : -((1 / 4 : ℝ) - Real.sin α) * (-((1 - w 0) * Real.cos α + w 0) + ε * w 1 * Real.sin α + Real.cos α) +
        (Real.cos α - 1) * ((1 - w 0) * Real.sin α + w 0 / 4 + ε * w 1 * Real.cos α - Real.sin α) =
        (ε * outCorSeamDet α) * w 1 := by unfold outCorSeamDet; linear_combination (ε * w 1) * hcs
    rw [hnum, mul_div_cancel_left₀ _ hεD]

lemma contDiff_outCorSeamAffine (α ε : ℝ) : ContDiff ℝ ∞ (outCorSeamAffine α ε) := by
  have hp0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact ((((contDiff_const.sub hp0).mul contDiff_const).add hp0).neg).add
      ((contDiff_const.mul hp1).mul contDiff_const)
  · exact (((contDiff_const.sub hp0).mul contDiff_const).add (hp0.div_const 4)).add
      ((contDiff_const.mul hp1).mul contDiff_const)

lemma contDiff_outCorSeamAffineInv (α ε : ℝ) : ContDiff ℝ ∞ (outCorSeamAffineInv α ε) := by
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hdx : ContDiff ℝ ∞ (fun p : Euc 2 => p 0 + Real.cos α) := hp0.add contDiff_const
  have hdy : ContDiff ℝ ∞ (fun p : Euc 2 => p 1 - Real.sin α) := hp1.sub contDiff_const
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact ((contDiff_const.mul hdx).sub (contDiff_const.mul hdy)).div_const _
  · exact ((contDiff_const.mul hdx).add (contDiff_const.mul hdy)).div_const _

/-- Exact bounds on `outCorSeamAffine α ε w` across `w ∈ [0, 1] × [-1, 1]`. -/
lemma outCorSeamAffine_bounds {α ε : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16)
    (hε0 : 0 < ε) (hε : ε ≤ α / 8) {w : Euc 2}
    (ht0 : 0 ≤ w 0) (ht1 : w 0 ≤ 1) (hs : |w 1| ≤ 1) :
    let p := outCorSeamAffine α ε w
    |p 0| ≤ 8 ∧ |p 1| ≤ 8 ∧ -1 < p 0 + p 1 ∧ p 0 - p 1 ≤ 0 ∧
    (w ≠ 0 → 1 < p 0 ^ 2 + p 1 ^ 2) ∧
    (w 0 = 1 → Real.sin (1 / 8) < p 1 ∧ -(13 / 16 : ℝ) < p 0 + p 1) := by
  intro p
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  have hcos_ge : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
  have hcos_pos : 0 < Real.cos α := by nlinarith
  have hsin_ge : (3 / 4 : ℝ) * α ≤ Real.sin α := outCor_sin_ge_three_quarters hα0.le (by linarith)
  have hsin_le : Real.sin α ≤ α := Real.sin_le hα0.le
  have hsin_pos : 0 < Real.sin α := by linarith
  have hεw1 : |ε * w 1| ≤ α / 8 := by rw [abs_mul, abs_of_pos hε0]; nlinarith
  have hεs' := abs_le.mp (show |ε * w 1 * Real.sin α| ≤ α / 8 by
    rw [abs_mul, abs_of_pos hsin_pos]; nlinarith [abs_nonneg (ε * w 1)])
  have hεc' := abs_le.mp (show |ε * w 1 * Real.cos α| ≤ α / 8 by
    rw [abs_mul, abs_of_pos hcos_pos]; nlinarith [abs_nonneg (ε * w 1)])
  have hp0 : p 0 = -((1 - w 0) * Real.cos α + w 0) + ε * w 1 * Real.sin α := rfl
  have hp1 : p 1 = (1 - w 0) * Real.sin α + w 0 / 4 + ε * w 1 * Real.cos α := rfl
  have hcs := Real.cos_sq_add_sin_sq α
  have hD_neg := (outCorSeamDet_neg hα0 hα).2
  refine ⟨by rw [hp0, abs_le]; constructor <;> nlinarith,
    by rw [hp1, abs_le]; constructor <;> nlinarith, ?_,
    by rw [hp0, hp1]; nlinarith, ?_, ?_⟩
  · rw [hp0, hp1]
    have h1 : (3 / 4 : ℝ) * α ≤ -Real.cos α + Real.sin α + 1 := by nlinarith
    have hbase : (3 / 4 : ℝ) * α ≤
        -((1 - w 0) * Real.cos α + w 0) + ((1 - w 0) * Real.sin α + w 0 / 4) + 1 := by nlinarith
    linarith
  · intro hwne
    let dx := (Real.cos α - 1) * w 0 + ε * Real.sin α * w 1
    let dy := ((1 / 4 : ℝ) - Real.sin α) * w 0 + ε * Real.cos α * w 1
    have hsq : p 0 ^ 2 + p 1 ^ 2 = 1 + 2 * w 0 * (-outCorSeamDet α) + (dx ^ 2 + dy ^ 2) := by
      rw [hp0, hp1]; unfold outCorSeamDet; dsimp only [dx, dy]
      linear_combination (1 - 2 * w 0) * hcs
    rw [hsq]
    rcases lt_or_eq_of_le ht0 with htpos | htzero
    · nlinarith [sq_nonneg dx, sq_nonneg dy]
    · have hw1_ne : w 1 ≠ 0 := fun h1 => hwne (by ext i; fin_cases i <;> [exact htzero.symm; exact h1])
      have hdxdy : dx ^ 2 + dy ^ 2 = (ε * w 1) ^ 2 := by
        dsimp only [dx, dy]; rw [← htzero]; linear_combination (ε * w 1) ^ 2 * hcs
      rw [← htzero, hdxdy]; linarith [sq_pos_of_ne_zero (mul_ne_zero hε0.ne' hw1_ne)]
  · intro hw1
    have hsin8 : Real.sin (1 / 8 : ℝ) ≤ 1 / 8 := Real.sin_le (by norm_num)
    rw [hp0, hp1, hw1]; constructor <;> linarith

private lemma outCorSeamAffine_abs_lt_four {α ε : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16)
    (hε0 : 0 < ε) (hε : ε ≤ α / 8) {w : Euc 2} (hw0 : |w 0| < 5 / 4) (hw1 : |w 1| < 5 / 4) :
    |(outCorSeamAffine α ε w) 0| < 4 ∧ |(outCorSeamAffine α ε w) 1| < 4 := by
  have hcos_le := Real.cos_le_one α; have hcos_ge : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
  have hcos_pos : 0 < Real.cos α := by nlinarith
  have hsin_le := Real.sin_le hα0.le
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.pi_gt_three])
  have hεw1 : |ε * w 1| < 1 / 4 := by rw [abs_mul, abs_of_pos hε0]; nlinarith [abs_nonneg (w 1)]
  have hs := abs_lt.mp (show |ε * w 1 * Real.sin α| < 1 / 4 by rw [abs_mul, abs_of_nonneg hsin_nn]; nlinarith [abs_nonneg (ε * w 1)])
  have hc := abs_lt.mp (show |ε * w 1 * Real.cos α| < 1 / 4 by rw [abs_mul, abs_of_pos hcos_pos]; nlinarith [abs_nonneg (ε * w 1)])
  have h0 := abs_lt.mp hw0
  exact ⟨by change |-((1 - w 0) * Real.cos α + w 0) + ε * w 1 * Real.sin α| < 4; rw [abs_lt]; constructor <;> nlinarith,
         by change |(1 - w 0) * Real.sin α + w 0 / 4 + ε * w 1 * Real.cos α| < 4; rw [abs_lt]; constructor <;> nlinarith⟩

/-- Raw (pre-`swarmPsiShift`) 4D smooth seam-departure tube and its `C^∞` left-inverse. -/
def outCorSeamTubeRaw4D (α ε : ℝ) (z : Euc4) : Euc4 :=
  let p := outCorSeamAffine α ε (torusThickInvV z)
  euc2ProdToEuc4 ((1 + (p 0 + p 1) / 64) • (-torusThickInvTheta z), (1 + (p 0 - p 1) / 64) • (-torusThickInvPhi z))

def outCorSeamTubeRawInv4D (α ε : ℝ) (y : Euc4) : Euc4 :=
  let n1 := ‖euc4FstCLM y‖; let n2 := ‖euc4SndCLM y‖
  let p : Euc 2 := WithLp.toLp 2 ![32 * (n1 + n2 - 2), 32 * (n1 - n2)]
  torusThickMap (-(n1⁻¹ • euc4FstCLM y)) (-(n2⁻¹ • euc4SndCLM y)) (outCorSeamAffineInv α ε p)

/-- **Smooth 4D Embedded Seam-Departure Tube (`outCorSeamTube4D`)**. -/
def outCorSeamTube4D (α ε : ℝ) (z : Euc4) : Euc4 := swarmPsiShift (outCorSeamTubeRaw4D α ε z)

lemma outCorSeamTube4D_on_thick (α ε : ℝ) {θ φ w : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw0 : |w 0| < 2) (hw1 : |w 1| < 2) :
    outCorSeamTube4D α ε (torusThickMap θ φ w) =
      outCorCliffMap θ φ ((outCorSeamAffine α ε w) 0) ((outCorSeamAffine α ε w) 1) := by
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ hw0 hw1
  unfold outCorSeamTube4D outCorSeamTubeRaw4D outCorCliffMap; rw [h1, h2, h3]

private lemma outCorSeamTubeRaw4D_mem_a4Dom {α ε : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16)
    (hε0 : 0 < ε) (hε : ε ≤ α / 8) {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    outCorSeamTubeRaw4D α ε z ∈ a4TorusAnnulusDom := by
  obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hz.1
  obtain ⟨hp0, hp1⟩ := outCorSeamAffine_abs_lt_four hα0 hα hε0 hε hz.2.1 hz.2.2
  have hp0' := abs_lt.mp hp0; have hp1' := abs_lt.mp hp1; set p := outCorSeamAffine α ε (torusThickInvV z)
  have hn1 : ‖euc4FstCLM (outCorSeamTubeRaw4D α ε z)‖ = 1 + (p 0 + p 1) / 64 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith), norm_neg, hθ1, mul_one]
  have hn2 : ‖euc4SndCLM (outCorSeamTubeRaw4D α ε z)‖ = 1 + (p 0 - p 1) / 64 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith), norm_neg, hφ1, mul_one]
  exact ⟨by rw [hn1]; linarith, by rw [hn1]; linarith, by rw [hn2]; linarith, by rw [hn2]; linarith⟩

private lemma outCorSeamTubeRaw4D_leftInv {α ε : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16)
    (hε0 : 0 < ε) (hε : ε ≤ α / 8) {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    outCorSeamTubeRawInv4D α ε (outCorSeamTubeRaw4D α ε z) = z := by
  obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hz.1
  obtain ⟨hp0, hp1⟩ := outCorSeamAffine_abs_lt_four hα0 hα hε0 hε hz.2.1 hz.2.2
  set p := outCorSeamAffine α ε (torusThickInvV z)
  have hf : euc4FstCLM (outCorSeamTubeRaw4D α ε z) = (1 + (p 0 + p 1) / 64) • (-torusThickInvTheta z) := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hs : euc4SndCLM (outCorSeamTubeRaw4D α ε z) = (1 + (p 0 - p 1) / 64) • (-torusThickInvPhi z) := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hr1_pos : 0 < 1 + (p 0 + p 1) / 64 := by linarith [(abs_lt.mp hp0).1, (abs_lt.mp hp1).1]
  have hr2_pos : 0 < 1 + (p 0 - p 1) / 64 := by linarith [(abs_lt.mp hp0).1, (abs_lt.mp hp1).2]
  have hn1 : ‖euc4FstCLM (outCorSeamTubeRaw4D α ε z)‖ = 1 + (p 0 + p 1) / 64 := by
    rw [hf, norm_smul, Real.norm_of_nonneg hr1_pos.le, norm_neg, hθ1, mul_one]
  have hn2 : ‖euc4SndCLM (outCorSeamTubeRaw4D α ε z)‖ = 1 + (p 0 - p 1) / 64 := by
    rw [hs, norm_smul, Real.norm_of_nonneg hr2_pos.le, norm_neg, hφ1, mul_one]
  unfold outCorSeamTubeRawInv4D; dsimp only
  rw [hn1, hn2, hf, hs, smul_smul, smul_smul, inv_mul_cancel₀ hr1_pos.ne', inv_mul_cancel₀ hr2_pos.ne',
    one_smul, one_smul, neg_neg, neg_neg]
  have hp_eq : (WithLp.toLp 2 ![32 * (1 + (p 0 + p 1) / 64 + (1 + (p 0 - p 1) / 64) - 2),
      32 * (1 + (p 0 + p 1) / 64 - (1 + (p 0 - p 1) / 64))] : Euc 2) = p := by ext i; fin_cases i <;> simp <;> ring
  rw [hp_eq, outCorSeamAffine_leftInv hα0 hα hε0]; exact torusThickMap_torusThickInv hz.1

private lemma contDiffOn_outCorSeamTubeRaw4D (α ε : ℝ) :
    ContDiffOn ℝ ∞ (outCorSeamTubeRaw4D α ε) swarmParTorusOpenDom := by
  have hinv := contDiffOn_torusThickInv.mono (inter_subset_left : swarmParTorusOpenDom ⊆ torusThickOpenDom)
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta swarmParTorusOpenDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi swarmParTorusOpenDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hp : ContDiffOn ℝ ∞ (fun z => outCorSeamAffine α ε (torusThickInvV z)) swarmParTorusOpenDom :=
    (contDiff_outCorSeamAffine α ε).comp_contDiffOn ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv)
  have hp0 : ContDiffOn ℝ ∞ (fun z => (outCorSeamAffine α ε (torusThickInvV z)) 0) swarmParTorusOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hp
  have hp1 : ContDiffOn ℝ ∞ (fun z => (outCorSeamAffine α ε (torusThickInvV z)) 1) swarmParTorusOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hp
  have hr1 : ContDiffOn ℝ ∞ (fun z => (1 : ℝ) + ((outCorSeamAffine α ε (torusThickInvV z)) 0 +
      (outCorSeamAffine α ε (torusThickInvV z)) 1) / 64) swarmParTorusOpenDom :=
    contDiffOn_const.add ((hp0.add hp1).div_const 64)
  have hr2 : ContDiffOn ℝ ∞ (fun z => (1 : ℝ) + ((outCorSeamAffine α ε (torusThickInvV z)) 0 -
      (outCorSeamAffine α ε (torusThickInvV z)) 1) / 64) swarmParTorusOpenDom :=
    contDiffOn_const.add ((hp0.sub hp1).div_const 64)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn ((hr1.smul hθ.neg).prodMk (hr2.smul hφ.neg))

private lemma contDiffOn_outCorSeamTubeRawInv4D (α ε : ℝ) :
    ContDiffOn ℝ ∞ (outCorSeamTubeRawInv4D α ε) a4TorusAnnulusDom := by
  have hn1 : ContDiffOn ℝ ∞ (fun y : Euc4 => ‖euc4FstCLM y‖) a4TorusAnnulusDom := fun y hy =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith [hy.1]))).comp y euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hn2 : ContDiffOn ℝ ∞ (fun y : Euc4 => ‖euc4SndCLM y‖) a4TorusAnnulusDom := fun y hy =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith [hy.2.2.1]))).comp y euc4SndCLM.contDiff.contDiffAt).contDiffWithinAt
  have hθ : ContDiffOn ℝ ∞ (fun y : Euc4 => -(‖euc4FstCLM y‖⁻¹ • euc4FstCLM y)) a4TorusAnnulusDom :=
    ((hn1.inv fun y hy => (by linarith [hy.1] : (0 : ℝ) < ‖euc4FstCLM y‖).ne').smul euc4FstCLM.contDiff.contDiffOn).neg
  have hφ : ContDiffOn ℝ ∞ (fun y : Euc4 => -(‖euc4SndCLM y‖⁻¹ • euc4SndCLM y)) a4TorusAnnulusDom :=
    ((hn2.inv fun y hy => (by linarith [hy.2.2.1] : (0 : ℝ) < ‖euc4SndCLM y‖).ne').smul euc4SndCLM.contDiff.contDiffOn).neg
  have hp : ContDiffOn ℝ ∞ (fun y : Euc4 => (WithLp.toLp 2 ![32 * (‖euc4FstCLM y‖ + ‖euc4SndCLM y‖ - 2),
      32 * (‖euc4FstCLM y‖ - ‖euc4SndCLM y‖)] : Euc 2)) a4TorusAnnulusDom := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiffOn_const.mul ((hn1.add hn2).sub contDiffOn_const)
    · exact contDiffOn_const.mul (hn1.sub hn2)
  have hw := (contDiff_outCorSeamAffineInv α ε).comp_contDiffOn hp
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (((contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hw))).smul hθ).prodMk
     ((contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hw))).smul hφ))

/-- **Smooth 4D Embedding Theorem for `outCorSeamTube4D`**:
`C^∞`, bijective `fderiv`, and globally `InjOn` on `swarmParTorusOpenDom`. -/
theorem outCorSeamTube4D_embedding {α ε : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16)
    (hε0 : 0 < ε) (hε : ε ≤ α / 8) :
    ContDiffOn ℝ ∞ (outCorSeamTube4D α ε) swarmParTorusOpenDom ∧
    (∀ z ∈ swarmParTorusOpenDom, Function.Bijective (fderiv ℝ (outCorSeamTube4D α ε) z)) ∧
    Set.InjOn (outCorSeamTube4D α ε) swarmParTorusOpenDom :=
  outCor_embedding_of_raw_leftInv
    (fun _ hz => outCorSeamTubeRaw4D_mem_a4Dom hα0 hα hε0 hε hz)
    (contDiffOn_outCorSeamTubeRaw4D α ε) (contDiffOn_outCorSeamTubeRawInv4D α ε)
    (fun _ hz => outCorSeamTubeRaw4D_leftInv hα0 hα hε0 hε hz)

/-- Open 4D tube domain `[0, 1] × [-1, 1] \ {(0, 0)}` over all `(θ, φ) ∈ S¹ × S¹`. -/
def outCorTubeOpenBodyDom : Set Euc4 :=
  {z : Euc4 | ∃ (θ φ w : Euc 2), ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧
    0 ≤ w 0 ∧ w 0 ≤ 1 ∧ |w 1| ≤ 1 ∧ w ≠ 0 ∧ z = torusThickMap θ φ w}

/-- Every point of the open 4D tube body `outCorSeamTube4D α ε '' outCorTubeOpenBodyDom`
stays in `Metric.ball 0 2` and avoids `T₀`, `T₁`, `v0ModelNeckAndSlab`, `M_A`, `M_B.core`,
and `v0ModelArchedCrescent`. -/
theorem outCorSeamTube4D_openBody_clear (sgn : Bool) {α ρ ε : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hε0 : 0 < ε) (hε : ε ≤ α / 8)
    {z : Euc4} (hz : z ∈ outCorSeamTube4D α ε '' outCorTubeOpenBodyDom) :
    z ∈ Metric.ball (0 : Euc4) 2 ∧ z ∉ swarmModelStage.toThickened.thickening ∧
    z ∉ swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ∧ z ∉ v0ModelNeckAndSlab ∧
    z ∉ Set.range swarmModelMeridianA.framing ∧ z ∉ Set.range swarmModelMeridianB.core ∧
    z ∉ v0ModelArchedCrescent := by
  rcases hz with ⟨_, ⟨θ, φ, w, hθ, hφ, ht0, ht1, hs, hwne, rfl⟩, rfl⟩
  have hw0 : |w 0| < 2 := by rw [abs_of_nonneg ht0]; linarith
  rw [outCorSeamTube4D_on_thick α ε hθ hφ hw0 (hs.trans_lt (by norm_num))]
  have hb := outCorSeamAffine_bounds hα0 hα hε0 hε ht0 ht1 hs
  have hcl := outCorCliffMap_clear_4d sgn (by rw [abs_of_pos hα0]; exact hα) hρ0 hρ
    hθ hφ hb.1 hb.2.1 (hb.2.2.2.2.1 hwne) hb.2.2.1 hb.2.2.2.1
  exact ⟨hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2.1, hcl.2.2.2.2.1, hcl.2.2.2.2.2.1, hcl.2.2.2.2.2.2.1⟩

end SmoothSeamTube4D

/-! ## Section 3: Lifted 4D Exterior Tube Clearance & Corner-Chart Control Budget -/

section LiftedTube

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Generic corner-chart lifting theorem: any model set `S ⊆ Metric.ball 0 2` avoiding
`T₀`, `T₁`, `v0ModelNeckAndSlab`, and `v0ModelArchedCrescent` lifts into `imgBall` with
both strict control budgets (`cdx25p1_corner_chart_budget_v4`) and full manifold clearances
across ALL corner labels `n`. -/
theorem outCor_lift_clear_of_model_clear
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) {S : Set Euc4}
    (hS : ∀ z ∈ S, z ∈ Metric.ball (0 : Euc4) 2 ∧
      z ∉ swarmModelStage.toThickened.thickening ∧
      z ∉ swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ∧
      z ∉ v0ModelNeckAndSlab ∧ z ∉ v0ModelArchedCrescent) :
    let A := (Qv.Q.cornerChart m).chart.scaledEmbed '' S
    A ⊆ (Qv.Q.cornerChart m).chart.imgBall ∧ HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) A ∧
    HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) A ∧
    (∀ n, Disjoint A (Qv.Q.transverseSurface n).body.thickening) ∧
    (∀ n, Disjoint A (Set.range (preparedCapBoundary (Qv.Q.transverseSurface n) (extra05_capBIdx Qv n)).map)) ∧
    Disjoint A ((SwarmV5.swarmLiftParTorus Qv hLift m sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D) ∧
    (∀ n, Disjoint A (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv n)) ∧
    Disjoint A ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) := by
  intro A
  let C := (Qv.Q.cornerChart m).chart
  have hB4 {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2) : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz)
  have hA_sub : A ⊆ C.imgBall := by
    rintro _ ⟨z, hz, rfl⟩
    exact C.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨z, hB4 (hS z hz).1, rfl⟩
  have hBud := cdx25p1_corner_chart_budget_v4 Qv m hA_sub
  have hDisjOrig : ∀ n, Disjoint A (Qv.Q.transverseSurface n).body.thickening := fun n => by
    rw [hLift.body_thickening_eq n, Set.disjoint_left]; rintro x hx ⟨w, hw, hweq⟩
    by_cases hnm : n = m
    · subst n; rcases hx with ⟨z, hz, rfl⟩
      exact (hS z hz).2.1 ((C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        (hB4 (swarmModelStage_thickening_subset_ball2 hw)) (hB4 (hS z hz).1) hweq) ▸ hw)
    · exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hnm)) (hA_sub hx)
        ((Qv.Q.cornerChart n).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart n).scale_four.le
          ⟨w, hB4 (swarmModelStage_thickening_subset_ball2 hw), hweq⟩)
  refine ⟨hA_sub, hBud.1, hBud.2, hDisjOrig,
    fun n => (hDisjOrig n).mono_right ((Qv.Q.transverseSurface n).body.basisB_subset _), ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hweq⟩
    exact (hS z hz).2.2.1 ⟨w, hw, C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      (hB4 (swarmParTorusMap_mem_ball2 sgn hα hρ0 hρ hw)) (hB4 (hS z hz).1) hweq⟩
  · intro n; rw [Set.disjoint_left]; rintro x hx hns
    have ⟨w, hw, hweq⟩ : ∃ w ∈ v0ModelNeckAndSlab, (Qv.Q.cornerChart n).chart.scaledEmbed w = x := by
      rcases hns with ⟨u, hu, heq⟩ | ⟨w, hw, heq⟩
      · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, heq⟩
      · exact ⟨w, Or.inr hw, heq⟩
    by_cases hnm : n = m
    · subst n; rcases hx with ⟨z, hz, rfl⟩
      exact (hS z hz).2.2.2.1 ((C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        (hB4 (v0ModelNeckAndSlab_subset_ball2 hw)) (hB4 (hS z hz).1) hweq) ▸ hw)
    · exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hnm)) (hA_sub hx)
        ((Qv.Q.cornerChart n).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart n).scale_four.le
          ⟨w, hB4 (v0ModelNeckAndSlab_subset_ball2 hw), hweq⟩)
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hweq⟩
    exact (hS z hz).2.2.2.2 ((C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      (hB4 (v0ModelArchedCrescent_bounds hw).2.2.2.2.2.1) (hB4 (hS z hz).1) hweq) ▸ hw)

/-- Lifted 4D smooth exterior seam-departure tube clearance and dual control budgets. -/
theorem outCorSeamTube4D_lift_clear
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m : Qv.Q.S.κ) (sgn : Bool) {α ρ ε : ℝ}
    (hα0 : 0 < α) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hε0 : 0 < ε) (hε : ε ≤ α / 8) :
    let A := (Qv.Q.cornerChart m).chart.scaledEmbed '' (outCorSeamTube4D α ε '' outCorTubeOpenBodyDom)
    A ⊆ (Qv.Q.cornerChart m).chart.imgBall ∧
    HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) A ∧
    HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) A ∧
    (∀ n, Disjoint A (Qv.Q.transverseSurface n).body.thickening) ∧
    (∀ n, Disjoint A (Set.range (preparedCapBoundary (Qv.Q.transverseSurface n) (extra05_capBIdx Qv n)).map)) ∧
    Disjoint A ((SwarmV5.swarmLiftParTorus Qv hLift m sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D) ∧
    (∀ n, Disjoint A (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv n)) ∧
    Disjoint A ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) :=
  outCor_lift_clear_of_model_clear Qv hLift hCorner_pw m sgn hα hρ0 hρ fun _ hz =>
    let h := outCorSeamTube4D_openBody_clear sgn hα0 (abs_le.mp hα).2 hρ0 hρ hε0 hε hz
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

end LiftedTube

#print axioms outCorCliffMap_at_anti
#print axioms outCorCliffMap_eq_twist_torusThickMap
#print axioms outCorCliffMap_norms
#print axioms outCorCliffMap_radialSq
#print axioms outCor_exactNeck_radialSq_le_one
#print axioms outCor_archedCrescent_radialSq_le_one
#print axioms outCor_outerSlab_fst_norm
#print axioms outCor_meridianB_core_fst_norm
#print axioms outCor_meridianB_framing_fst_norm_le
#print axioms outCorCliffMap_clear_4d
#print axioms outCor_embedding_of_raw_leftInv
#print axioms outCor_sin_ge_three_quarters
#print axioms outCorSeamDet_neg
#print axioms outCorSeamAffine_zero_s
#print axioms outCorSeamAffine_leftInv
#print axioms outCorSeamAffine_bounds
#print axioms outCorSeamTube4D_on_thick
#print axioms outCorSeamTube4D_embedding
#print axioms outCorSeamTube4D_openBody_clear
#print axioms outCor_lift_clear_of_model_clear
#print axioms outCorSeamTube4D_lift_clear

end Poincare4DModern.Core
