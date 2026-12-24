import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_53_MinimalClosedParGuard4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-- Every horizontal normal slice with positive offset is already attained at
positive width; width zero contributes no extra points on the positive side. -/
theorem cdx24_radialDataMap_zeroWidth_mem_actual
    {p : (ℝ × ℝ) × Euc 2 × Euc 2 × Euc 2}
    (hp : p ∈ cdx24RadialDataDomain) (hα0 : 0 < p.1.1) (hρ : p.1.2 = 0) :
    cdx24RadialDataMap p ∈ cdx24ModelFullParUnion := by
  rcases hp with ⟨⟨_,hα,_,_⟩,hv,ha,hb⟩
  let v := p.2.1
  have hvn : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hvn
  have hsq := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_two] at hsq
  simp only [Real.norm_eq_abs,sq_abs] at hsq
  have hv0sq : (v 0)^2 ≤ 1 - (v 1)^2 := by nlinarith [norm_nonneg v]
  have hmul := (mul_le_mul_of_nonneg_right hv0sq (sq_nonneg (stripDeriv (v 1)))).trans
    (stripDeriv_one_sub_sq_mul_sq_le_one hv1)
  let w : Euc 2 := WithLp.toLp 2 ![v 0 * stripDeriv (v 1), 0]
  have hwsq : ‖w‖^2 = (v 0 * stripDeriv (v 1))^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [w,Real.norm_eq_abs,mul_pow,sq_abs]
  have hw : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
  have hd0 : stripDeriv 0 = 1 := by
    rw [stripDeriv_eq_arcsin_deriv (by norm_num)]; norm_num
  let q : (ℝ × ℝ) × Euc 2 × Euc 2 × Euc 2 :=
    ((p.1.1,p.1.1/8),w,p.2.2)
  have hq : q ∈ cdx24RadialDataDomain :=
    ⟨⟨hα0.le,hα,by positivity,le_rfl⟩,mem_closedBall_zero_iff.mpr hw,ha,hb⟩
  have he : normalStripMap p.1.1 p.1.2 v = normalStripMap q.1.1 q.1.2 w := by
    rw [hρ]
    ext i
    fin_cases i
    · simp [normalStripMap,q,w,stripAngle_zero,hd0]
      ring
    · simp [normalStripMap,q,w,stripAngle_zero,hd0]
  have hMap : cdx24RadialDataMap p = cdx24RadialDataMap q := by
    unfold cdx24RadialDataMap
    change euc2ProdToEuc4 ((1 + ((normalStripMap p.1.1 p.1.2 v) 0 + (normalStripMap p.1.1 p.1.2 v) 1) / 64) • p.2.2.1,
      (1 + ((normalStripMap p.1.1 p.1.2 v) 0 - (normalStripMap p.1.1 p.1.2 v) 1) / 64) • p.2.2.2) = _
    rw [he]
  rw [hMap]
  exact cdx24_radialDataMap_mem_actual hq hα0 (by dsimp [q]; positivity)

/-- The full-torus union is exactly the strictly-positive radial side of its
minimal compactification. In particular, the other points of the compact guard
are on the equal-norm wall, never on the negative side. -/
theorem cdx24_modelFullParUnion_eq_exactClosed_pos :
    cdx24ModelFullParUnion =
      cdx24ModelExactClosedParGuard ∩ {z | ‖euc4SndCLM z‖ < ‖euc4FstCLM z‖} := by
  refine le_antisymm ?_ ?_
  · intro z hz
    refine ⟨cdx24_modelFullParUnion_subset_exactClosed hz,?_⟩
    obtain ⟨sgn,α,ρ,hα0,hα,hρ0,hρ,w,hw,rfl⟩ := hz
    exact (swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hw).2.2.2.1
  · rintro z ⟨⟨p,hp,rfl⟩,hpos⟩
    have hα0 : 0 < p.1.1 := by
      by_contra! h
      have hαz : p.1.1 = 0 := le_antisymm h hp.1.1
      have hρz : p.1.2 = 0 := le_antisymm (by linarith [hp.1.2.2.2]) hp.1.2.2.1
      have ha : ‖p.2.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2.2.1
      have hb : ‖p.2.2.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2.2.2
      have hv : normalStripMap p.1.1 p.1.2 p.2.1 1 = 0 := by simp [normalStripMap,hαz,hρz]
      change ‖euc4SndCLM (cdx24RadialDataMap p)‖ < ‖euc4FstCLM (cdx24RadialDataMap p)‖ at hpos
      unfold cdx24RadialDataMap at hpos
      simp only [euc4FstCLM,euc4SndCLM,ContinuousLinearMap.coe_mk',LinearMap.coe_mk,AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4,hv,add_zero,sub_zero,norm_smul,ha,hb,mul_one] at hpos
      exact lt_irrefl _ hpos
    rcases lt_or_eq_of_le hp.1.2.2.1 with hρ | hρ
    · exact cdx24_radialDataMap_mem_actual hp hα0 hρ
    · exact cdx24_radialDataMap_zeroWidth_mem_actual hp hα0 hρ.symm

/-- The entire positive strip up to offset α = 1/200 is in the full torus
union, with no angular exclusions. -/
theorem cdx24_fullParUnion_contains_horizontal_band
    {α x : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200)
    (hx : |x| ≤ 1) (a b : Euc 2) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    euc2ProdToEuc4 ((1 + (x * Real.cos α + Real.sin α) / 64) • a,
      (1 + (x * Real.cos α - Real.sin α) / 64) • b) ∈ cdx24ModelFullParUnion := by
  let v : Euc 2 := WithLp.toLp 2 ![x,0]
  have hv : ‖v‖ ≤ 1 := by
    have he : ‖v‖^2 = x^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [v,Real.norm_eq_abs,sq_abs]
    nlinarith [norm_nonneg v,abs_le.mp hx]
  have hρ0 : 0 < α / 8 := by positivity
  have h := cdx24_fullParTor_radial_slice false
    (extra05_abs_le_16_of_le hα0 hα) hρ0
    (extra05_rho_le_32_of_le hα (show α / 8 ≤ α / 8 from le_rfl)) v a b hv ha hb
  have hd0 : stripDeriv 0 = 1 := by
    rw [stripDeriv_eq_arcsin_deriv (by norm_num)]; norm_num
  refine ⟨false,α,α/8,hα0,hα,hρ0,le_rfl,?_⟩
  simpa [normalStripMap,v,stripAngle_zero,hd0] using h

#print axioms cdx24_radialDataMap_zeroWidth_mem_actual
#print axioms cdx24_modelFullParUnion_eq_exactClosed_pos
#print axioms cdx24_fullParUnion_contains_horizontal_band
end Poincare4DModern.Core
