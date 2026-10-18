import WhitneyImmersionApproximation
import DifferentialGeometry.Topology.Compactness.Nonvanishing
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual compact-source C1 stability of an immersed plane in four-space.
The lower derivative bound and the separating radius are constructed from
compactness, not supplied as geometric data. Only derivative closeness on
the original compact convex source is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.WhitneySelfPositionBridge
open Set Filter Metric Topology
open CoreReembedding.WhitneyGeneralPosition
open scoped ContDiff

theorem exists_uniform_derivative_lower_bound (δ : ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) {S : Set ℂ} (hS : IsCompact S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z)) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ S, ∀ u : ℂ,
      m * ‖u‖ ≤ ‖fderiv ℝ δ z u‖ := by
  let F : ℂ × ℂ → Ambient := fun p => fderiv ℝ δ p.1 p.2
  have hDf : ContDiff ℝ ∞ (fderiv ℝ δ) := hδ.fderiv_right (by simp)
  have hD : Continuous (fderiv ℝ δ) := hDf.continuous
  have hF : Continuous F := (hD.comp continuous_fst).clm_apply continuous_snd
  have hne : ∀ p ∈ S ×ˢ sphere (0 : ℂ) 1, F p ≠ 0 := by
    intro p hp he
    have hu : p.2 ≠ 0 := by
      intro hz
      have hn := mem_sphere_zero_iff_norm.mp hp.2
      rw [hz,norm_zero] at hn
      norm_num at hn
    apply hu
    exact himm p.1 hp.1 (he.trans (map_zero (fderiv ℝ δ p.1)).symm)
  obtain ⟨m,hm,hbound⟩ :=
    DifferentialGeometry.Topology.exists_pos_lt_norm_of_isCompact
      (hS.prod (isCompact_sphere (0 : ℂ) 1)) hF.continuousOn hne
  refine ⟨m,hm,fun z hz u => ?_⟩
  by_cases hu : u = 0
  · simp only [hu,norm_zero,mul_zero,map_zero,le_refl]
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hunit : ‖u‖⁻¹ • u ∈ sphere (0 : ℂ) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hupos.ne']
  have hb := (hbound (z,‖u‖⁻¹ • u) ⟨hz,hunit⟩).le
  change m ≤ ‖fderiv ℝ δ z (‖u‖⁻¹ • u)‖ at hb
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hb
  calc
    m * ‖u‖ ≤ (‖u‖⁻¹ * ‖fderiv ℝ δ z u‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = ‖fderiv ℝ δ z u‖ := by field_simp

private theorem injective_of_derivative_close {δ g : ℂ → Ambient}
    {S : Set ℂ} {m : ℝ} (hm : 0 < m)
    (hlower : ∀ z ∈ S, ∀ u : ℂ, m * ‖u‖ ≤ ‖fderiv ℝ δ z u‖)
    (hclose : ∀ z ∈ S, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < m / 4)
    (z : ℂ) (hz : z ∈ S) : Function.Injective (fderiv ℝ g z) := by
  intro u v he
  have hd : fderiv ℝ g z (u-v) = 0 := by rw [map_sub,he,sub_self]
  have hop := (fderiv ℝ δ z - fderiv ℝ g z).le_opNorm (u-v)
  have hval : (fderiv ℝ δ z - fderiv ℝ g z) (u-v) = fderiv ℝ δ z (u-v) := by
    simp only [sub_apply,hd,sub_zero]
  rw [hval] at hop
  by_contra hneq
  have hp : 0 < ‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
  have hle : m ≤ ‖fderiv ℝ δ z - fderiv ℝ g z‖ :=
    (mul_le_mul_iff_left₀ hp).mp (by
      simpa only [mul_comm] using (hlower z hz (u-v)).trans hop)
  have hs : ‖fderiv ℝ δ z - fderiv ℝ g z‖ < m / 4 := by
    rw [norm_sub_rev]
    exact hclose z hz
  linarith

private theorem eq_of_derivative_close_on_segment {g : ℂ → Ambient}
    (hg : ContDiff ℝ ∞ g) (x y : ℂ) (L : ℂ →L[ℝ] Ambient)
    {m : ℝ} (hm : 0 < m) (hlower : ∀ u : ℂ, m * ‖u‖ ≤ ‖L u‖)
    (hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ g z - L‖ ≤ m / 2)
    (heq : g x = g y) : x = y := by
  have hd (z : ℂ) : HasFDerivAt (fun z => g z - L z) (fderiv ℝ g z - L) z :=
    ((hg.differentiable (by simp) z).hasFDerivAt.sub L.hasFDerivAt)
  have hb := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivWithinAt) hbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have he : (g y - L y) - (g x - L x) = -(L (y-x)) := by
    rw [heq,map_sub]
    abel
  rw [he,norm_neg] at hb
  by_contra hxy
  have hp : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have hle : m ≤ m/2 :=
    (mul_le_mul_iff_left₀ hp).mp (by
      simpa only [mul_comm] using (hlower (y-x)).trans hb)
  linarith

/-- A single quantitative choice works for every sufficiently C1-close map.
The error is required only on the original compact convex set. -/
theorem exists_compact_convex_self_separation (δ : ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) {S : Set ℂ} (hS : IsCompact S) (hconvex : Convex ℝ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℝ, 0 < r ∧
      ∀ g : ℂ → Ambient, ContDiff ℝ ∞ g →
        (∀ z ∈ S, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) →
        (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x = g y → r ≤ dist x y := by
  obtain ⟨m,hm,hlower⟩ := exists_uniform_derivative_lower_bound δ hδ hS himm
  have hDf : ContDiff ℝ ∞ (fderiv ℝ δ) := hδ.fderiv_right (by simp)
  have hD : Continuous (fderiv ℝ δ) := hDf.continuous
  obtain ⟨r,hr,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hD.continuousOn) (m/4) (by positivity)
  refine ⟨m/4,by positivity,r,hr,fun g hg hclose => ⟨?_,?_⟩⟩
  · exact fun z hz => injective_of_derivative_close hm hlower hclose z hz
  · intro x hx y hy hneq heq
    by_contra hnot
    have hxy : dist x y < r := lt_of_not_ge hnot
    apply hneq
    apply eq_of_derivative_close_on_segment hg x y (fderiv ℝ δ x) hm (hlower x hx) ?_ heq
    intro z hz
    have hzS : z ∈ S := hconvex.segment_subset hx hy hz
    have hzx : dist z x < r :=
      (mem_closedBall.mp (segment_subset_closedBall_left x y hz)).trans_lt hxy
    have hvariation : ‖fderiv ℝ δ z - fderiv ℝ δ x‖ < m/4 := by
      simpa only [dist_eq_norm] using hmod z hzS x hx hzx
    calc
      ‖fderiv ℝ g z - fderiv ℝ δ x‖ ≤
          ‖fderiv ℝ g z - fderiv ℝ δ z‖ + ‖fderiv ℝ δ z - fderiv ℝ δ x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ m/2 := by linarith [hclose z hzS]

/-- The requested actual closed-ball case. No larger-ball immersion or
preselected separation radius is assumed; even R>0 is unnecessary. -/
theorem exists_uniform_self_separation (δ : ℂ → Ambient)
    (hδ : ContDiff ℝ ∞ δ) (R : ℝ)
    (himm : ∀ z ∈ closedBall (0 : ℂ) R, Function.Injective (fderiv ℝ δ z)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℝ, 0 < r ∧
      ∀ g : ℂ → Ambient, ContDiff ℝ ∞ g →
        (∀ z ∈ closedBall (0 : ℂ) R, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) →
        (∀ z ∈ closedBall (0 : ℂ) R, Function.Injective (fderiv ℝ g z)) ∧
        ∀ x ∈ closedBall (0 : ℂ) R, ∀ y ∈ closedBall (0 : ℂ) R,
          x ≠ y → g x = g y → r ≤ dist x y :=
  exists_compact_convex_self_separation δ hδ (isCompact_closedBall _ _)
    (convex_closedBall _ _) himm

/-- Actual self-coincidence pairs form a compact off-diagonal set whenever
one positive separating radius has been established. -/
theorem isCompact_self_coincidences {S : Set ℂ} (hS : IsCompact S)
    {g : ℂ → Ambient} (hg : Continuous g) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x = g y → r ≤ dist x y) :
    IsCompact {p : ℂ × ℂ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2} := by
  have heq : {p : ℂ × ℂ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2} =
      (S ×ˢ S) ∩ {p | r ≤ dist p.1 p.2} ∩ {p | g p.1 = g p.2} := by
    ext p
    constructor
    · rintro ⟨hx,hy,hne,he⟩
      exact ⟨⟨⟨hx,hy⟩,hsep p.1 hx p.2 hy hne he⟩,he⟩
    · rintro ⟨⟨⟨hx,hy⟩,hd⟩,he⟩
      refine ⟨hx,hy,?_,he⟩
      intro hxy
      change r ≤ dist p.1 p.2 at hd
      rw [hxy,dist_self] at hd
      exact hr.not_ge hd
  rw [heq]
  exact ((hS.prod hS).inter_right (isClosed_le continuous_const
    (continuous_fst.dist continuous_snd))).inter_right
      (isClosed_eq (hg.comp continuous_fst) (hg.comp continuous_snd))

end Poincare4D.WhitneySelfPositionBridge
