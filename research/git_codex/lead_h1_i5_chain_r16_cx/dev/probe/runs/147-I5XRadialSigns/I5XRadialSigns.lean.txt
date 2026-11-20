import I5XInnermostTopology
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
set_option autoImplicit false

open Set Function Filter Topology TopologicalSpace Metric
open scoped ContDiff

namespace Poincare4D.H1.Handle.I5X

private theorem constant_sign {E : Type} [TopologicalSpace E] {s : Set E} (hs : IsPreconnected s)
    {f : E → ℝ} (hf : Continuous f) (hnz : ∀ x ∈ s, f x ≠ 0) :
    (∀ x ∈ s, 0 < f x) ∨ (∀ x ∈ s, f x < 0) :=
  hs.subset_or_subset (isOpen_lt continuous_const hf) (isOpen_lt hf continuous_const)
    (disjoint_left.mpr (fun x hp hn => lt_asymm (show 0 < f x from hp) (show f x < 0 from hn)))
    (fun x hx => (lt_or_gt_of_ne (hnz x hx)).elim Or.inr Or.inl)

private theorem radial_positive_inward {R : ℝ} (hR : 1 < R)
    {f : ℝ → ℝ} {d : ℝ} (hf : Continuous f) (h₀ : f 1 = 0)
    (hd : HasDerivAt f d 1) (hne : d ≠ 0)
    (hin : ∀ t ∈ Ioo 0 1, 0 < f t) (hout : ∀ t ∈ Ioo 1 R, f t ≠ 0) :
    d < 0 ∧ ∀ t ∈ Ioo 1 R, f t < 0 := by
  have hleft : Tendsto (slope f 1) (𝓝[<] (1 : ℝ)) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : (1 : ℝ) ∉ Iio 1)).mp hd.hasDerivWithinAt
  have hright : Tendsto (slope f 1) (𝓝[>] (1 : ℝ)) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : (1 : ℝ) ∉ Ioi 1)).mp hd.hasDerivWithinAt
  have hnonpos : d ≤ 0 := by
    apply le_of_tendsto hleft
    filter_upwards [self_mem_nhdsWithin, (Ioi_mem_nhds zero_lt_one : Ioi (0:ℝ) ∈ 𝓝 (1:ℝ)) |> mem_nhdsWithin_of_mem_nhds]
      with t ht htp
    rw [slope_def_field, h₀, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hin t ⟨htp, ht⟩).le (sub_nonpos.mpr ht.le)
  have hdneg := lt_of_le_of_ne hnonpos hne
  refine ⟨hdneg, ?_⟩
  obtain hpos | hneg := constant_sign (convex_Ioo (1:ℝ) R).isPreconnected hf hout
  · exfalso
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 1, t ∈ Ioo 1 R ∧ slope f 1 t < 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR),
        hright (Iio_mem_nhds hdneg)] with t ht₁ ht₂ ht₃
      exact ⟨⟨ht₁, ht₂⟩, ht₃⟩
    obtain ⟨t, ht, htSlope⟩ := hp.exists
    rw [slope_def_field, h₀, sub_zero] at htSlope
    exact (not_lt_of_ge (div_nonneg (hpos t ht).le (sub_nonneg.mpr ht.1.le))) htSlope
  · exact hneg

private theorem sphere_radial_derivative_ne {g : Disk 2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : ∀ z ∈ sphere 0 1, g z = 0) {z : Disk 2} (hz : z ∈ sphere 0 1)
    (hreg : fderiv ℝ g z ≠ 0) : fderiv ℝ g z z ≠ 0 := by
  have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  let f : Disk 2 → ℝ := fun v => ‖v‖ ^ 2
  have hf0 : ContDiff ℝ ∞ f := contDiff_norm_sq ℝ
  have hd : fderiv ℝ f z z = 2 := by
    change fderiv ℝ (fun v : Disk 2 => ‖v‖ ^ 2) z z = 2
    rw [fderiv_norm_sq_apply]
    simp [hnorm]
  have hdf : fderiv ℝ f z ≠ 0 := by
    intro he
    rw [he, ContinuousLinearMap.zero_apply] at hd
    norm_num at hd
  have heq : ∀ᶠ v in 𝓝 z, f v = f z → g v = g z := .of_forall (by
    intro v hv
    have hvn : ‖v‖ = 1 := by dsimp [f] at hv; nlinarith [norm_nonneg v, hnorm]
    exact (hc v (mem_sphere_zero_iff_norm.mpr hvn)).trans (hc z hz).symm)
  obtain ⟨a, ha, h⟩ := derivative_proportional_of_regular_level_germ
    hf0.contDiffAt hg.contDiffAt hdf hreg heq
  rw [h, ContinuousLinearMap.smul_apply, smul_eq_mul, hd]
  exact mul_ne_zero ha (by norm_num)

private theorem radial_sign_positive {g : Disk 2 → ℝ} {R : ℝ} (hR : 1 < R)
    (hg : ContDiff ℝ ∞ g) (hz : ∀ x ∈ ball 0 R, g x = 0 ↔ x ∈ sphere 0 1)
    (hreg : ∀ z ∈ sphere 0 1, fderiv ℝ g z ≠ 0)
    (hpos : ∀ x ∈ ball 0 1, 0 < g x) :
    (∀ x ∈ ball 0 R \ closedBall 0 1, g x < 0) ∧
    ∀ z ∈ sphere 0 1, fderiv ℝ g z z < 0 := by
  have hk (z : Disk 2) (hz₁ : z ∈ sphere 0 1) :
      fderiv ℝ g z z < 0 ∧ ∀ t ∈ Ioo 1 R, g (t • z) < 0 := by
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz₁
    let h (t : ℝ) := g (t • z)
    have hn' (t : ℝ) (ht : 0 ≤ t) : ‖t • z‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht, hn, mul_one]
    have hp : ∀ t ∈ Ioo 0 1, 0 < h t := fun t ht =>
      hpos _ (mem_ball_zero_iff.mpr ((hn' t ht.1.le).trans_lt ht.2))
    have hq : ∀ t ∈ Ioo 1 R, h t ≠ 0 := by
      intro t ht hz₀
      have htNorm := hn' t (zero_le_one.trans ht.1.le)
      have hs := (hz _ (mem_ball_zero_iff.mpr (htNorm.trans_lt ht.2))).mp hz₀
      exact ht.1.ne' (htNorm.symm.trans (mem_sphere_zero_iff_norm.mp hs))
    have hval (v : Disk 2) (hv : v ∈ sphere 0 1) : g v = 0 :=
      (hz _ (mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hv).trans_lt hR))).mpr hv
    have hd₀ := hg.differentiable (by simp) z |>.hasFDerivAt
    have hs : HasDerivAt (fun t : ℝ => t • z) z 1 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const z
    have hd : HasDerivAt h (fderiv ℝ g z z) 1 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hd₀ hs (one_smul ℝ z).symm
    exact radial_positive_inward hR (hg.continuous.comp (continuous_id.smul continuous_const))
      (by simpa [h] using hval z hz₁) hd (sphere_radial_derivative_ne hg hval hz₁ (hreg z hz₁)) hp hq
  refine ⟨?_, fun z hz₁ => (hk z hz₁).1⟩
  intro x hx
  let t := ‖x‖
  have ht : t ∈ Ioo 1 R := ⟨lt_of_not_ge fun h => hx.2 (mem_closedBall_zero_iff.mpr h),
    mem_ball_zero_iff.mp hx.1⟩
  have htn : t ≠ 0 := (zero_lt_one.trans ht.1).ne'
  let z := t⁻¹ • x
  have hz₁ : z ∈ sphere (0 : Disk 2) 1 := mem_sphere_zero_iff_norm.mpr (by
    rw [show z = t⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      show ‖x‖ = t from rfl, inv_mul_cancel₀ htn])
  have htx : t • z = x := smul_inv_smul₀ htn x
  exact htx ▸ (hk z hz₁).2 t ht

/-- A regular defining function for the unit circle has opposite signs on the disk
and on a verified zero-free exterior annulus, with the matching radial derivative. -/
theorem radial_signs_of_regular_circle {g : Disk 2 → ℝ} {R : ℝ} (hR : 1 < R)
    (hg : ContDiff ℝ ∞ g) (hz : ∀ x ∈ ball 0 R, g x = 0 ↔ x ∈ sphere 0 1)
    (hreg : ∀ z ∈ sphere 0 1, fderiv ℝ g z ≠ 0) :
    ((∀ x ∈ ball 0 1, 0 < g x) ∧ (∀ x ∈ ball 0 R \ closedBall 0 1, g x < 0) ∧
      (∀ z ∈ sphere 0 1, fderiv ℝ g z z < 0)) ∨
    ((∀ x ∈ ball 0 1, g x < 0) ∧ (∀ x ∈ ball 0 R \ closedBall 0 1, 0 < g x) ∧
      (∀ z ∈ sphere 0 1, 0 < fderiv ℝ g z z)) := by
  have hB : ∀ x ∈ ball (0 : Disk 2) 1, g x ≠ 0 := by
    intro x hx heq
    have hs := (hz x (ball_subset_ball hR.le hx)).mp heq
    exact (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hs)
  obtain hp | hn := constant_sign (convex_ball (0 : Disk 2) 1).isPreconnected hg.continuous hB
  · exact Or.inl ⟨hp, radial_sign_positive hR hg hz hreg hp⟩
  · have hz' : ∀ x ∈ ball 0 R, (-g) x = 0 ↔ x ∈ sphere 0 1 := by
      intro x hx
      simpa only [Pi.neg_apply, neg_eq_zero] using hz x hx
    have hr' : ∀ z ∈ sphere 0 1, fderiv ℝ (-g) z ≠ 0 := by
      intro z hz₁
      change fderiv ℝ (fun x => -g x) z ≠ 0
      rw [show (fun x => -g x) = -g from rfl, fderiv_neg]
      exact fun h => hreg z hz₁ (neg_eq_zero.mp h)
    have hp' (x : Disk 2) (hx : x ∈ ball (0 : Disk 2) 1) : 0 < (-g) x := neg_pos.mpr (hn x hx)
    obtain ⟨ho, hd⟩ := radial_sign_positive hR hg.neg hz' hr' hp'
    exact Or.inr ⟨hn, fun x hx => neg_neg_iff_pos.mp (ho x hx), fun z hz₁ => by
      have h := hd z hz₁
      change fderiv ℝ (-g) z z < 0 at h
      rwa [fderiv_neg, ContinuousLinearMap.neg_apply, neg_neg_iff_pos] at h⟩

end Poincare4D.H1.Handle.I5X
