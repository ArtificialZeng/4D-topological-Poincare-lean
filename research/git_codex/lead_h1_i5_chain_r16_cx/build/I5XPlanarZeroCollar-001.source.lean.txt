import I5XPlanarOpen

noncomputable section
set_option autoImplicit false

open Set Filter Function Topology Metric
open scoped ContDiff

namespace Poincare4D.H1.Handle.I5X

theorem planar_sphere_radial_derivative_ne {g : Disk 2 → ℝ} (hg : ContDiff ℝ ∞ g)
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
    rw [he, zero_apply] at hd
    norm_num at hd
  have heq : ∀ᶠ v in 𝓝 z, f v = f z → g v = g z := .of_forall (by
    intro v hv
    have hvn : ‖v‖ = 1 := by dsimp [f] at hv; nlinarith [norm_nonneg v, hnorm]
    exact (hc v (mem_sphere_zero_iff_norm.mpr hvn)).trans (hc z hz).symm)
  obtain ⟨a, ha, h⟩ := derivative_proportional_of_regular_level_germ
    hf0.contDiffAt hg.contDiffAt hdf hreg heq
  rw [h, smul_apply, smul_eq_mul, hd]
  exact mul_ne_zero ha (by norm_num)


/-- Regularity of the round component rules out additional exterior zeros
on a uniformly small collar, by Rolle's theorem on each radial segment. -/
theorem planar_exterior_zero_free {g : Disk 2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hzero : ∀ z ∈ sphere 0 1, g z = 0)
    (hreg : ∀ z ∈ sphere 0 1, fderiv ℝ g z ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ ∀ w ∈ ball (0 : Disk 2) R \ closedBall 0 1, g w ≠ 0 := by
  have hrad (z : Disk 2) (hz : z ∈ sphere 0 1) : fderiv ℝ g z z ≠ 0 :=
    planar_sphere_radial_derivative_ne hg hzero hz (hreg z hz)
  have hcont : Continuous (fun w : Disk 2 => fderiv ℝ g w w) :=
    isBoundedBilinearMap_apply.continuous.comp ((hg.continuous_fderiv (by simp)).prodMk continuous_id)
  have hopen : IsOpen {w : Disk 2 | fderiv ℝ g w w ≠ 0} :=
    isOpen_ne_fun hcont continuous_const
  obtain ⟨δ, hδ, hs⟩ := (isCompact_sphere (0 : Disk 2) 1).exists_thickening_subset_open hopen hrad
  refine ⟨1 + δ, by linarith, ?_⟩
  intro w hw hgw
  have h1 : 1 < ‖w‖ := lt_of_not_ge fun h => hw.2 (mem_closedBall_zero_iff.mpr h)
  have hR : ‖w‖ < 1 + δ := mem_ball_zero_iff.mp hw.1
  have hwpos : 0 < ‖w‖ := zero_lt_one.trans h1
  let u := ‖w‖⁻¹ • w
  have hun : ‖u‖ = 1 := by
    rw [show u = ‖w‖⁻¹ • w from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le), inv_mul_cancel₀ hwpos.ne']
  have hus : u ∈ sphere (0 : Disk 2) 1 := mem_sphere_zero_iff_norm.mpr hun
  let ψ (t : ℝ) := g (t • u)
  have hψ (t : ℝ) : HasDerivAt ψ (fderiv ℝ g (t • u) u) t := by
    have ht : HasDerivAt (fun s : ℝ => s • u) u t := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const u
    exact ((hg.differentiable (by simp)) (t • u)).hasFDerivAt.comp_hasDerivAt t ht
  have hψ₁ : ψ 1 = 0 := by simpa [ψ] using hzero u hus
  have hψw : ψ ‖w‖ = 0 := by
    change g (‖w‖ • (‖w‖⁻¹ • w)) = 0
    rw [smul_inv_smul₀ hwpos.ne', hgw]
  obtain ⟨t, ht, htzero⟩ := exists_hasDerivAt_eq_zero h1
    (fun s _ => (hψ s).continuousAt.continuousWithinAt) (hψ₁.trans hψw.symm) (fun s _ => hψ s)
  have htu : t • u ∈ thickening δ (sphere (0 : Disk 2) 1) := by
    rw [mem_thickening_iff]
    refine ⟨u, hus, ?_⟩
    rw [dist_eq_norm, show t • u - u = (t - 1) • u by rw [sub_smul, one_smul],
      norm_smul, hun, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr ht.1.le)]
    linarith [ht.2]
  apply hs htu
  rw [map_smul, htzero, smul_zero]

end Poincare4D.H1.Handle.I5X
