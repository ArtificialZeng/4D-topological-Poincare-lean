import HNFSignCompact
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform strict radial monotonicity near the unit sphere, relative to the transverse domain. -/
theorem HNFsign_annulus {Z : Set F} (hZ : (0 : F) ∈ Z) {f : E × F → ℝ}
    (hf : ContDiffOn ℝ ∞ f (HNFsignRegion (E := E) Z))
    (hu : UniqueDiffOn ℝ (HNFsignRegion (E := E) Z))
    (ht : ∀ θ : E, ‖θ‖ = 1 →
      0 < fderivWithin ℝ f (HNFsignRegion (E := E) Z) (θ,0) (θ,0)) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ b : ℝ, 0 < b ∧ b < 40 ∧
      ∀ θ : E, ‖θ‖ = 1 → ∀ z ∈ Z, ‖z‖ < b →
      StrictMonoOn (fun r : ℝ => f (r • θ,z)) (Icc (1-a) (1+a)) := by
  let D : Set (E × F) := HNFsignRegion (E := E) Z
  let d : E × F → ℝ := fun w => fderivWithin ℝ f D w (w.1,0)
  let K : Set (E × F) := sphere (0 : E) 1 ×ˢ ({0} : Set F)
  have hc : ContinuousOn d D :=
    (hf.continuousOn_fderivWithin hu (by simp)).clm_apply
      (continuous_fst.continuousOn.prodMk continuous_const.continuousOn)
  have hK : IsCompact K := (isCompact_sphere 0 1).prod isCompact_singleton
  have hKD : K ⊆ D := by
    rintro ⟨θ,z⟩ ⟨hθ,hz⟩
    have he : ‖θ‖ = 1 := by simpa using hθ
    have hz0 : z = 0 := by simpa using hz
    subst z
    exact ⟨by rw [he]; norm_num, hZ, by simp⟩
  have hKpos : MapsTo d K (Ioi 0) := by
    rintro ⟨θ,z⟩ ⟨hθ,hz⟩
    have hz0 : z = 0 := by simpa using hz
    subst z
    exact ht θ (by simpa using hθ)
  obtain ⟨ε,hε,hpos⟩ := HNFcompact_tube hK hKD hc isOpen_Ioi hKpos
  let a : ℝ := min (ε/2) (1/2)
  let b : ℝ := min (ε/2) 1
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have haε : a < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha1 : a ≤ 1/2 := min_le_right _ _
  have hb : 0 < b := lt_min (by positivity) zero_lt_one
  have hbε : b < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hb1 : b ≤ 1 := min_le_right _ _
  refine ⟨a,ha,by linarith,b,hb,by linarith,?_⟩
  intro θ hθ z hz hzb
  have hnz : ‖z‖ < 40 := lt_of_lt_of_le hzb (by linarith)
  have hmap : MapsTo (fun r : ℝ => (r • θ,z)) (Icc (1-a) (1+a)) D := by
    intro r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    refine ⟨?_,hz,hnz.le⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0,hθ,mul_one]
    linarith [hr.2]
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hf.continuousOn.comp (by fun_prop) hmap)
  intro r hr
  rw [interior_Icc] at hr
  have hr0 : 0 < r := by linarith [hr.1]
  have hwr : (r • θ,z) ∈ D := hmap ⟨hr.1.le,hr.2.le⟩
  have hdist : dist (r • θ,z) (θ,0) < ε := by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right]
    refine ⟨?_,lt_trans hzb hbε⟩
    change dist (r • θ) θ < ε
    rw [dist_eq_norm]
    have he : r • θ - θ = (r-1) • θ := by rw [sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_eq_abs,hθ,mul_one]
    rw [abs_lt]
    constructor <;> linarith [hr.1,hr.2]
  have hdpos : 0 < d (r • θ,z) :=
    hpos _ hwr (θ,0) ⟨by simpa using hθ, by simp⟩ hdist
  have hDpos : 0 < fderivWithin ℝ f D (r • θ,z) (θ,0) := by
    have he : (r • θ,(0 : F)) = r • (θ,0) := by simp
    change 0 < fderivWithin ℝ f D (r • θ,z) (r • θ,0) at hdpos
    rw [he, map_smul, smul_eq_mul] at hdpos
    nlinarith
  have hcurve : HasDerivAt (fun t : ℝ => (t • θ,z)) (θ,0) r := by
    simpa using ((hasDerivAt_id r).smul_const θ).prodMk (hasDerivAt_const r z)
  have hmem : ∀ᶠ t : ℝ in 𝓝 r, (t • θ,z) ∈ D := by
    have hlt : ‖r • θ‖ < 40 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0,hθ,mul_one]
      linarith [hr.2]
    have hc' : Continuous (fun t : ℝ => ‖t • θ‖) := by fun_prop
    filter_upwards [hc'.continuousAt.eventually (gt_mem_nhds hlt)] with t ht
    exact ⟨ht.le,hz,hnz.le⟩
  have hg := (hf.differentiableOn (by simp) _ hwr).hasFDerivWithinAt.comp_hasDerivAt r hcurve hmem
  rw [hg.deriv]
  exact hDpos

end Poincare4D.H1.Handle
