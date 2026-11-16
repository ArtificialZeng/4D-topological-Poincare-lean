import ARCStatements
noncomputable section
open Set Function Metric Filter
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
namespace ARC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth homeomorphism with smooth inverse has injective differential. -/
theorem homeomorph_fderiv_injective (φ : E ≃ₜ E)
    (hf : ContDiff ℝ ∞ (φ : E → E)) (hi : ContDiff ℝ ∞ (φ.symm : E → E))
    (x : E) : Injective (fderiv ℝ φ x) := by
  have hcomp := ((hi.differentiable (by simp)) (φ x)).hasFDerivAt.comp x
    ((hf.differentiable (by simp)) x).hasFDerivAt
  have hident : HasFDerivAt (φ.symm ∘ φ) (ContinuousLinearMap.id ℝ E) x := by
    convert hasFDerivAt_id x using 1
    funext z
    exact φ.symm_apply_apply z
  have heq := hcomp.unique hident
  intro a b hab
  have hh := congrArg (fderiv ℝ φ.symm (φ x)) hab
  change ((fderiv ℝ φ.symm (φ x)).comp (fderiv ℝ φ x)) a =
    ((fderiv ℝ φ.symm (φ x)).comp (fderiv ℝ φ x)) b at hh
  simpa only [heq, ContinuousLinearMap.id_apply] using hh

variable [CompleteSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

/-- An actual smooth embedded immersed arc with a prescribed positive start germ.
There is no terminal direction claim in this theorem. -/
theorem embedded_arc_start (hdim : 2 ≤ Module.finrank ℝ E)
    {O : Set E} (hO : IsOpen O) (p q u : E) (hu : u ≠ 0)
    (hne : p ≠ q) (hjoin : JoinedIn O p q) :
    ∃ (γ : ℝ → E) (b c : ℝ), 0 < b ∧ b ≤ 1 ∧ 0 < c ∧
      ContDiff ℝ ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧ InjOn γ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) ∧ γ '' Icc 0 1 ⊆ O ∧
      (∀ t ∈ Icc (0 : ℝ) b, γ t = p + (c * t) • u) := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ E by omega)
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO p hjoin.source_mem
  let c : ℝ := r / (2 * (‖u‖ + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hcr : c * ‖u‖ < r := by
    have heq : c * (2 * (‖u‖ + 1)) = r := by dsimp [c]; field_simp
    nlinarith [norm_nonneg u]
  let l : ℝ → E := fun t => p + (c * t) • u
  have hl0 : l 0 = p := by simp [l]
  have hl1 : l 1 = p + c • u := by simp [l]
  have hlball : ∀ t ∈ Icc (0 : ℝ) 1, l t ∈ ball p r := by
    intro t ht
    change dist (p + (c * t) • u) p < r
    rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le ht.1)]
    have hct : c * t ≤ c := by nlinarith [ht.2]
    exact (mul_le_mul_of_nonneg_right hct (norm_nonneg u)).trans_lt hcr
  have hl1ne : l 1 ≠ p := by
    rw [hl1]
    intro hh
    have hh' : c • u = 0 := add_left_cancel (hh.trans (add_zero p).symm)
    exact (smul_eq_zero.mp hh').elim hc.ne' hu
  obtain ⟨f, hf⟩ := reach_joined hrank hO p (l 1) q hr hrO
    (hlball 1 ⟨zero_le_one, le_rfl⟩) hl1ne hne.symm hjoin
  have hls : ContDiff ℝ ∞ l := contDiff_const.add
    ((contDiff_const.mul contDiff_id).smul contDiff_const)
  have hld : ∀ t, HasDerivAt l (c • u) t := by
    intro t
    convert (((hasDerivAt_id t).const_mul c).smul_const u).const_add p using 1 <;> simp [l]
  have hgd : ∀ t, HasDerivAt (f.homeo ∘ l) ((fderiv ℝ f.homeo (l t)) (c • u)) t := by
    intro t
    exact ((f.smooth.differentiable (by simp)) (l t)).hasFDerivAt.comp_hasDerivAt t (hld t)
  obtain ⟨ε, hε, hfix⟩ := f.germ
  have hnhds : l ⁻¹' ball p ε ∈ 𝓝 (0 : ℝ) := by
    apply hls.continuous.continuousAt.preimage_mem_nhds
    rw [hl0]
    exact ball_mem_nhds p hε
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨f.homeo ∘ l, min 1 (η / 2), c, lt_min zero_lt_one (half_pos hη),
    min_le_left _ _, hc, f.smooth.comp hls, ?_, hf, ?_, ?_, ?_, ?_⟩
  · change f.homeo (l 0) = p
    rw [hl0, f.fixes]
  · intro s hs t ht heq
    have heq' := f.homeo.injective heq
    change p + (c * s) • u = p + (c * t) • u at heq'
    exact (mul_left_cancel₀ hc.ne') ((smul_left_injective ℝ hu) (add_left_cancel heq'))
  · intro t ht hz
    rw [(hgd t).deriv] at hz
    have hzero := homeomorph_fderiv_injective f.homeo f.smooth f.smooth_symm (l t)
    have hh : c • u = 0 := hzero (hz.trans (map_zero _).symm)
    exact (smul_eq_zero.mp hh).elim hc.ne' hu
  · rintro _ ⟨t, ht, rfl⟩
    exact f.mapsTo (hrO (hlball t ht))
  · intro t ht
    change f.homeo (l t) = l t
    apply hfix
    apply hηsub
    change dist t 0 < η
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_right 1 (η / 2)).trans_lt (half_lt_self hη))
end ARC
