import WhitneyGeneralPosition

/-! Relative general position against finitely many actual compact surface
patches in a common ambient chart. A single perturbation works for all of
them. No globally proper parametrization of a local surface patch is needed.
The equal-dimensional Jacobian/Sard argument has the provenance recorded in
WhitneyGeneralPosition.lean. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.WhitneyFinitePatchPosition
open Set Filter Metric Topology MeasureTheory
open WhitneyGeneralPosition
open scoped ContDiff

theorem ae_regular_values {F : Ambient → Ambient} (hF : Differentiable ℝ F) :
    ∀ᵐ v ∂Measure.addHaar, ∀ p, F p = v → Function.Bijective (fderiv ℝ F p) := by
  let S : Set Ambient := {p | (fderiv ℝ F p).det = 0}
  have hnull : Measure.addHaar (F '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar
      (fun p _ => (hF p).hasFDerivAt.hasFDerivWithinAt) (fun _ hp => hp)
  have hae : ∀ᵐ v ∂Measure.addHaar, v ∉ F '' S := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hnull
  filter_upwards [hae] with v hv
  intro p hp
  have hdet : (fderiv ℝ F p).det ≠ 0 := fun h => hv ⟨p,h,hp⟩
  have hker : (fderiv ℝ F p).ker = ⊥ := by
    by_contra h
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hi : Function.Injective (fderiv ℝ F p) := LinearMap.ker_eq_bot.mp hker
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem dense_common_regular_values {ι : Type*} [Countable ι]
    (F : ι → Ambient → Ambient) (hF : ∀ i, Differentiable ℝ (F i)) :
    Dense {v | ∀ i p, F i p = v → Function.Bijective (fderiv ℝ (F i) p)} := by
  apply Measure.dense_of_ae (μ := Measure.addHaar)
  exact ae_all_iff.mpr (fun i => ae_regular_values (hF i))

theorem finite_regular_fiber_on (F : Ambient → Ambient) (hF : ContDiff ℝ 1 F)
    {A : Set Ambient} (hA : IsCompact A) (v : Ambient)
    (hreg : ∀ p ∈ A, F p = v → Function.Bijective (fderiv ℝ F p)) :
    {p | p ∈ A ∧ F p = v}.Finite := by
  let S : Set Ambient := {p | p ∈ A ∧ F p = v}
  have hS : IsCompact S := hA.inter_right (isClosed_singleton.preimage hF.continuous)
  have hSd : IsDiscrete S := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro p hp
    let L : Ambient ≃L[ℝ] Ambient :=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ F p).toLinearMap (hreg p hp.1 hp.2).1).toContinuousLinearEquiv
    have hd : HasStrictFDerivAt F (L : Ambient →L[ℝ] Ambient) p :=
      hF.contDiffAt.hasStrictFDerivAt' ((hF.differentiable (by norm_num) p).hasFDerivAt) (by norm_num)
    let e := hd.toOpenPartialHomeomorph F
    have hpE : p ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
    refine ⟨e.source,e.open_source,?_⟩
    ext q
    constructor
    · rintro ⟨hqE,hq⟩
      exact e.injOn hqE hpE (hq.2.trans hp.2.symm)
    · intro hq
      have hqp : q = p := hq
      subst q
      exact ⟨hpE,hp⟩
  exact hS.finite hSd

/-- A simultaneous perturbation against the entire finite list of compact
source patches. Full-time immersion includes the cutoff transition region. -/
theorem exists_relative_regular_patch_position {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient) (ρ : ℂ → ℝ)
    (hδ : ContDiff ℝ ∞ δ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hρ : ContDiff ℝ ∞ ρ)
    (hsupp : HasCompactSupport ρ) {S : Set ℂ} (hsuppS : tsupport ρ ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    {K : Set ℂ} (hK : IsCompact K) (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i))
    (hplateau : ∀ z ∈ K, ρ =ᶠ[𝓝 z] (fun _ => 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Ambient, ‖v‖ < ε ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => homotopy δ ρ v p.1 p.2) ∧
      (∀ t z, z ∈ S → Function.Injective (fderiv ℝ (homotopy δ ρ v t) z)) ∧
      (∀ t ≤ 0, ∀ z, homotopy δ ρ v t z = δ z) ∧
      (∀ t ≥ 1, ∀ z, homotopy δ ρ v t z = perturb δ ρ v z) ∧
      (∀ t z, ρ z = 0 → homotopy δ ρ v t z = δ z) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ p.2 ∈ L i ∧ homotopy δ ρ v 1 p.1 = f i p.2}.Finite) ∧
      ∀ i p, p.1 ∈ K → homotopy δ ρ v 1 p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference (homotopy δ ρ v 1) (f i)) p) := by
  obtain ⟨η,hη,hsmall⟩ := exists_small_immersion_perturbations δ ρ hδ hρ hsupp hsuppS himm
  have hD (i : ι) : ContDiff ℝ ∞ (difference δ (f i)) :=
    (hδ.comp contDiff_fst).sub ((hf i).comp contDiff_snd)
  obtain ⟨v,hvreg,hv⟩ := (dense_common_regular_values (fun i => difference δ (f i))
    (fun i => (hD i).differentiable (by simp))).exists_mem_open isOpen_ball
      (nonempty_ball.mpr (lt_min hε hη) : (ball (0 : Ambient) (min ε η)).Nonempty)
  have hvnorm : ‖v‖ < min ε η := mem_ball_zero_iff.mp hv
  have hfinal : homotopy δ ρ v 1 = perturb δ ρ v := by
    funext z
    simp only [homotopy,Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 1),one_smul]
  have hp (z : ℂ) (hz : z ∈ K) : perturb δ ρ v z = δ z - v := by
    simp only [perturb,(hplateau z hz).self_of_nhds,one_smul]
  refine ⟨v,hvnorm.trans_le (min_le_left _ _),?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hδ.comp contDiff_snd).sub ((hρ.comp contDiff_snd).smul
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const))
  · intro t z hzS
    apply hsmall _ _ z hzS
    have ht : ‖Real.smoothTransition t • v‖ ≤ ‖v‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)
    exact ht.trans_lt (hvnorm.trans_le (min_le_right _ _))
  · intro t ht z
    simp only [homotopy,perturb,Real.smoothTransition.zero_of_nonpos ht,zero_smul,smul_zero,sub_zero]
  · intro t ht z
    simp only [homotopy,Real.smoothTransition.one_of_one_le ht,one_smul]
  · intro t z hz
    simp only [homotopy,perturb,hz,zero_smul,sub_zero]
  · intro i
    have hfin := finite_regular_fiber_on (difference δ (f i)) ((hD i).of_le (by simp))
      (hK.prod (hL i)) v (fun p _ he => hvreg i p he)
    apply hfin.subset
    rintro p ⟨hpK,hpL,he⟩
    refine ⟨⟨hpK,hpL⟩,?_⟩
    rw [hfinal,hp p.1 hpK] at he
    dsimp [difference]
    rw [← he]
    abel
  · intro i p hpK he
    rw [hfinal] at he ⊢
    have hDv : difference δ (f i) p = v := by
      rw [hp p.1 hpK] at he
      dsimp [difference]
      rw [← he]
      abel
    have hevent : difference (perturb δ ρ v) (f i) =ᶠ[𝓝 p]
        (fun q => difference δ (f i) q-v) := by
      filter_upwards [(hplateau p.1 hpK).comp_tendsto continuous_fst.continuousAt] with q hq
      change ρ q.1 = 1 at hq
      simp only [difference,perturb,hq,one_smul]
      abel
    rw [hevent.fderiv_eq,((hD i).differentiable (by simp) p).hasFDerivAt.sub_const v |>.fderiv]
    exact hvreg i p hDv

end Poincare4D.CoreReembedding.WhitneyFinitePatchPosition
