import GPLTransport
import GPLStable

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global

/-- Smooth chart expressions near a compact piece admit global smooth
extensions agreeing on a neighbourhood of every point of that piece. -/
theorem extend_near_compact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K U : Set V} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (f : V → E) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : V → E, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, F =ᶠ[nhds x] f := by
  obtain ⟨V₁, hV₁, hKV₁, hV₁U, hV₁c⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨V₂, hV₂, hV₁V₂, hV₂U, _⟩ := exists_open_between_and_isCompact_closure hV₁c hU hV₁U
  obtain ⟨ψ, hψ, _, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff hV₂
    isClosed_closure hV₁V₂ (n := (⊤ : ℕ∞))
  have hts : tsupport ψ ⊆ U := by rw [tsupport, hsupp]; exact hV₂U
  refine ⟨fun x => ψ x • f x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hψ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hx0 : x ∉ tsupport ψ := fun h => hx (hts h)
      apply (contDiff_const : ContDiff ℝ ∞ (fun _ : V => (0 : E))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx0] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · intro x hx
    filter_upwards [hV₁.mem_nhds (hKV₁ hx)] with y hy
    rw [(hone y).mp (subset_closure hy), one_smul]

/-- A tube around the compact zero-parameter fibre gives a uniform parameter
neighbourhood. Only pointwise continuity along that fibre is required. -/
theorem uniform_parameter_neighbourhood {P Q V : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] [NormedAddCommGroup V]
    (p₀ : P) {K : Set Q} (hK : IsCompact K) (G : P × Q → V)
    (hG : ∀ x ∈ K, ContinuousAt G (p₀, x)) (hzero : ∀ x ∈ K, G (p₀, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U, ∀ x ∈ K, ‖G (p, x)‖ < ε := by
  let W : Set (P × Q) := interior {p | ‖G p‖ < ε}
  have hW : ({p₀} : Set P) ×ˢ K ⊆ W := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have he : p = p₀ := mem_singleton_iff.mp hp
    subst p
    apply mem_interior_iff_mem_nhds.mpr
    have hball : {y : V | ‖y‖ < ε} ∈ nhds (G (p₀, x)) := by
      rw [hzero x hx]
      have he : {y : V | ‖y‖ < ε} = ball 0 ε := by ext y; exact mem_ball_zero_iff.symm
      rw [he]
      exact isOpen_ball.mem_nhds (mem_ball_self hε)
    exact (hG x hx).eventually hball
  obtain ⟨U, T, hU, _, hpU, hKT, hUT⟩ := generalized_tube_lemma (isCompact_singleton (x := p₀))
    hK isOpen_interior hW
  refine ⟨U, hU, hpU (mem_singleton _), ?_⟩
  intro p hp x hx
  have hmem : (p, x) ∈ interior {q : P × Q | ‖G q‖ < ε} := hUT ⟨hp, hKT hx⟩
  have hout : (p, x) ∈ {q : P × Q | ‖G q‖ < ε} := interior_subset hmem
  exact hout

/-- Actual C¹ parameter control for a jointly smooth coordinate family.
This is the uniform smallness input needed to apply c1_sheet_stability. -/
theorem uniform_c1_near_zero (F : E × ℂ → E) (hF : ContDiff ℝ ∞ F)
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : E, ‖v‖ < δ → ∀ z ∈ K,
      ‖F (v, z) - F (0, z)‖ < ε ∧
      ‖fderiv ℝ (fun x => F (v, x)) z - fderiv ℝ (fun x => F (0, x)) z‖ < ε := by
  let D : E × ℂ → ℂ →L[ℝ] E := fun p => fderiv ℝ (fun x => F (p.1, x)) p.2
  have hslice (v : E) (z : ℂ) : fderiv ℝ (fun x => F (v, x)) z =
      (fderiv ℝ F (v, z)).comp (ContinuousLinearMap.inr ℝ E ℂ) := by
    have hd := (hF.differentiable (by simp) (v, z)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) v z)
    exact hd.fderiv
  have hD : Continuous D := by
    have hc := (hF.continuous_fderiv (by simp)).clm_comp_const (ContinuousLinearMap.inr ℝ E ℂ)
    simpa only [D, hslice, Prod.eta] using hc
  let G : E × ℂ → E × (ℂ →L[ℝ] E) :=
    fun p => (F p - F (0, p.2), D p - D (0, p.2))
  have hG : Continuous G :=
    (hF.continuous.sub (hF.continuous.comp (continuous_const.prodMk continuous_snd))).prodMk
      (hD.sub (hD.comp (continuous_const.prodMk continuous_snd)))
  obtain ⟨U, hU, h0, hbound⟩ := uniform_parameter_neighbourhood (0 : E) hK G
    (fun _ _ => hG.continuousAt) (fun _ _ => by simp [G]) hε
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  refine ⟨δ, hδ, fun v hv z hz => ?_⟩
  have hh := hbound v (hδU (mem_ball_zero_iff.mpr hv)) z hz
  change max ‖F (v, z) - F (0, z)‖ ‖D (v, z) - D (0, z)‖ < ε at hh
  exact max_lt_iff.mp hh

/-- The same uniform C¹ estimate requires smoothness only on an OPEN
neighbourhood of the compact zero-parameter fibre, as chart transitions give. -/
theorem uniform_c1_local (F : E × ℂ → E) {Ω : Set (E × ℂ)} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) {K : Set ℂ} (hK : IsCompact K)
    (h0 : ({0} : Set E) ×ˢ K ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : E, ‖v‖ < δ → ∀ z ∈ K,
      ‖F (v, z) - F (0, z)‖ < ε ∧
      ‖fderiv ℝ (fun x => F (v, x)) z - fderiv ℝ (fun x => F (0, x)) z‖ < ε := by
  obtain ⟨G, hG, heq⟩ := extend_near_compact ((isCompact_singleton (x := (0 : E))).prod hK) hΩ h0 F hF
  have hfibre : ({0} : Set E) ×ˢ K ⊆ interior {p | G p = F p} := by
    intro p hp
    exact mem_interior_iff_mem_nhds.mpr (heq p hp)
  obtain ⟨U, V, hU, _, h0U, hKV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : E))) hK isOpen_interior hfibre
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0U (mem_singleton _)))
  obtain ⟨s, hs, hbound⟩ := uniform_c1_near_zero G hG hK hε
  refine ⟨min r s, lt_min hr hs, fun v hv z hz => ?_⟩
  have hvU := hrU (mem_ball_zero_iff.mpr (hv.trans_le (min_le_left _ _)))
  have hloc : G =ᶠ[nhds (v, z)] F := mem_interior_iff_mem_nhds.mp (hUV ⟨hvU, hKV hz⟩)
  have hloc0 := heq (0, z) ⟨mem_singleton _, hz⟩
  have he : (fun x => G (v, x)) =ᶠ[nhds z] (fun x => F (v, x)) :=
    hloc.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have he0 : (fun x => G (0, x)) =ᶠ[nhds z] (fun x => F (0, x)) :=
    hloc0.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hd : fderiv ℝ (fun x => G (v, x)) z = fderiv ℝ (fun x => F (v, x)) z := he.fderiv_eq
  have hd0 : fderiv ℝ (fun x => G (0, x)) z = fderiv ℝ (fun x => F (0, x)) z := he0.fderiv_eq
  have hb := hbound v (hv.trans_le (min_le_right _ _)) z hz
  rwa [hloc.self_of_nhds, hloc0.self_of_nhds, hd, hd0] at hb

end Poincare4D.GPL.Global
