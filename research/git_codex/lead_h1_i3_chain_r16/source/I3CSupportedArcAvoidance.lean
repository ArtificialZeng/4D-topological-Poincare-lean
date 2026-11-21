import I5XCollarLocalAvoidance

noncomputable section
set_option autoImplicit false
open Set Function Metric MeasureTheory Topology

namespace Poincare4D.H1.Handle.I3C

/-- One chart modification of an anchored arc. The cutoff can already
be zero on the fixed tip intervals, while its positive compact part
misses the finite family of old chart reads. -/
theorem small_supported_translation_avoids_finite_arcs
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hDim : 2 < Module.finrank ℝ E) {k : ℕ}
    {S : Set ℝ} {T : Fin k → Set ℝ} (hS : IsCompact S) (hT : ∀ j, IsCompact (T j))
    {f : ℝ → E} {g : Fin k → ℝ → E} {χ : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f S) (hg : ∀ j, DifferentiableOn ℝ (g j) (T j))
    (hχ : DifferentiableOn ℝ χ S) (hNonzero : ∀ x ∈ S, χ x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : E, ‖a‖ < ε ∧
      (∀ j x, x ∈ S → ∀ y ∈ T j, f x + χ x • a ≠ g j y) ∧
      (∀ x, χ x = 0 → f x + χ x • a = f x) := by
  let d (j : Fin k) (z : ℝ × ℝ) := (χ z.1)⁻¹ • (g j z.2 - f z.1)
  let A (j : Fin k) := d j '' (S ×ˢ T j)
  have hDiff (j : Fin k) : DifferentiableOn ℝ (d j) (S ×ˢ T j) := by
    have hχ' := hχ.comp (differentiableOn_fst : DifferentiableOn ℝ Prod.fst (S ×ˢ T j))
      (fun _ hz => hz.1)
    have hs : DifferentiableOn ℝ (Prod.snd : ℝ × ℝ → ℝ) (S ×ˢ T j) := differentiableOn_snd
    have hp : DifferentiableOn ℝ (Prod.fst : ℝ × ℝ → ℝ) (S ×ˢ T j) := differentiableOn_fst
    have hg' := (hg j).comp hs (fun _ hz => hz.2)
    have hf' := hf.comp hp (fun _ hz => hz.1)
    exact (hχ'.inv (fun _ hz => hNonzero _ hz.1)).smul (hg'.sub hf')
  have hOpen (j : Fin k) : IsOpen (A j)ᶜ :=
    ((hS.prod (hT j)).image_of_continuousOn (hDiff j).continuousOn).isClosed.isOpen_compl
  have hDense (j : Fin k) : Dense (A j)ᶜ := by
    apply (hDiff j).dense_compl_image_of_dimH_lt_finrank
    have h := dimH_mono (subset_univ (S ×ˢ T j))
    rw [Real.dimH_univ_eq_finrank] at h
    have h₂ : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ E := by
      simpa [Module.finrank_prod] using hDim
    exact h.trans_lt (by exact_mod_cast h₂)
  have hAll : Dense (⋂ j, (A j)ᶜ) := dense_iInter_of_isOpen hOpen hDense
  obtain ⟨a,ha,hA⟩ := hAll.inter_open_nonempty (ball 0 ε) isOpen_ball ⟨0,mem_ball_self hε⟩
  refine ⟨a,mem_ball_zero_iff.mp ha,?_,fun x hx => by rw [hx,zero_smul,add_zero]⟩
  intro j x hx y hy he
  apply mem_iInter.mp hA j
  refine ⟨(x,y),⟨hx,hy⟩,?_⟩
  change (χ x)⁻¹ • (g j y - f x) = a
  rw [← he,add_sub_cancel_left,inv_smul_smul₀ (hNonzero x hx)]

/-- The constant-cutoff case is supplied by the accepted I5 chart result. -/
theorem small_level_translation_of_accepted_circle_patch
    {k : ℕ} {S : Set ℝ} {T : Fin k → Set ℝ} (hS : IsCompact S)
    (hT : ∀ j, IsCompact (T j)) {f : ℝ → (Fin 4 → ℝ)} {g : Fin k → ℝ → (Fin 4 → ℝ)}
    (hf : DifferentiableOn ℝ f S) (hg : ∀ j, DifferentiableOn ℝ (g j) (T j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin 4 → ℝ, ‖a‖ < ε ∧
      ∀ j x, x ∈ S → ∀ y ∈ T j, f x + a ≠ g j y :=
  I5X.small_level_translation_avoids_finite_curves hS hT hf hg hε

end Poincare4D.H1.Handle.I3C
