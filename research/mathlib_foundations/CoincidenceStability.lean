module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import CompactRegularStability

/-!
# Stability of coincidences on compact source pairs

Perturbing one map changes the derivative of its coincidence map by no more
than the derivative perturbation itself. The product carries its usual maximum
norm. This is used to preserve regular coincidences during a subsequent
perturbation that arranges self-intersections.
-/

public section

open Set

variable {E G F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Changing the first map in a coincidence problem changes its product-source
derivative by at most the derivative change of that first map. -/
theorem norm_fderiv_prod_sub_sub_le {f g : E → F} {h : G → F} (p : E × G)
    (hf : DifferentiableAt ℝ f p.1) (hg : DifferentiableAt ℝ g p.1)
    (hh : DifferentiableAt ℝ h p.2) :
    ‖fderiv ℝ (fun q : E × G ↦ g q.1 - h q.2) p -
      fderiv ℝ (fun q : E × G ↦ f q.1 - h q.2) p‖ ≤
      ‖fderiv ℝ g p.1 - fderiv ℝ f p.1‖ := by
  change ‖fderiv ℝ (g ∘ Prod.fst - h ∘ Prod.snd) p -
    fderiv ℝ (f ∘ Prod.fst - h ∘ Prod.snd) p‖ ≤ _
  rw [((hg.hasFDerivAt.comp p hasFDerivAt_fst).sub
    (hh.hasFDerivAt.comp p hasFDerivAt_snd)).fderiv,
    ((hf.hasFDerivAt.comp p hasFDerivAt_fst).sub
    (hh.hasFDerivAt.comp p hasFDerivAt_snd)).fderiv]
  have he : ((fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ E G) -
      (fderiv ℝ h p.2).comp (ContinuousLinearMap.snd ℝ E G)) -
      ((fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ E G) -
      (fderiv ℝ h p.2).comp (ContinuousLinearMap.snd ℝ E G)) =
      (fderiv ℝ g p.1 - fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ E G) := by
    apply ContinuousLinearMap.ext
    intro q
    change (fderiv ℝ g p.1 q.1 - fderiv ℝ h p.2 q.2) -
      (fderiv ℝ f p.1 q.1 - fderiv ℝ h p.2 q.2) =
      fderiv ℝ g p.1 q.1 - fderiv ℝ f p.1 q.1
    abel
  rw [he]
  apply ((fderiv ℝ g p.1 - fderiv ℝ f p.1).comp
    (ContinuousLinearMap.fst ℝ E G)).opNorm_le_bound (norm_nonneg _)
  intro q
  exact ((fderiv ℝ g p.1 - fderiv ℝ f p.1).le_opNorm q.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg _))

/-- Regular coincidences on a compact set of source pairs persist when one
map is perturbed in both value and derivative. Closeness is needed only at
the first projections of that compact pair set. -/
theorem IsCompact.exists_pos_forall_injective_fderiv_coincidence_of_norm_sub_lt
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    {s : Set (E × G)} (hs : IsCompact s) {f : E → F} {h : G → F}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hregular : ∀ p ∈ s, f p.1 = h p.2 →
      Function.Injective (fderiv ℝ (fun q : E × G ↦ f q.1 - h q.2) p)) :
    ∃ ε > 0, ∀ g : E → F,
      (∀ p ∈ s, DifferentiableAt ℝ g p.1) →
      (∀ p ∈ s, ‖g p.1 - f p.1‖ < ε) →
      (∀ p ∈ s, ‖fderiv ℝ g p.1 - fderiv ℝ f p.1‖ < ε) →
      ∀ p ∈ s, g p.1 = h p.2 →
        Function.Injective (fderiv ℝ (fun q : E × G ↦ g q.1 - h q.2) p) := by
  have hdiff : ContDiff ℝ 1 (fun q : E × G ↦ f q.1 - h q.2) :=
    (hf.comp contDiff_fst).sub (hh.comp contDiff_snd)
  obtain ⟨ε, hε, hstable⟩ := hs.exists_pos_forall_injective_fderiv_at_zero_of_norm_sub_lt
    hdiff (fun p hp he ↦ hregular p hp (sub_eq_zero.mp he))
  refine ⟨ε, hε, ?_⟩
  intro g hg hvalue hderiv
  apply fun p hp he ↦ hstable (fun q : E × G ↦ g q.1 - h q.2) ?_ ?_ p hp
    (sub_eq_zero.mpr he)
  · intro p hp
    have he : (g p.1 - h p.2) - (f p.1 - h p.2) = g p.1 - f p.1 := by abel
    simpa only [he] using hvalue p hp
  · intro p hp
    exact (norm_fderiv_prod_sub_sub_le p (hf.differentiable one_ne_zero p.1)
      (hg p hp) (hh.differentiable one_ne_zero p.2)).trans_lt (hderiv p hp)
