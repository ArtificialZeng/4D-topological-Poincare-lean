/-
Copyright (c) 2026 Poincare formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import CompactRegularStability
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Stability of self-coincidences on compact source pairs

Changing both evaluations of the same map changes its coincidence derivative
by at most the sum of the derivative errors at the two source points. Hence
injectivity of the coincidence derivative at zeros persists under small C1
perturbations on the two projections of a compact pair set.
-/

public section

open Set

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative error of the self-coincidence map is bounded by the sum
of the errors at its two source points. No finite-dimensionality is needed. -/
theorem norm_fderiv_prod_self_sub_self_le {f g : E → F} (p : E × E)
    (hf₁ : DifferentiableAt ℝ f p.1) (hg₁ : DifferentiableAt ℝ g p.1)
    (hf₂ : DifferentiableAt ℝ f p.2) (hg₂ : DifferentiableAt ℝ g p.2) :
    ‖fderiv ℝ (fun q : E × E ↦ g q.1 - g q.2) p -
      fderiv ℝ (fun q : E × E ↦ f q.1 - f q.2) p‖ ≤
      ‖fderiv ℝ g p.1 - fderiv ℝ f p.1‖ +
        ‖fderiv ℝ g p.2 - fderiv ℝ f p.2‖ := by
  change ‖fderiv ℝ (g ∘ Prod.fst - g ∘ Prod.snd) p -
    fderiv ℝ (f ∘ Prod.fst - f ∘ Prod.snd) p‖ ≤ _
  rw [((hg₁.hasFDerivAt.comp p hasFDerivAt_fst).sub
    (hg₂.hasFDerivAt.comp p hasFDerivAt_snd)).fderiv,
    ((hf₁.hasFDerivAt.comp p hasFDerivAt_fst).sub
    (hf₂.hasFDerivAt.comp p hasFDerivAt_snd)).fderiv]
  have he : ((fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ E E) -
      (fderiv ℝ g p.2).comp (ContinuousLinearMap.snd ℝ E E)) -
      ((fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ E E) -
      (fderiv ℝ f p.2).comp (ContinuousLinearMap.snd ℝ E E)) =
      (fderiv ℝ g p.1 - fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ E E) -
        (fderiv ℝ g p.2 - fderiv ℝ f p.2).comp (ContinuousLinearMap.snd ℝ E E) := by
    apply ContinuousLinearMap.ext
    intro q
    change (fderiv ℝ g p.1 q.1 - fderiv ℝ g p.2 q.2) -
      (fderiv ℝ f p.1 q.1 - fderiv ℝ f p.2 q.2) =
      (fderiv ℝ g p.1 q.1 - fderiv ℝ f p.1 q.1) -
        (fderiv ℝ g p.2 q.2 - fderiv ℝ f p.2 q.2)
    abel
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · apply ((fderiv ℝ g p.1 - fderiv ℝ f p.1).comp
      (ContinuousLinearMap.fst ℝ E E)).opNorm_le_bound (norm_nonneg _)
    intro q
    exact ((fderiv ℝ g p.1 - fderiv ℝ f p.1).le_opNorm q.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg _))
  · apply ((fderiv ℝ g p.2 - fderiv ℝ f p.2).comp
      (ContinuousLinearMap.snd ℝ E E)).opNorm_le_bound (norm_nonneg _)
    intro q
    exact ((fderiv ℝ g p.2 - fderiv ℝ f p.2).le_opNorm q.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le q) (norm_nonneg _))

/-- Self-coincidence regularity on a compact source-pair set persists under
small value and derivative changes at both projections. The perturbed map is
only required to be differentiable at those projected points. The target may
be infinite-dimensional and need not be complete. -/
theorem IsCompact.exists_pos_forall_injective_fderiv_self_coincidence_of_norm_sub_lt
    [FiniteDimensional ℝ E] {s : Set (E × E)} (hs : IsCompact s)
    {f : E → F} (hf : ContDiff ℝ 1 f)
    (hregular : ∀ p ∈ s, f p.1 = f p.2 →
      Function.Injective (fderiv ℝ (fun q : E × E ↦ f q.1 - f q.2) p)) :
    ∃ ε > 0, ∀ g : E → F,
      (∀ p ∈ s, DifferentiableAt ℝ g p.1 ∧ DifferentiableAt ℝ g p.2) →
      (∀ p ∈ s, ‖g p.1 - f p.1‖ < ε ∧ ‖g p.2 - f p.2‖ < ε) →
      (∀ p ∈ s, ‖fderiv ℝ g p.1 - fderiv ℝ f p.1‖ < ε ∧
        ‖fderiv ℝ g p.2 - fderiv ℝ f p.2‖ < ε) →
      ∀ p ∈ s, g p.1 = g p.2 →
        Function.Injective (fderiv ℝ (fun q : E × E ↦ g q.1 - g q.2) p) := by
  have hdiff : ContDiff ℝ 1 (fun q : E × E ↦ f q.1 - f q.2) :=
    (hf.comp contDiff_fst).sub (hf.comp contDiff_snd)
  obtain ⟨η, hη, hstable⟩ := hs.exists_pos_forall_injective_fderiv_at_zero_of_norm_sub_lt
    hdiff (fun p hp he ↦ hregular p hp (sub_eq_zero.mp he))
  refine ⟨η / 2, half_pos hη, ?_⟩
  intro g hg hvalue hderiv p hp he
  apply hstable (fun q : E × E ↦ g q.1 - g q.2) ?_ ?_ p hp (sub_eq_zero.mpr he)
  · intro q hq
    have heq : (g q.1 - g q.2) - (f q.1 - f q.2) =
        (g q.1 - f q.1) - (g q.2 - f q.2) := by abel
    rw [heq]
    have hb := add_lt_add (hvalue q hq).1 (hvalue q hq).2
    exact (norm_sub_le _ _).trans_lt (by linarith)
  · intro q hq
    have hb := norm_fderiv_prod_self_sub_self_le q
      (hf.differentiable one_ne_zero q.1) (hg q hq).1
      (hf.differentiable one_ne_zero q.2) (hg q hq).2
    have he := add_lt_add (hderiv q hq).1 (hderiv q hq).2
    exact hb.trans_lt (by linarith)
