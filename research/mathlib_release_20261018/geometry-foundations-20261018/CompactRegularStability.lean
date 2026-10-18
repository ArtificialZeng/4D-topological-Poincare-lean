/-
Copyright (c) 2026 Poincare formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Stability of injective linear data at zeros on compact sets

For continuous data `(f, A)` on a compact parameter set, assume that `A x` is
injective whenever `f x = 0`. Uniformly small pointwise perturbations of both
fields preserve this implication. The perturbed fields need not be continuous.
The linear source is finite-dimensional; the normed target need not be
finite-dimensional or complete.
-/

public section

open Set Metric

/-- Injectivity at zeros of continuous data is stable under one uniform
pointwise perturbation bound on a compact parameter set. Neither perturbed
field is required to be continuous. -/
theorem IsCompact.exists_pos_forall_injective_at_zero_of_norm_sub_lt
    {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set X} (hs : IsCompact s) {f : X → F} {A : X → E →L[ℝ] F}
    (hf : ContinuousOn f s) (hA : ContinuousOn A s)
    (hregular : ∀ x ∈ s, f x = 0 → Function.Injective (A x)) :
    ∃ ε > 0, ∀ (g : X → F) (B : X → E →L[ℝ] F),
      (∀ x ∈ s, ‖g x - f x‖ < ε) →
      (∀ x ∈ s, ‖B x - A x‖ < ε) →
      ∀ x ∈ s, g x = 0 → Function.Injective (B x) := by
  let K : Set (F × (E →L[ℝ] F)) := (fun x ↦ (f x, A x)) '' s
  have hK : IsCompact K := hs.image_of_continuousOn (hf.prodMk hA)
  let O : Set (F × (E →L[ℝ] F)) :=
    {p | p.1 ≠ 0} ∪ {p | Function.Injective p.2}
  have hO : IsOpen O :=
    (isClosed_singleton.preimage continuous_fst).isOpen_compl.union
      (ContinuousLinearMap.isOpen_injective.preimage continuous_snd)
  have hKO : K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hz : f x = 0
    · exact Or.inr (hregular x hx hz)
    · exact Or.inl hz
  obtain ⟨ε, hε, hthick⟩ := hK.exists_cthickening_subset_open hO hKO
  refine ⟨ε, hε, ?_⟩
  intro g B hg hB x hx hzero
  have hdist : dist (g x, B x) (f x, A x) ≤ ε := by
    rw [Prod.dist_eq]
    exact max_le (by simpa only [dist_eq_norm] using (hg x hx).le)
      (by simpa only [dist_eq_norm] using (hB x hx).le)
  have hp := hthick (mem_cthickening_of_dist_le (g x, B x) (f x, A x) ε K
    ⟨x, hx, rfl⟩ hdist)
  change g x ≠ 0 ∨ Function.Injective (B x) at hp
  exact hp.resolve_left (fun hn ↦ hn hzero)

/-- For a `C¹` map, injectivity of its derivatives at its zeros on a compact set
persists under simultaneous small value and derivative perturbations there.
No continuity or differentiability assumption is imposed on the perturbed map. -/
theorem IsCompact.exists_pos_forall_injective_fderiv_at_zero_of_norm_sub_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsCompact s) {f : E → F} (hf : ContDiff ℝ 1 f)
    (hregular : ∀ x ∈ s, f x = 0 → Function.Injective (fderiv ℝ f x)) :
    ∃ ε > 0, ∀ g : E → F,
      (∀ x ∈ s, ‖g x - f x‖ < ε) →
      (∀ x ∈ s, ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε) →
      ∀ x ∈ s, g x = 0 → Function.Injective (fderiv ℝ g x) := by
  obtain ⟨ε, hε, hstable⟩ := hs.exists_pos_forall_injective_at_zero_of_norm_sub_lt
    hf.continuous.continuousOn (hf.continuous_fderiv one_ne_zero).continuousOn hregular
  exact ⟨ε, hε, fun g hg hD ↦ hstable g (fderiv ℝ g) hg hD⟩
