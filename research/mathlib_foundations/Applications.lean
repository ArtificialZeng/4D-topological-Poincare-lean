module

public import CompactImmersion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.RCLike.Lemmas

/-!
# Consumers of the reusable immersion estimates

This file recovers the compact-disk perturbation interface needed by the
four-dimensional project, using only the general foundation and Mathlib.
It is an application file, not a proposed new Mathlib module.
-/

public section

open Set Metric

namespace FoundationApplications

/-- The disk interface used to keep a relative self-transverse perturbation
immersed and to ensure all its distinct self-coincidences lie away from the
diagonal. Only `C¹` regularity is needed, and the radius need not be positive. -/
theorem exists_uniform_self_separation (f : ℂ → ℂ × ℂ) (hf : ContDiff ℝ 1 f) (R : ℝ)
    (hinj : ∀ z ∈ closedBall (0 : ℂ) R, Function.Injective (fderiv ℝ f z)) :
    ∃ ε > 0, ∃ r > 0, ∀ g : ℂ → ℂ × ℂ, ContDiff ℝ 1 g →
      (∀ z ∈ closedBall (0 : ℂ) R, ‖fderiv ℝ g z - fderiv ℝ f z‖ < ε) →
      (∀ z ∈ closedBall (0 : ℂ) R, Function.Injective (fderiv ℝ g z)) ∧
      ∀ x ∈ closedBall (0 : ℂ) R, ∀ y ∈ closedBall (0 : ℂ) R,
        x ≠ y → g x = g y → r ≤ dist x y := by
  have hD : ContinuousOn (fderiv ℝ f) (closedBall (0 : ℂ) R) :=
    (hf.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨ε, hε, hstable⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_pos_forall_injective_of_norm_sub_lt hD hinj
  obtain ⟨η, hη, r, hr, hsep⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_pos_self_separation_of_fderiv_injective
      (convex_closedBall _ _) hD hinj
  refine ⟨min ε η, lt_min hε hη, r, hr, ?_⟩
  intro g hg hclose
  exact ⟨hstable (fderiv ℝ g) (fun z hz ↦ (hclose z hz).trans_le (min_le_left _ _)),
    hsep g (fun z _ ↦ hg.differentiable one_ne_zero z)
      (fun z hz ↦ (hclose z hz).trans_le (min_le_right _ _))⟩

end FoundationApplications
