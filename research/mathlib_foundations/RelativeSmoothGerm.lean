/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Exact replacement by a local smooth germ

Replace a globally smooth map by a given locally smooth map near one point,
without changing any point where the two original maps agree. The correction
has bounded topological support inside the prescribed open domain. In finite
dimension this support is compact.

Only a smooth bump on the domain is required; the codomain is any real normed
space, of arbitrary dimension. This is an exact cutoff construction, not a
smooth approximation theorem.
-/

@[expose] public section

open Set Filter Function Metric Bornology
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

/-- A smooth scalar multiplier makes a locally smooth map globally smooth
if its topological support lies in the open smoothness domain. No regularity
of the second factor is required outside that domain. -/
theorem ContDiff.smul_of_tsupport_subset {β : E → ℝ} {f : E → F} {O : Set E}
    (hβ : ContDiff ℝ n β) (hO : IsOpen O) (hf : ContDiffOn ℝ n f O)
    (hβO : tsupport β ⊆ O) :
    ContDiff ℝ n (fun x => β x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport β
  · exact hβ.contDiffAt.smul (hf.contDiffAt (hO.mem_nhds (hβO hx)))
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- Replace a global `C^n` map by a prescribed `C^n` germ, with bounded
correction supported in the given open set. Every original agreement point
is preserved, including points outside the local smoothness domain. -/
theorem ContDiff.exists_germ_replacement [HasContDiffBump E]
    {f₀ f₁ : E → F} (hf₀ : ContDiff ℝ n f₀)
    {O : Set E} (hO : IsOpen O) (hf₁ : ContDiffOn ℝ n f₁ O)
    {p : E} (hp : p ∈ O) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[𝓝 p] f₁ ∧
      (∀ x, f₁ x = f₀ x → g x = f₀ x) ∧
      tsupport (fun x => g x - f₀ x) ⊆ O ∧
      IsBounded (tsupport (fun x => g x - f₀ x)) := by
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hp)
  let β : ContDiffBump p := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hs : tsupport β ⊆ O := by
    rw [β.tsupport_eq]
    exact fun x hx => hεO (lt_of_le_of_lt hx (half_lt_self hε))
  let T : E → F := fun x => β x • (f₁ x - f₀ x)
  have hT : ContDiff ℝ n T :=
    β.contDiff.smul_of_tsupport_subset hO (hf₁.sub hf₀.contDiffOn) hs
  let g : E → F := fun x => f₀ x + T x
  have hdiff : (fun x => g x - f₀ x) = T := by
    funext x
    simp only [g, add_sub_cancel_left]
  have hsupport : tsupport (fun x => g x - f₀ x) ⊆ tsupport β := by
    rw [hdiff]
    exact tsupport_smul_subset_left β (fun x => f₁ x - f₀ x)
  refine ⟨g, hf₀.add hT, ?_, ?_, hsupport.trans hs, ?_⟩
  · filter_upwards [β.eventuallyEq_one] with x hx
    change f₀ x + β x • (f₁ x - f₀ x) = f₁ x
    rw [hx, Pi.one_apply, one_smul, add_sub_cancel]
  · intro x hx
    change f₀ x + β x • (f₁ x - f₀ x) = f₀ x
    rw [hx, sub_self, smul_zero, add_zero]
  · exact (isBounded_closedBall (x := p) (r := β.rOut)).subset
      (hsupport.trans_eq β.tsupport_eq)

/-- In finite dimension the correction in exact germ replacement can be
chosen compactly supported. The codomain need not be finite dimensional. -/
theorem ContDiff.exists_compactlySupported_germ_replacement
    [HasContDiffBump E] [FiniteDimensional ℝ E]
    {f₀ f₁ : E → F} (hf₀ : ContDiff ℝ n f₀)
    {O : Set E} (hO : IsOpen O) (hf₁ : ContDiffOn ℝ n f₁ O)
    {p : E} (hp : p ∈ O) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[𝓝 p] f₁ ∧
      (∀ x, f₁ x = f₀ x → g x = f₀ x) ∧
      tsupport (fun x => g x - f₀ x) ⊆ O ∧
      HasCompactSupport (fun x => g x - f₀ x) := by
  obtain ⟨g, hg, hgp, heq, hs, hb⟩ := hf₀.exists_germ_replacement hO hf₁ hp
  exact ⟨g, hg, hgp, heq, hs,
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) hb⟩

/-- A relative-set formulation: if the local map agrees with the baseline
on a set inside its smoothness domain, the global replacement fixes the
entire set. -/
theorem ContDiff.exists_germ_replacement_relative [HasContDiffBump E]
    {f₀ f₁ : E → F} (hf₀ : ContDiff ℝ n f₀)
    {O Z : Set E} (hO : IsOpen O) (hf₁ : ContDiffOn ℝ n f₁ O)
    (hZ : EqOn f₁ f₀ (O ∩ Z)) {p : E} (hp : p ∈ O) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[𝓝 p] f₁ ∧ EqOn g f₀ Z ∧
      tsupport (fun x => g x - f₀ x) ⊆ O ∧
      IsBounded (tsupport (fun x => g x - f₀ x)) := by
  obtain ⟨g, hg, hgp, heq, hs, hb⟩ := hf₀.exists_germ_replacement hO hf₁ hp
  refine ⟨g, hg, hgp, ?_, hs, hb⟩
  intro x hx
  by_cases hxO : x ∈ O
  · exact heq x (hZ ⟨hxO, hx⟩)
  · have hxS : x ∉ tsupport (fun y => g y - f₀ y) := fun h => hxO (hs h)
    have hz : (fun y => g y - f₀ y) x = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => g y - f₀ y) hxS
    exact sub_eq_zero.mp hz
