/-
Copyright (c) 2026 Poincare formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact stability of mixed triple avoidance

A continuous nonzero field on a compact parameter set stays nonzero under one
uniform pointwise perturbation bound. Applying this to two differences proves
stability of mixed triple avoidance when the same map is changed at two sources.
No derivative or continuity assumption is required on the perturbed map.
-/

public section

open Set Metric

/-- A continuous field which is nonzero on a compact set stays nonzero there
under sufficiently small pointwise perturbations. -/
theorem IsCompact.exists_pos_forall_ne_zero_of_norm_sub_lt
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {s : Set X} (hs : IsCompact s) {f : X → F}
    (hf : ContinuousOn f s) (hne : ∀ x ∈ s, f x ≠ 0) :
    ∃ ε > 0, ∀ g : X → F, (∀ x ∈ s, ‖g x - f x‖ < ε) →
      ∀ x ∈ s, g x ≠ 0 := by
  have hK : IsCompact (f '' s) := hs.image_of_continuousOn hf
  have hKO : f '' s ⊆ ({0} : Set F)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hne x hx
  obtain ⟨ε, hε, hthick⟩ :=
    hK.exists_cthickening_subset_open isClosed_singleton.isOpen_compl hKO
  refine ⟨ε, hε, ?_⟩
  intro g hg x hx
  apply hthick
  apply mem_cthickening_of_dist_le (g x) (f x) ε (f '' s) ⟨x, hx, rfl⟩
  simpa only [dist_eq_norm] using (hg x hx).le

/-- If two source values of a map never both coincide with a third fixed map
on a compact triple region, this remains true under uniformly small changes
of those two values. The same perturbed map is used at both source points. -/
theorem IsCompact.exists_pos_forall_not_coincidence_triple_of_norm_sub_lt
    {E G F : Type*} [TopologicalSpace E] [TopologicalSpace G]
    [NormedAddCommGroup F]
    {T : Set ((E × E) × G)} (hT : IsCompact T)
    {δ : E → F} {f : G → F} (hδ : Continuous δ) (hf : Continuous f)
    (havoid : ∀ p ∈ T, ¬(δ p.1.1 = f p.2 ∧ δ p.1.2 = f p.2)) :
    ∃ ε > 0, ∀ g : E → F,
      (∀ p ∈ T, ‖g p.1.1 - δ p.1.1‖ < ε) →
      (∀ p ∈ T, ‖g p.1.2 - δ p.1.2‖ < ε) →
      ∀ p ∈ T, ¬(g p.1.1 = f p.2 ∧ g p.1.2 = f p.2) := by
  let D : (E × E) × G → F × F :=
    fun p ↦ (δ p.1.1 - f p.2, δ p.1.2 - f p.2)
  have hD : Continuous D :=
    ((hδ.comp (continuous_fst.comp continuous_fst)).sub
      (hf.comp continuous_snd)).prodMk
      ((hδ.comp (continuous_snd.comp continuous_fst)).sub (hf.comp continuous_snd))
  have hn : ∀ p ∈ T, D p ≠ 0 := by
    intro p hp he
    apply havoid p hp
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst he),
      sub_eq_zero.mp (congrArg Prod.snd he)⟩
  obtain ⟨ε, hε, hstable⟩ :=
    hT.exists_pos_forall_ne_zero_of_norm_sub_lt hD.continuousOn hn
  refine ⟨ε, hε, ?_⟩
  intro g hleft hright
  have hclose (p) (hp : p ∈ T) :
      ‖(g p.1.1 - f p.2, g p.1.2 - f p.2) - D p‖ < ε := by
    have hl : (g p.1.1 - f p.2) - (δ p.1.1 - f p.2) = g p.1.1 - δ p.1.1 := by abel
    have hr : (g p.1.2 - f p.2) - (δ p.1.2 - f p.2) = g p.1.2 - δ p.1.2 := by abel
    change max ‖(g p.1.1 - f p.2) - (δ p.1.1 - f p.2)‖
      ‖(g p.1.2 - f p.2) - (δ p.1.2 - f p.2)‖ < ε
    rw [hl, hr]
    exact max_lt (hleft p hp) (hright p hp)
  intro p hp he
  have hnonzero := hstable (fun p ↦ (g p.1.1 - f p.2, g p.1.2 - f p.2)) hclose p hp
  apply hnonzero
  simp only [he.1, he.2, sub_self, Prod.mk_zero_zero]
