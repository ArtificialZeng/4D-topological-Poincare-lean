/-
Copyright (c) 2026 Poincare formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import CompactImmersion
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Uniform self-separation with a protected nonsmooth region

A compact source is covered by a protected open set, where the old map is
locally injective and kept exactly, and the interior of a compact regular
buffer. Derivative control on that buffer gives one separation radius for
all the permitted perturbations. Neither map needs to be differentiable at
protected corners, and the compact source need not be convex.
-/

public section

open Set Metric

/-- A single self-separation radius works for all derivative-small perturbations
on a compact regular buffer which agree with the old map on the protected part
of the source. Local injectivity is assumed only for the old protected map. -/
theorem IsCompact.exists_pos_self_separation_of_eqOn_protected
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s K P : Set E} (hs : IsCompact s) (hK : IsCompact K) (hP : IsOpen P)
    (hcover : s ⊆ P ∪ interior K) {f : E → F}
    (hlocal : ∀ x ∈ s ∩ P, ∃ V : Set E,
      IsOpen V ∧ x ∈ V ∧ InjOn f (V ∩ s))
    (hDf : ContinuousOn (fderiv ℝ f) K)
    (hinj : ∀ z ∈ K, Function.Injective (fderiv ℝ f z)) :
    ∃ ε > 0, ∃ r > 0, ∀ g : E → F,
      EqOn g f (s ∩ P) →
      (∀ z ∈ K, DifferentiableAt ℝ g z) →
      (∀ z ∈ K, ‖fderiv ℝ g z - fderiv ℝ f z‖ < ε) →
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → g x = g y → r ≤ dist x y := by
  classical
  have hpatch : ∀ x ∈ s, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      ∃ ε > 0, ∀ g : E → F, EqOn g f (s ∩ P) →
        (∀ z ∈ K, DifferentiableAt ℝ g z) →
        (∀ z ∈ K, ‖fderiv ℝ g z - fderiv ℝ f z‖ < ε) →
        InjOn g (V ∩ s) := by
    intro x hx
    by_cases hxP : x ∈ P
    · obtain ⟨V, hV, hxV, hVinj⟩ := hlocal x ⟨hx, hxP⟩
      refine ⟨V ∩ P, hV.inter hP, ⟨hxV, hxP⟩, 1, zero_lt_one, ?_⟩
      intro g hfixed _ _ a ha b hb he
      apply hVinj ⟨ha.1.1, ha.2⟩ ⟨hb.1.1, hb.2⟩
      exact (hfixed ⟨ha.2, ha.1.2⟩).symm.trans
        (he.trans (hfixed ⟨hb.2, hb.1.2⟩))
    · have hxK : x ∈ interior K := (hcover hx).resolve_left hxP
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxK
      have hclosed : closedBall x (ρ / 2) ⊆ K := by
        intro z hz
        apply interior_subset
        apply hball
        exact (mem_closedBall.mp hz).trans_lt (by linarith)
      obtain ⟨κ, hκ, c, hc, d, hd, hbound⟩ :=
        (hK.of_isClosed_subset isClosed_closedBall hclosed).exists_pos_norm_sub_le_of_injective
          (convex_closedBall x (ρ / 2)) (hDf.mono hclosed)
          (fun z hz ↦ hinj z (hclosed hz))
      let a := min (ρ / 2) (d / 2)
      have ha : 0 < a := lt_min (half_pos hρ) (half_pos hd)
      refine ⟨ball x a, isOpen_ball, mem_ball_self ha, κ, hκ, ?_⟩
      intro g _ hg hclose p hp q hq he
      have hpC : p ∈ closedBall x (ρ / 2) :=
        (mem_ball.mp hp.1).le.trans (min_le_left _ _)
      have hqC : q ∈ closedBall x (ρ / 2) :=
        (mem_ball.mp hq.1).le.trans (min_le_left _ _)
      have hpq : dist p q < d := by
        have hpdist := mem_ball.mp hp.1
        have hqdist := mem_ball.mp hq.1
        have ha' : a ≤ d / 2 := min_le_right _ _
        have htri := dist_triangle_right p q x
        linarith
      have hb := hbound g (fun z hz ↦ hg z (hclosed hz))
        (fun z hz ↦ hclose z (hclosed hz)) p hpC q hqC hpq
      rw [he, sub_self, norm_zero] at hb
      have hzero : ‖q - p‖ = 0 := by nlinarith [norm_nonneg (q - p)]
      exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  choose V hV hxV κ hκ hstable using fun x : s ↦ hpatch x x.property
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover V hV
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  have hfiniteMin : ∀ t : Finset s, ∃ ε > 0, ∀ i ∈ t, ε ≤ κ i := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i t hi ih =>
      obtain ⟨ε, hε, hbound⟩ := ih
      refine ⟨min (κ i) ε, lt_min (hκ i) hε, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hbound j hj)
  obtain ⟨ε, hε, hεbound⟩ := hfiniteMin t
  have hfiniteCover : s ⊆ ⋃ i : {i : s // i ∈ t}, V i.val := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hit⟩, hxi⟩
  obtain ⟨r, hr, hLeb⟩ := lebesgue_number_lemma_of_metric hs
    (fun i : {i : s // i ∈ t} ↦ hV i.val) hfiniteCover
  refine ⟨ε, hε, r, hr, ?_⟩
  intro g hfixed hg hclose x hx y hy hne he
  by_contra hnot
  obtain ⟨i, hi⟩ := hLeb x hx
  have hinjG := hstable i.val g hfixed hg
    (fun z hz ↦ (hclose z hz).trans_le (hεbound i.val i.property))
  apply hne
  apply hinjG ⟨hi (mem_ball_self hr), hx⟩ ?_ he
  exact ⟨hi (by simpa only [mem_ball, dist_comm] using lt_of_not_ge hnot), hy⟩
