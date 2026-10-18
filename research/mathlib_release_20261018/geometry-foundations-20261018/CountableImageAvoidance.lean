/-
Copyright (c) 2026 Poincare formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Avoiding a countable family of lower-dimensional differentiable images

The complement of a countable union of differentiable images is dense if all
maps have the same finite-dimensional real source and its dimension is less
than the target dimension. This is a direct countable-union consequence of the
existing Hausdorff-dimension bounds, not a new Sard theorem.
-/

public section

open Set Metric

variable {ι E F : Type*} [Countable ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A countable family of differentiable maps from a common lower-dimensional
real source has a dense complement to the union of its ranges. -/
theorem Differentiable.dense_compl_iUnion_range_of_finrank_lt_finrank
    {f : ι → E → F} (hf : ∀ i, Differentiable ℝ (f i))
    (hEF : Module.finrank ℝ E < Module.finrank ℝ F) :
    Dense (⋃ i, range (f i))ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  rw [dimH_iUnion]
  exact (iSup_le fun i ↦ (hf i).dimH_range_le).trans_lt (by exact_mod_cast hEF)

/-- Every positive-radius ball contains a point outside all ranges in a
countable lower-dimensional differentiable family. -/
theorem exists_norm_sub_lt_forall_ne_of_finrank_lt
    {f : ι → E → F} (hf : ∀ i, Differentiable ℝ (f i))
    (hEF : Module.finrank ℝ E < Module.finrank ℝ F)
    (c : F) {r : ℝ} (hr : 0 < r) :
    ∃ v : F, ‖v - c‖ < r ∧ ∀ i x, f i x ≠ v := by
  obtain ⟨v, havoid, hv⟩ :=
    (Differentiable.dense_compl_iUnion_range_of_finrank_lt_finrank hf hEF).exists_mem_open
      (isOpen_ball : IsOpen (ball c r)) (nonempty_ball.mpr hr)
  refine ⟨v, by simpa only [mem_ball, dist_eq_norm] using hv, ?_⟩
  intro i x he
  exact havoid (mem_iUnion.mpr ⟨i, ⟨x, he⟩⟩)
