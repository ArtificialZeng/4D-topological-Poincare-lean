import GlobalScalarNormalSplice
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Thickening

/-!
The compact-axis derivative argument is adapted from
`SameTubeFiberMonotonicity.exists_uniform_positive_time_derivative` to the
actual scalar-normal plane. No fictitious higher-dimensional tube is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped ContDiff

namespace Poincare4D.GlobalScalarNormalSplice

/-- The exact axis identity forces the scalar time derivative to be one. -/
theorem scalar_axis_time_derivative_eq_one
    {k : (ℝ × ℝ) → ℝ} (hk : ContDiff ℝ ∞ k)
    (haxis : ∀ t, k (t, 0) = t) (t : ℝ) :
    fderiv ℝ k (t, 0) (1, 0) = 1 := by
  have hd : DifferentiableAt ℝ k (t, 0) := hk.differentiable (by simp) (t, 0)
  have hchain : HasDerivAt (fun u : ℝ => k (u, 0))
      (fderiv ℝ k (t, 0) (1, 0)) t := by
    convert hd.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))) using 1 <;> rfl
  simpa [haxis] using hchain.deriv.symm

/-- Smoothness and the whole axis identity internally produce a uniform thin
normal strip with positive time derivative and strictly increasing fibers. -/
theorem exists_scalar_normal_strictMonoOn
    {k : (ℝ × ℝ) → ℝ} (hk : ContDiff ℝ ∞ k)
    (haxis : ∀ t, k (t, 0) = t) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ ν, |ν| ≤ δ →
        0 < fderiv ℝ k (t, ν) (1, 0)) ∧
      (∀ ν, |ν| ≤ δ → StrictMonoOn (fun t : ℝ => k (t, ν)) (Icc 0 1)) := by
  let d : (ℝ × ℝ) → ℝ := fun z => fderiv ℝ k z (1, 0)
  have hd : Continuous d :=
    (hk.continuous_fderiv (by simp)).clm_apply continuous_const
  let W : Set (ℝ × ℝ) := d ⁻¹' Ioi (0 : ℝ)
  have hW : IsOpen W := isOpen_Ioi.preimage hd
  let K : Set (ℝ × ℝ) := (fun t : ℝ => (t, (0 : ℝ))) '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have hKW : K ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    change 0 < fderiv ℝ k (t, 0) (1, 0)
    rw [scalar_axis_time_derivative_eq_one hk haxis t]
    norm_num
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open hW hKW
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ν : ℝ) (hν : |ν| ≤ δ) :
      0 < fderiv ℝ k (t, ν) (1, 0) := by
    apply hthick
    exact Metric.mem_cthickening_of_dist_le (t, ν) (t, 0) δ K ⟨t, ht, rfl⟩
      (by simpa only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
        max_eq_right (abs_nonneg ν)] using hν)
  refine ⟨δ, hδ, hbound, ?_⟩
  intro ν hν
  apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
  · exact (hk.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  · intro t ht
    have hd : DifferentiableAt ℝ k (t, ν) := hk.differentiable (by simp) (t, ν)
    have hchain : HasDerivAt (fun u : ℝ => k (u, ν))
        (fderiv ℝ k (t, ν) (1, 0)) t := by
      convert hd.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t ν)) using 1 <;> rfl
    rw [hchain.deriv]
    exact hbound t (interior_subset ht) ν hν

/-- Both endpoint height compensations and strict fiber monotonicity hold on
one internally chosen normal width. Derivative signs and preservation of the
closed time interval are not inferred from nonvanishing alone. -/
theorem exists_global_scalar_normal_monotone_splice
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd₀ : deriv h 0 ≠ 0) (hd₁ : deriv h 1 ≠ 0) :
    ∃ k : (ℝ × ℝ) → ℝ,
      ContDiff ℝ ∞ k ∧
      (∀ t, k (t, 0) = t) ∧
      (∀ t ν, (1 : ℝ) / 4 ≤ t → t ≤ (3 : ℝ) / 4 → k (t, ν) = t) ∧
      (∀ t ν, (1 : ℝ) / 4 ≤ |t| → (1 : ℝ) / 4 ≤ |t - 1| → k (t, ν) = t) ∧
      ∃ η : ℝ, 0 < η ∧ η < (1 : ℝ) / 4 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ ν, |ν| ≤ η →
          0 < fderiv ℝ k (t, ν) (1, 0)) ∧
        (∀ ν, |ν| ≤ η → StrictMonoOn (fun t : ℝ => k (t, ν)) (Icc 0 1)) ∧
        ∀ t ν, |ν| ≤ η →
          (|t| < η → h (k (t, ν)) + ν = h t) ∧
          (|t - 1| < η → h (k (t, ν)) + ν = h t) := by
  obtain ⟨k, hk, haxis, hmiddle, hoff, ε, hε, hεsmall, hlocal⟩ :=
    exists_global_scalar_normal_splice hh hd₀ hd₁
  obtain ⟨δ, hδ, hpositive, hmono⟩ := exists_scalar_normal_strictMonoOn hk haxis
  let η := min ε δ
  have hηε : η ≤ ε := min_le_left _ _
  have hηδ : η ≤ δ := min_le_right _ _
  refine ⟨k, hk, haxis, hmiddle, hoff, η, lt_min hε hδ,
    hηε.trans_lt hεsmall, ?_, ?_, ?_⟩
  · intro t ht ν hν
    exact hpositive t ht ν (hν.trans hηδ)
  · intro ν hν
    exact hmono ν (hν.trans hηδ)
  · intro t ν hν
    exact ⟨fun ht => (hlocal t ν (hν.trans hηε)).1 (ht.trans_le hηε),
      fun ht => (hlocal t ν (hν.trans hηε)).2 (ht.trans_le hηε)⟩

end Poincare4D.GlobalScalarNormalSplice
