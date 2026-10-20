import GlobalScalarNormalMonotonicity

/-!
The compact-axis derivative argument is adapted from the scalar splice
monotonicity source and credited to its same-tube predecessor. The rectangle
is an actual open subset of the scalar-normal plane.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.GlobalNormalRetimingDiffeomorph
open GlobalScalarNormalSplice

abbrev Plane := ℝ × ℝ
abbrev PlaneModel := 𝓘(ℝ, Plane)

def normalRetiming (k : Plane → ℝ) : Plane → Plane := fun z => (k z, z.2)

def openRetimingRectangle (δ : ℝ) : Set Plane :=
  Ioo (-1 : ℝ) 2 ×ˢ Ioo (-δ) δ

theorem openRetimingRectangle_isOpen (δ : ℝ) : IsOpen (openRetimingRectangle δ) :=
  isOpen_Ioo.prod isOpen_Ioo

/-- One positive normal width controls the time derivative and fiber order
on the whole expanded time interval, hence the graph is injective on a true
open rectangle. -/
theorem exists_positive_injective_open_rectangle
    (k : Plane → ℝ) (hk : ContDiff ℝ ∞ k)
    (haxis : ∀ t, k (t, 0) = t) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t ∈ Icc (-1 : ℝ) 2, ∀ ν, |ν| ≤ δ →
        0 < fderiv ℝ k (t, ν) (1, 0)) ∧
      (∀ ν, |ν| ≤ δ → StrictMonoOn (fun t : ℝ => k (t, ν)) (Icc (-1) 2)) ∧
      InjOn (normalRetiming k) (openRetimingRectangle δ) := by
  let d : Plane → ℝ := fun z => fderiv ℝ k z (1, 0)
  have hd : Continuous d :=
    (hk.continuous_fderiv (by simp)).clm_apply continuous_const
  let W : Set Plane := d ⁻¹' Ioi (0 : ℝ)
  have hW : IsOpen W := isOpen_Ioi.preimage hd
  let K : Set Plane := (fun t : ℝ => (t, (0 : ℝ))) '' Icc (-1 : ℝ) 2
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have hKW : K ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    change 0 < fderiv ℝ k (t, 0) (1, 0)
    rw [scalar_axis_time_derivative_eq_one hk haxis t]
    norm_num
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open hW hKW
  have hbound (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 2) (ν : ℝ) (hν : |ν| ≤ δ) :
      0 < fderiv ℝ k (t, ν) (1, 0) := by
    apply hthick
    exact Metric.mem_cthickening_of_dist_le (t, ν) (t, 0) δ K ⟨t, ht, rfl⟩
      (by simpa only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
        max_eq_right (abs_nonneg ν)] using hν)
  have hmono (ν : ℝ) (hν : |ν| ≤ δ) :
      StrictMonoOn (fun t : ℝ => k (t, ν)) (Icc (-1) 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 2)
    · exact (hk.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    · intro t ht
      have hchain : HasDerivAt (fun u : ℝ => k (u, ν))
          (fderiv ℝ k (t, ν) (1, 0)) t := by
        convert (hk.differentiable (by simp) (t, ν)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t ν)) using 1 <;> rfl
      rw [hchain.deriv]
      exact hbound t (interior_subset ht) ν hν
  refine ⟨δ, hδ, hbound, hmono, ?_⟩
  intro z hz w hw he
  have hν := congrArg (fun q : Plane => q.2) he
  change z.2 = w.2 at hν
  have ht : z.1 = w.1 := by
    have hνδ : |z.2| ≤ δ := (abs_lt.mpr hz.2).le
    apply (hmono z.2 hνδ).injOn ⟨hz.1.1.le, hz.1.2.le⟩ ⟨hw.1.1.le, hw.1.2.le⟩
    have hfirst := congrArg Prod.fst he
    change k (z.1, z.2) = k (w.1, w.2) at hfirst
    simpa only [hν] using hfirst
  exact Prod.ext ht hν

end Poincare4D.GlobalNormalRetimingDiffeomorph
