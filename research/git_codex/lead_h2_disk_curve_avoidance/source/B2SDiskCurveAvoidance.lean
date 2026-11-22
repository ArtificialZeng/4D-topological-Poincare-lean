import B2SDiskCurveShift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set Metric
open scoped ContDiff Manifold Topology

namespace Poincare4D.B2S

/-- The largest norm in the compact bad part of the disk is strictly below one. -/
private theorem outer_annulus_avoids (D : DiskInput E4) (F : ℂ → E4)
    (hF : Continuous F) (hCircle : sphere 0 1 ⊆ F ⁻¹' (D.V \ D.A)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, r ≤ ‖z‖ → F z ∈ D.V \ D.A := by
  let U := F ⁻¹' (D.V \ D.A)
  let bad := closedBall (0 : ℂ) 1 \ U
  have hU : IsOpen U := (D.open_V.sdiff D.closed).preimage hF
  have hc : IsCompact bad := (isCompact_closedBall 0 1).diff hU
  by_cases hbad : bad.Nonempty
  · obtain ⟨a,ha,hmax⟩ := hc.exists_isMaxOn hbad continuous_norm.continuousOn
    have ha1 : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp ha.1
    have hal : ‖a‖ < 1 := lt_of_le_of_ne ha1 (fun he =>
      ha.2 (hCircle (by simpa only [mem_sphere,dist_zero_right] using he)))
    refine ⟨(‖a‖+1)/2,by positivity,by linarith,?_⟩
    intro z hz hr
    by_contra hgood
    have hnorm : ‖z‖ ≤ ‖a‖ := hmax ⟨hz,hgood⟩
    linarith
  · refine ⟨1/2,by norm_num,by norm_num,?_⟩
    intro z hz _
    by_contra hgood
    exact hbad ⟨z,hz,hgood⟩

private def diskCurveCutoff (r : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (r^2-‖z‖^2)

private theorem diskCurveCutoff_smooth (r : ℝ) : ContDiff ℝ ∞ (diskCurveCutoff r) := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖^2) := contDiff_norm_sq ℝ
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub hn)

private theorem diskCurveCutoff_range (r : ℝ) (z : ℂ) : diskCurveCutoff r z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem diskCurveCutoff_zero_iff {r : ℝ} (hr : 0 < r) (z : ℂ) :
    diskCurveCutoff r z = 0 ↔ r ≤ ‖z‖ := by
  rw [diskCurveCutoff, Real.smoothTransition.zero_iff_nonpos, sub_nonpos]
  constructor
  · intro h
    by_contra! hz
    exact (not_lt_of_ge h) (sq_lt_sq' (by linarith [norm_nonneg z]) hz)
  · intro h
    exact sq_le_sq' (by linarith [norm_nonneg z]) h

/-- Perturb the actual disk track away from its countable obstacle while preserving the
map and derivative on an open neighbourhood of the entire original boundary circle. -/
theorem euclidean_disk_curve_avoidance (D : DiskInput E4) (F : ℂ → E4)
    (hF : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ F)
    (htrack : F '' closedBall 0 1 ⊆ D.V)
    (hboundary : ∀ z : Circle, F z.val = D.F z.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : ℂ → E4) (O : Set ℂ), ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ G ∧
      IsOpen O ∧ sphere 0 1 ⊆ O ∧ EqOn G F O ∧
      (∀ z ∈ O, mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) G z = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) F z) ∧
      (∃ d < ε, ∀ z : ℂ, ‖G z - F z‖ ≤ d) ∧
      G '' closedBall 0 1 ⊆ D.V \ D.A := by
  have hCircle : sphere 0 1 ⊆ F ⁻¹' (D.V \ D.A) := by
    intro z hz
    refine ⟨htrack (mem_image_of_mem F (sphere_subset_closedBall hz)), ?_⟩
    intro hA
    exact Set.disjoint_left.mp D.boundary_avoids ⟨z,hz,(hboundary ⟨z,hz⟩).symm⟩ hA
  obtain ⟨r,hr,hr1,hannulus⟩ := outer_annulus_avoids D F hF.contDiff.continuous hCircle
  let χ := diskCurveCutoff r
  have hχ := diskCurveCutoff_smooth r
  have hfix : ∀ z ∈ closedBall 0 1, χ z = 0 → F z ∈ D.V \ D.A :=
    fun z hz hzero => hannulus z hz ((diskCurveCutoff_zero_iff hr z).mp hzero)
  obtain ⟨v,hv,himage⟩ := exists_disk_avoiding_shift D F χ hF.contDiff hχ htrack
    (diskCurveCutoff_range r) hfix hε
  let G : ℂ → E4 := fun z => F z + χ z • v
  let O : Set ℂ := {z | r < ‖z‖}
  have hO : IsOpen O := isOpen_lt continuous_const continuous_norm
  have hEq : EqOn G F O := by
    intro z hz
    have hz0 := (diskCurveCutoff_zero_iff hr z).mpr (le_of_lt hz)
    change F z + diskCurveCutoff r z • v = F z
    rw [hz0, zero_smul, add_zero]
  refine ⟨G,O,(hF.contDiff.add (hχ.smul contDiff_const)).contMDiff,hO,?_,hEq,?_,?_,himage⟩
  · intro z hz
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz
    change r < ‖z‖
    rwa [hz1]
  · intro z hz
    exact (Filter.eventuallyEq_of_mem (hO.mem_nhds hz) hEq).mfderiv_eq
  · refine ⟨‖v‖,hv,fun z => ?_⟩
    change ‖F z + χ z • v - F z‖ ≤ ‖v‖
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (diskCurveCutoff_range r z).1]
    exact mul_le_of_le_one_left (norm_nonneg v) (diskCurveCutoff_range r z).2

end Poincare4D.B2S
