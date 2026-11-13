import HTAShrinkFlow

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {N : NeatFrontier U X} {S : HandleSiteR2 X N .attach}
  {G : Set (W U)} (R : HARadialField S G) (F : HTAFlow R.R)

/-- The contracting core path solves the radial-field equation for positive times. -/
theorem hta_contracting_core {x : Disk S.k} (hx : ‖x‖ ≤ 1) (b : ℝ) :
    IsMIntegralCurveOn (fun t : ℝ => S.core (Real.exp (-t) • x)) R.R (Ioo 0 b) := by
  intro t ht
  have hq : ‖Real.exp (-t) • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans
      (by simpa using (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)))
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t) • x)
      (-(Real.exp (-t) • x)) t := by
    convert (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).smul_const x) using 1 <;>
      simp
  have hm := hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt
  have hc := (S.smooth.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hm
  have he : (mfderiv 𝓘(ℝ, Disk S.k) nativeModel S.core (Real.exp (-t) • x) ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (-(Real.exp (-t) • x))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (R.R (S.core (Real.exp (-t) • x))) := by
    rw [R.core _ (by simpa [mem_closedBall, dist_zero_right] using hq)]
    ext
    simp [ContinuousLinearMap.toSpanSingleton, TangentSpace]
  change HasMFDerivAt 𝓘(ℝ) nativeModel (fun t : ℝ => S.core (Real.exp (-t) • x)) t
    (mfderiv 𝓘(ℝ, Disk S.k) nativeModel S.core (Real.exp (-t) • x) ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (-(Real.exp (-t) • x))) at hc
  rw [he] at hc
  exact hc.hasMFDerivWithinAt

/-- Uniqueness is applied at positive time s, then extended to time zero by continuity. -/
theorem hta_shrink_core {x : Disk S.k} (hx : ‖x‖ ≤ 1) {s : ℝ} (hs : 0 < s) :
    F.map (S.core (Real.exp (-s) • x)) (-s) = S.core x := by
  let y := S.core (Real.exp (-s) • x)
  have hshift : (fun t : ℝ => F.map y (t - s)) =
      (fun t : ℝ => F.map (F.map y (-s)) t) := by
    funext t
    exact F.group y (-s) t
  have heq := NativeFlow.integralCurveOn_Ioo_eqOn
    (show s ∈ Ioo 0 (s + 1) from ⟨hs, by linarith⟩)
    (R.smooth.of_le (by simp)) (hta_contracting_core R hx (s + 1))
    ((F.curve (F.map y (-s))).isMIntegralCurveOn (Ioo 0 (s + 1)))
    (show S.core (Real.exp (-s) • x) = F.map (F.map y (-s)) s by
      change y = _
      rw [← F.group, add_neg_cancel, F.zero])
  have hcont : Continuous (fun t : ℝ => S.core (Real.exp (-t) • x)) :=
    S.smooth.continuous.comp ((Real.continuous_exp.comp continuous_neg).smul continuous_const)
  have hflow : Continuous (fun t : ℝ => F.map (F.map y (-s)) t) :=
    F.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hzero := heq.closure hcont hflow
    (show (0 : ℝ) ∈ closure (Ioo 0 (s + 1)) by
      rw [closure_Ioo (by linarith : (0 : ℝ) ≠ s + 1)]
      exact ⟨le_rfl, by linarith⟩)
  simpa only [neg_zero, Real.exp_zero, one_smul, F.zero] using hzero.symm

end Poincare4D.H1.Handle
