import SupportedChartMotionJet
import FinitePatchAlgebra

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame FiniteNativePatchFamily

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {n : ℕ}

/-- The actual coordinate velocity of one step of the existing ordered family.
Inactive coefficients are zero, including outside that step's chart. -/
def patchParameterVelocity
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (d : ℂ → X) (z : ℂ) (i : Fin n) :
    Parameters n →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (-ρ i z) • (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
    mfderiv ICoord JFour (e i).symm (e i (d z))).comp (ContinuousLinearMap.proj i)

/-- Exact parameter first jet of the SAME pre-existing finite ordered chart
family. Only the active-chart containment is needed at this source point.
The formula adds all actual inverse-chart velocities; it is not the jet of
an independently chosen family. -/
theorem ordered_family_parameter_first_jet
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (d : ℂ → X) (z : ℂ)
    (hchart : ∀ i, ρ i z ≠ 0 → d z ∈ (e i).source) (l : List (Fin n)) :
    HasMFDerivAt 𝓘(ℝ,Parameters n) JFour
      (fun v => orderedFamily e ρ d l v z) 0
      ((l.map (patchParameterVelocity e ρ d z)).sum) := by
  induction l using List.reverseRecOn with
  | nil => exact hasMFDerivAt_const (d z) 0
  | @append_singleton l i ih =>
    let f : Parameters n → X := fun v => orderedFamily e ρ d l v z
    have hzero : f 0 = d z := congrFun (ordered_zero e ρ d l) z
    let T : Parameters n →L[ℝ] Ambient := (-ρ i z) • ContinuousLinearMap.proj i
    have hs : f 0 ∉ (e i).source → T = 0 := by
      intro h
      have hr : ρ i z = 0 := by
        by_contra hr
        exact h (hzero ▸ hchart i hr)
      apply ContinuousLinearMap.ext
      intro v
      change (-ρ i z) • v i = 0
      rw [hr, neg_zero, zero_smul]
    have hstep := supported_chart_motion_first_jet (e i) f ih.mdifferentiableAt T hs
    have hd : (show Parameters n →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv 𝓘(ℝ,Parameters n) JFour f 0) =
        (l.map (patchParameterVelocity e ρ d z)).sum := ih.mfderiv
    rw [hd, hzero] at hstep
    have hinc : (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv ICoord JFour (e i).symm (e i (d z))).comp T =
        patchParameterVelocity e ρ d z i := by
      simp only [T, patchParameterVelocity, ContinuousLinearMap.comp_smul]
    rw [hinc] at hstep
    have hfun : (e i).patchMap f (fun p => e i (f p) + T p) =
        (fun v => orderedFamily e ρ d (l ++ [i]) v z) := by
      funext v
      rw [ordered_append_singleton]
      change (if f v ∈ (e i).source then (e i).symm (e i (f v) + (-ρ i z) • v i)
        else f v) = (if f v ∈ (e i).source then
          (e i).symm (e i (f v) - ρ i z • v i) else f v)
      rw [neg_smul, sub_eq_add_neg]
    rw [hfun] at hstep
    simpa only [List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton] using hstep

end Poincare4D.ActualImmersedNormalThickening
