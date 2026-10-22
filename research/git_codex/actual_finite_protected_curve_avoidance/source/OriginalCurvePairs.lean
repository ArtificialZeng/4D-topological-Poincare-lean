import FiniteProtectedCurveTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteProtectedCurveAvoidance
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualProtectedCurveAvoidance
open ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition

/-- Actual original off-diagonal curve/disk coincidences, not a successful
finite cover. Curve parameter fibres may be infinite. -/
def originalCurvePairs {X : Type} (d : ℂ → X) (c : ℝ → ℂ) (S : Set ℂ) : Set CurvePair :=
  (Icc (0:ℝ) 1 ×ˢ S) ∩ (fun q : CurvePair=>(c q.1,q.2)) ⁻¹' selfPairs d S

theorem originalCurvePairs_compact
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (c : ℝ → ℂ) (hc : Continuous c) : IsCompact (originalCurvePairs d c S) :=
  (isCompact_Icc.prod hS).inter_right
    ((selfPairs_compact d hd S hS himm hint).isClosed.preimage
      ((hc.comp continuous_fst).prodMk continuous_snd))

/-- The original protected curve and protected injectivity force the disk
point of EVERY actual off-diagonal coincidence into the allowed region. -/
theorem original_curve_pair_movable {X : Type} (d : ℂ → X) (c : ℝ → ℂ) (S U : Set ℂ)
    (hcurve : MapsTo c (Icc (0:ℝ) 1) (S \ U)) (hprotected : InjOn d (S \ U))
    (q : CurvePair) (hq : q∈originalCurvePairs d c S) : q.2∈U := by
  by_contra hz
  have hct := hcurve hq.1.1
  have hp := hq.2
  exact hp.2.2.1 (hprotected hct ⟨hq.1.2,hz⟩ hp.2.2.2)

end Poincare4D.ActualFiniteProtectedCurveAvoidance
