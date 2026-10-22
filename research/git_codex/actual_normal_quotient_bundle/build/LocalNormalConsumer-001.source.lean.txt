import NormalBundleAtlas

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame

/-- CP1: expanded raw original beta, with actual local quotient coordinates,
continuous normal lifts, and a continuous OPEN quotient from the native tangent pullback. -/
theorem exact_local_native_quotient_consumer
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (x : ℂ)
    (himm : Injective (mfderiv IPlane JFour d x)) (hint : JFour.IsInteriorPoint (d x))
    (S : Set ℂ) :
    ∃ C : ImmersionChart d x,
      ∃ e : Trivialization ℂ (π ℂ (NormalFiber d S)),
        e.baseSet=normalPatch C S ∧ e.IsLinear ℝ ∧
        Continuous (nativeQuotient d S) ∧ IsOpenMap (nativeQuotient d S) ∧
        Continuous (patchNormalLift C S) ∧
        ∀ (z : S) (hz : (z : ℂ)-x ∈ ball 0 C.radius) (v : TangentSpace JFour (d z)),
          (e ⟨z,Submodule.Quotient.mk v⟩).2=(mfderiv JFour ICoord C.chart (d z) v).2 := by
  obtain ⟨C⟩ := immersion_chart_of_native_rank d hd x himm hint
  refine ⟨C,normalTrivialization hd C S,rfl,inferInstance,nativeQuotient_continuous d S,
    nativeQuotient_open d hd S,patchNormalLift_continuous hd C S,?_⟩
  intro z hz v
  change (if h : (z : ℂ)-x ∈ ball 0 C.radius then
    patchCoordinates hd C z h (Submodule.Quotient.mk v) else 0)=_
  rw [dite_eq_left hz]
  rfl
end Poincare4D.ActualNormalQuotientBundle
#print axioms Poincare4D.ActualNormalQuotientBundle.exact_local_native_quotient_consumer
