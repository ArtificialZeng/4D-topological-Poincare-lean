import SmoothNormalBundle

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Raw same-map producer of the real C-infinity normal quotient bundle. -/
theorem actualSmoothNormalQuotientTarget_holds : actualSmoothNormalQuotientTarget := by
  intro X _ _ _ _ d hd S _hS himm hint
  obtain ⟨R⟩ := regularRoom_of_native_rank d hd S himm hint
  exact ⟨SmoothQuotientData.mk R (roomCharts hd R)
    (quotient_contMDiffVectorBundle hd R.omega (roomCharts hd R))⟩

/-- Expanded CP1+CP2 consumer on a genuinely OPEN complex source manifold.
No compact/fractal source is silently assigned a manifold structure. -/
theorem exact_raw_smooth_normal_quotient_consumer
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    (himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z)) :
    ∃ (Ω : Opens ℂ) (_contains : S ⊆ Ω)
      (_rank : ∀ z ∈ Ω, Injective (mfderiv IPlane JFour d z))
      (_interior : ∀ z ∈ Ω, JFour.IsInteriorPoint (d z))
      (C : ∀ z : Ω, ImmersionChart d z),
      letI : ChartedSpace ℂ (Ω : Set ℂ) := inferInstanceAs (ChartedSpace ℂ Ω)
      letI := normalFiberBundle hd (Ω : Set ℂ) C
      letI := normalVectorBundle hd (Ω : Set ℂ) C
      ContMDiffVectorBundle ∞ ℂ (NormalFiber d (Ω : Set ℂ)) IPlane ∧
      Continuous (nativeQuotient d (Ω : Set ℂ)) ∧
      IsOpenMap (nativeQuotient d (Ω : Set ℂ)) := by
  obtain ⟨B⟩ := actualSmoothNormalQuotientTarget_holds X d hd S hS himm hint
  exact ⟨B.room.omega,B.room.contains,B.room.injective_derivative,B.room.native_interior,
    B.charts,B.smooth,nativeQuotient_continuous d _,nativeQuotient_open d hd _⟩
end Poincare4D.ActualSmoothNormalQuotientBundle
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.actualSmoothNormalQuotientTarget_holds
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.exact_raw_smooth_normal_quotient_consumer
