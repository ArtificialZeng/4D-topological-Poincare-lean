import NativeStartCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeStartData
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open NormalTubeParallelTransversality ActualNativeDualClearingNext
open ManifoldArcRealization.FiniteFamilyDiskClearing
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Equality transport of an actual ambient tangent fiber leaves the underlying
model-vector range unchanged. This is proved by equality elimination. -/
theorem tangentTransport_comp_range {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {x y : X} (h : x = y)
    (L : E2 →L[ℝ] TangentSpace JFour x) :
    ((tangentTransport h).toContinuousLinearMap.comp L).range = L.range := by
  cases h
  rfl

/-- The actual old normal slice supplies every field of the original StartData.
No whole-source sphere injectivity, chart, or regularity is left as an input. -/
theorem actual_native_start_data
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (a : NormalBall r) (beta δ : ℂ → X)
    (hpos : originalInteriorSheetPosition beta (normalSlice O T a))
    (q : ℂ × CellBoundary 3)
    (hq : q ∈ originalInteriorSheetPairs beta (normalSlice O T a))
    (p : ℂ) (hp : δ p = beta q.1)
    (hd : (mfderiv 𝓘(ℝ,ℂ) JFour δ p).range = (mfderiv IPlane JFour beta q.1).range) :
    ∃ d : StartData (I:=sphereComplexModel) (J:=JFour) (normalSlice O T a) δ p,
      d.chart.symm 0 = q.2 := by
  have hx : normalSlice O T a q.2 = δ p := hq.2.symm.trans hp.symm
  have hu : ∀ y, normalSlice O T a y = δ p → y = q.2 := by
    intro y hy
    exact (normalSlice_closedEmbedding O T a).injective (hy.trans hx.symm)
  have ht : Disjoint (mfderiv 𝓘(ℝ,ℂ) JFour δ p).range
      (mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) q.2).range := by
    rw [hd]
    have hc := (hpos.2.1 q hq hq.2.symm).disjoint
    rw [tangentTransport_comp_range] at hc
    exact hc
  obtain ⟨d,_,hd⟩ := exists_start_data_native (normalSlice O T a)
    (normalSlice_smooth O T a) (normalSlice_derivative_injective O T a)
    δ p q.2 hx hu ht univ isOpen_univ (mem_univ _)
  exact ⟨d,hd⟩

/-- Proof of the unchanged compiled target. -/
theorem actualNativeStartDataTarget_holds : actualNativeStartDataTarget := by
  intro X _ _ _ _ r O T a beta δ hpos q hq p hp hd
  exact actual_native_start_data r O T a beta δ hpos q hq p hp hd

end Poincare4D.ActualNativeStartData
