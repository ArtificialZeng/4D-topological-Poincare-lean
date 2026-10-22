import OriginalRoundStartTarget
import RoundTransportDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalRoundStartAssembly
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualRoundMixedTransport ActualNativeStartData ActualNativeDualClearingNext
open ActualRoundLensSource NormalTubeParallelTransversality
open ManifoldArcRealization.FiniteFamilyDiskClearing
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The actual round coordinates supply both value and native tangent range
correspondences. No successful StartData or post-transport transversality is input. -/
theorem actual_round_start_data
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (a : NormalBall r) (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (hpos : originalInteriorSheetPosition β (normalSlice O T a))
    (α : ℂ → WholeWhitneyCollar.Plane) (hs : ContDiffOn ℝ ∞ α roundCornersᶜ)
    (he : EqOn α roundLensFormula (closedBall (0:ℂ) 1))
    (hr : ∀ z ∈ closedBall (0:ℂ) 1, z ∉ roundCorners → Injective (fderiv ℝ α z))
    (z : ℂ) (hz : ‖z‖ < 1) (x : CellBoundary 3)
    (hx : normalSlice O T a x = roundDiskMap β α z) :
    ∃ d : StartData (I:=sphereComplexModel) (J:=JFour)
      (normalSlice O T a) (roundDiskMap β α) z, d.chart.symm 0 = x := by
  obtain ⟨_,h,hh,hi⟩ := roundLensHomeomorphTarget_holds
  have hzi : z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr hz
  have hzc : z ∈ closedBall (0:ℂ) 1 := ball_subset_closedBall hzi
  have hcorner : z ∉ roundCorners := corners_not_interior hzi
  have hp : (roundToOriginal α z,x) ∈
      originalInteriorSheetPairs β (normalSlice O T a) :=
    ⟨source_interior h hh hi α he z hzi,hx.symm⟩
  exact actual_native_start_data r O T a β (roundDiskMap β α) hpos
    (roundToOriginal α z,x) hp z rfl
    (round_disk_range β hβ α hs z hcorner (hr z hzc hcorner))

end Poincare4D.ActualOriginalRoundStartAssembly
#print axioms Poincare4D.ActualOriginalRoundStartAssembly.actual_round_start_data
