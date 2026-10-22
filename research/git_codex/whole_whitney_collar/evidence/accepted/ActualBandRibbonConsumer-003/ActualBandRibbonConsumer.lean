import NormalTubeRibbon
import ActualFramedBandTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ} {R : RegularBand U g a b}

/-- Specialize to the ACTUALLY constructed original index-two full tube on
the SAME regular band. The original band/chart/curve geometry stays explicit. -/
theorem actual_same_band_belt_ribbon {c : ℝ}
    (D : MorseChart 5 2 two_le_five c fiveModel g)
    (hs : c+(handleRadius D)^2/2∈Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b) :
    let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    ∀ (v : NormalBall (handleRadius D)) (γ : ℝ→CellBoundary 3),
      uniformTubeRibbonTarget
        (transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D))
        (bandBeltTube D hs B t ht) v γ := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  dsimp only
  intro v γ
  exact uniformTubeRibbonTarget_holds _ (bandBeltTube D hs B t ht) v γ

/-- The original index-three attaching tube is consumed in the same band,
with its unchanged original normal coordinates. -/
theorem actual_same_band_attaching_ribbon {c : ℝ}
    (D : MorseChart 5 3 three_le_five c fiveModel g)
    (hs : c-handleHeight D∈Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b) :
    let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    ∀ (v : NormalBall (handleRadius D)) (γ : ℝ→CellBoundary 3),
      uniformTubeRibbonTarget
        (transportedTubeOpen (B.maps _ hs t ht) (attachingTubeOpen U g D))
        (bandAttachingTube D hs B t ht) v γ := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  dsimp only
  intro v γ
  exact uniformTubeRibbonTarget_holds _ (bandAttachingTube D hs B t ht) v γ

end Poincare4D.WholeWhitneyCollar
