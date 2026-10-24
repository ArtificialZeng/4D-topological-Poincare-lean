import ThirdCoreNativeMarking
import ThirdCoreNativeTransverse

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (ICoord JFour)
open ActualPhaseLiftCompression
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualIncomingNativeCutNextSpec

theorem thirdCoreNativeTarget_holds : thirdCoreNativeTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  have hz : (((crossingAngles negative).1:ℂ),((crossingAngles negative).2:ℂ))∈c.source := by
    apply incoming_marked_chart_annulus T hT _ _
    constructor <;> norm_num [annulus,TorusNeighborhood.collarWidth]
  obtain ⟨hd,ht⟩ := native_track_transverse c negative hz
  refine ⟨hd,ht,nativeParameterDomain negative,nativeParameterDomain_open negative,
    nativeParameterDomain_crossing negative,?_⟩
  intro t r hr
  exact nativeTrack_original T hT w t r hr

theorem thirdCoreNative_exact_consumer :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    MDifferentiableAt 𝓘(ℝ,E2) JFour (nativeTrack c negative) nativeCrossing ∧
    NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
      (originalTorusPatch c (crossingAngles negative).1 (-(crossingAngles negative).2))
      (nativeTrack c negative) 0 nativeCrossing ∧
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (1/8,7/36) ∈ O ∧
      ∀ (t : I) (r : ℝ), ((t:ℝ),r) ∈ O →
        fVal T (T.children 1 w).1 (nativeTrack c negative (e2Prod.symm (t,r))) =
          thirdCoreTrack T w t (radialSource (T.kinkCount 2 w) negative r)
 := thirdCoreNativeTarget_holds

end Poincare4D.ActualThirdCoreTrack

#print axioms Poincare4D.ActualThirdCoreTrack.thirdCoreNativeTarget_holds
