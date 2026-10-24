import OriginalDiskNativeMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalNativeGermTransport
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualPhaseLiftCompression ActualThirdCoreTrack
open ActualTruncatedThirdCoreIncidence (truncC3Map)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (JFour)

/-- ONE original positively oriented source chart transports the exact native
track and transverse tangent to EVERY modification preserving the original
complex-source germ. No global smoothness or immersion is assumed. -/
def originalNativeGermTransportTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    let z0 := (originalDiskGluing T w (originalHit T w) : ℂ)
    ∀ F : ℂ → ieSet T (T.children 1 w).1,
      (∀ y, F (originalDiskGluing T w y) = truncC3Map T w y) →
      ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
        (1/8,7/36)∈ψ.source ∧
        ψ (1/8,7/36)=originalDiskGluing T w (originalHit T w) ∧
        (∀ x∈ψ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
          (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w) negative x) ∧
        0 < sourcePlaneDet
          (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (1,0))
          (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (0,1)) ∧
        ∀ G : ℂ → ieSet T (T.children 1 w).1, G =ᶠ[𝓝 z0] F →
          (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => G y) ψ
            =ᶠ[𝓝 nativeCrossing] nativeTrack c negative) ∧
          MDifferentiableAt 𝓘(ℝ,E2) JFour
            (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => G y) ψ) nativeCrossing ∧
          NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
            (originalTorusPatch c (crossingAngles negative).1 (-(crossingAngles negative).2))
            (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => G y) ψ) 0 nativeCrossing

end Poincare4D.ActualOriginalNativeGermTransport
#print axioms Poincare4D.ActualOriginalNativeGermTransport.originalNativeGermTransportTarget
