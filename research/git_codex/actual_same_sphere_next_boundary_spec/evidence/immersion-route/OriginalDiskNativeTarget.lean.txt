import OriginalDiskIncidenceMain

/-! The retained original C3 chart on the genuine glued closed disk. This
transports the actual quotient map, local positive source orientation and
native transverse tangent to one genuine disk source. Global smoothness away
from the retained point, generic cap position and Whitney framing remain separate. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualThirdCoreTrack
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage

def diskChartedC3 (T : LevelTree) (w : Vertex T 2)
    (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
    (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)) (x : E2) :=
  f (ψ (e2Prod x))

def originalDiskNativeTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    ∃ (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
      (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)),
      Continuous f ∧ (∀ y, f (originalDiskGluing T w y) = truncC3Map T w y) ∧
      (1/8,7/36)∈ψ.source ∧ ψ (1/8,7/36)=originalDiskGluing T w (originalHit T w) ∧
      (∀ x∈ψ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
        (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w) negative x) ∧
      0 < sourcePlaneDet
        (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (1,0))
        (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (0,1)) ∧
      (diskChartedC3 T w f ψ =ᶠ[𝓝 nativeCrossing] nativeTrack c negative) ∧
      MDifferentiableAt 𝓘(ℝ,E2) JFour (diskChartedC3 T w f ψ) nativeCrossing ∧
      NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
        (originalTorusPatch c (crossingAngles negative).1 (-(crossingAngles negative).2))
        (diskChartedC3 T w f ψ) 0 nativeCrossing ∧
      OriginalSingleTorusIncidence c (crossingAngles negative).1 (-(crossingAngles negative).2) f
        (originalDiskGluing T w (originalHit T w))

end Poincare4D.ActualOriginalC3TransverseAssembly
#print Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskNativeTarget
