import OriginalImmersionMain
import OriginalNativeImmersionTarget
import OriginalNativeGermMain
import ProtectedGermMain
import ProtectedDiskTarget
import OrigTorusIncTarget
import OriginalNativeGermTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalControlledImmersion
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour)


theorem originalNativeControlledImmersionTarget_holds : originalNativeControlledImmersionTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,d,hF,hGlue,hRange,hd,hRank,hdInt,hdCont,r,hr,hrK,hdGerm,
    C,hC,hCS,hGerm,H,hEnds,hFixed,hOutside,hAll,hAllOriginal,hEndOriginal⟩ :=
    originalControlledImmersionTarget_holds T hT w
  obtain ⟨ψ,hSource,hCentre,hFormula,hDet,hTransport⟩ :=
    ActualOriginalNativeGermTransport.originalNativeGermTransportTarget_holds T hT w F hGlue
  obtain ⟨hNative,hDiff,hTrans⟩ := hTransport d hdGerm
  exact ⟨F,d,hF,hGlue,hRange,hd,hRank,hdInt,hdCont,r,hr,hrK,hdGerm,
    C,hC,hCS,hGerm,H,hEnds,hFixed,hOutside,hAll,hAllOriginal,hEndOriginal,
    ψ,hSource,hCentre,hFormula,hDet,hNative,hDiff,hTrans⟩

theorem originalNativeControlledImmersion_raw :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let z0 := (originalDiskGluing T w (originalHit T w) : ℂ)
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    let neg := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let E := c.toPartialEquiv '' unitTorus
    ∃ F d : ℂ → ieSet T (T.children 1 w).1,
      Continuous F ∧
      (∀ y, F (originalDiskGluing T w y) = truncC3Map T w y) ∧
      range F = range (truncC3Map T w) ∧
      ContMDiff IPlane JFour ∞ d ∧
      (∀ z ∈ (OriginalExpandedDisk T w : Set ℂ), Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z, JFour.IsInteriorPoint (d z)) ∧ Continuous d ∧
      ∃ r : ℝ, 0<r ∧ closedBall z0 r ⊆ ball 0 R ∧
        (d =ᶠ[𝓝 z0] F) ∧
        ∃ C : Set ℂ, IsCompact C ∧ C ⊆ ball 0 (3*R) ∧
          (∀ z, z∉C → d =ᶠ[𝓝 z] F) ∧
          ∃ H : ContinuousMap (unitInterval × ℂ) (ieSet T (T.children 1 w).1),
            (∀ z, H (0,z)=F z ∧ H (1,z)=d z) ∧
            (∀ t z, z∈closedBall z0 r → H (t,z)=F z) ∧
            (∀ t z, z∉ball 0 (3*R) → H (t,z)=F z) ∧
            (∀ t z, z∈(OriginalExpandedDisk T w : Set ℂ) → (H (t,z)∈E ↔ z=z0)) ∧
            (∀ t, OriginalSingleTorusIncidence c (crossingAngles neg).1
              (-(crossingAngles neg).2)
              (fun y : OriginalExpandedDisk T w => H (t,(y:ℂ)))
              (originalDiskGluing T w (originalHit T w))) ∧
            OriginalSingleTorusIncidence c (crossingAngles neg).1
              (-(crossingAngles neg).2)
              (fun y : OriginalExpandedDisk T w => d (y:ℂ))
              (originalDiskGluing T w (originalHit T w)) ∧
            ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
              (1/8,7/36)∈ψ.source ∧
              ψ (1/8,7/36)=originalDiskGluing T w (originalHit T w) ∧
              (∀ x∈ψ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
                (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w) neg x) ∧
              0 < sourcePlaneDet
                (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (1,0))
                (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (0,1)) ∧
              (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => d y) ψ
                =ᶠ[𝓝 nativeCrossing] nativeTrack c neg) ∧
              MDifferentiableAt 𝓘(ℝ,E2) JFour
                (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => d y) ψ) nativeCrossing ∧
              NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
                (originalTorusPatch c (crossingAngles neg).1 (-(crossingAngles neg).2))
                (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => d y) ψ) 0 nativeCrossing
 := originalNativeControlledImmersionTarget_holds
end Poincare4D.ActualOriginalControlledImmersion
#print axioms Poincare4D.ActualOriginalControlledImmersion.originalNativeControlledImmersionTarget_holds
#print axioms Poincare4D.ActualOriginalControlledImmersion.originalNativeControlledImmersion_raw
