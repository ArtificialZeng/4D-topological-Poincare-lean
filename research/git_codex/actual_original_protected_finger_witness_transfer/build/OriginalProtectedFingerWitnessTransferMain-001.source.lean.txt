import OriginalProtectedFingerWitnessTransferCore
import OriginalProtectedFingerWitnessTransferLiteral
import OriginalQtProtectedCapFingerTarget
import OriginalImmersionCapPairTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalProtectedFingerWitnessTransfer
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour)

theorem exact_raw_original_protected_finger_witness_transfer :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let K := closedBall (0 : ℂ) R
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    let c := ieMarkedChart T v hT j
    let neg := T.sign 1 v j
    let Qt := c.toPartialEquiv '' unitTorus
    ∀ (F g : ℂ → ieSet T v),
    (
      let d := g
      Continuous F ∧
      (∀ y, F (originalDiskGluing T w y) = truncC3Map T w y) ∧
      range F = range (truncC3Map T w) ∧
      ContMDiff IPlane JFour ∞ d ∧
      (∀ z ∈ (OriginalExpandedDisk T w : Set ℂ), Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z, JFour.IsInteriorPoint (d z)) ∧ Continuous d ∧
      ∃ r : ℝ, 0<r ∧ closedBall z₀ r ⊆ ball 0 R ∧
        (d =ᶠ[𝓝 z₀] F) ∧
        ∃ C : Set ℂ, IsCompact C ∧ C ⊆ ball 0 (3*R) ∧
          (∀ z, z∉C → d =ᶠ[𝓝 z] F) ∧
          ∃ H : ContinuousMap (unitInterval × ℂ) (ieSet T (T.children 1 w).1),
            (∀ z, H (0,z)=F z ∧ H (1,z)=d z) ∧
            (∀ t z, z∈closedBall z₀ r → H (t,z)=F z) ∧
            (∀ t z, z∉ball 0 (3*R) → H (t,z)=F z) ∧
            (∀ t z, z∈(OriginalExpandedDisk T w : Set ℂ) → (H (t,z)∈Qt ↔ z=z₀)) ∧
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
                (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => d y) ψ) 0 nativeCrossing) →
    ∀ (G : ℝ → ℂ → ieSet T v) (Pmove : Set ℂ),
      IsCompact Pmove → Pmove ⊆ ball (0 : ℂ) R →
      ContMDiff (𝓘(ℝ,ℝ).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => G q.1 q.2) →
      G 0 = g → (∀ t : ℝ, EqOn (G t) g Pmoveᶜ) →
      (∀ (t : ℝ) (x : ℂ), x ∈ K →
        Injective (mfderiv IPlane JFour (G t) x) ∧ JFour.IsInteriorPoint (G t x)) →
      (∀ t : ℝ, Disjoint ((G t) '' Pmove) Qt) →
      (
        let d := G 1
        Continuous F ∧
        (∀ y, F (originalDiskGluing T w y) = truncC3Map T w y) ∧
        range F = range (truncC3Map T w) ∧
        ContMDiff IPlane JFour ∞ d ∧
        (∀ z ∈ (OriginalExpandedDisk T w : Set ℂ), Injective (mfderiv IPlane JFour d z)) ∧
        (∀ z, JFour.IsInteriorPoint (d z)) ∧ Continuous d ∧
        ∃ r : ℝ, 0<r ∧ closedBall z₀ r ⊆ ball 0 R ∧
          (d =ᶠ[𝓝 z₀] F) ∧
          ∃ C : Set ℂ, IsCompact C ∧ C ⊆ ball 0 (3*R) ∧
            (∀ z, z∉C → d =ᶠ[𝓝 z] F) ∧
            ∃ H : ContinuousMap (unitInterval × ℂ) (ieSet T (T.children 1 w).1),
              (∀ z, H (0,z)=F z ∧ H (1,z)=d z) ∧
              (∀ t z, z∈closedBall z₀ r → H (t,z)=F z) ∧
              (∀ t z, z∉ball 0 (3*R) → H (t,z)=F z) ∧
              (∀ t z, z∈(OriginalExpandedDisk T w : Set ℂ) → (H (t,z)∈Qt ↔ z=z₀)) ∧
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
                  (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => d y) ψ) 0 nativeCrossing) ∧
      ∀ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
        (1/8,7/36) ∈ ψ.source →
        ψ (1/8,7/36) = originalDiskGluing T w (originalHit T w) →
        diskChartedC3 T w (fun y : OriginalExpandedDisk T w => G 1 y) ψ
          =ᶠ[𝓝 nativeCrossing] diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ :=
  originalProtectedFingerWitnessTransferTarget_literal.mp originalProtectedFingerWitnessTransferTarget_holds

end Poincare4D.ActualOriginalProtectedFingerWitnessTransfer

#print axioms Poincare4D.ActualOriginalProtectedFingerWitnessTransfer.exact_raw_original_protected_finger_witness_transfer
