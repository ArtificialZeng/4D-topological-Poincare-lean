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

/-- Same original extension F and terminal actual cap map, with every specified old chart read retained. -/
def originalProtectedFingerWitnessTransferTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let K := closedBall (0 : ℂ) R
    let c := ieMarkedChart T v hT j
    let Qt := c.toPartialEquiv '' unitTorus
    ∀ (F g : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g →
    ∀ (G : ℝ → ℂ → ieSet T v) (Pmove : Set ℂ),
      IsCompact Pmove → Pmove ⊆ ball (0 : ℂ) R →
      ContMDiff (𝓘(ℝ,ℝ).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => G q.1 q.2) →
      G 0 = g → (∀ t : ℝ, EqOn (G t) g Pmoveᶜ) →
      (∀ (t : ℝ) (x : ℂ), x ∈ K →
        Injective (mfderiv IPlane JFour (G t) x) ∧ JFour.IsInteriorPoint (G t x)) →
      (∀ t : ℝ, Disjoint ((G t) '' Pmove) Qt) →
      OriginalImmersionWitness T hT w F (G 1) ∧
      ∀ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
        (1/8,7/36) ∈ ψ.source →
        ψ (1/8,7/36) = originalDiskGluing T w (originalHit T w) →
        diskChartedC3 T w (fun y : OriginalExpandedDisk T w => G 1 y) ψ
          =ᶠ[𝓝 nativeCrossing] diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ

end Poincare4D.ActualOriginalProtectedFingerWitnessTransfer

#print axioms Poincare4D.ActualOriginalProtectedFingerWitnessTransfer.originalProtectedFingerWitnessTransferTarget
