import OriginalAmbientExtensionMain
import ProtectedGermMain
import ProtectedDiskTarget
import OrigTorusIncTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalControlledImmersion
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour)

/-- Genuine entire original disk immersion with SAME protected torus incidence
through one compactly supported homotopy of an actual original extension.
The outer disk boundary may move; no embeddedness/Whitney framing is asserted. -/
def originalControlledImmersionTarget : Prop :=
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
              (originalDiskGluing T w (originalHit T w))
end Poincare4D.ActualOriginalControlledImmersion
#print axioms Poincare4D.ActualOriginalControlledImmersion.originalControlledImmersionTarget
