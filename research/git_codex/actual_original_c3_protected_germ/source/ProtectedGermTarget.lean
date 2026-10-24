import OriginalDiskNativeMain
import SmoothInverse

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3ProtectedGerm
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour)

/-- ANY exact original extension has a protected open smooth immersed germ
in the original complex source, strictly inside the original expanded disk. -/
def originalC3ProtectedGermTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let z0 := (originalDiskGluing T w (originalHit T w) : ℂ)
    ∀ F : ℂ → ieSet T (T.children 1 w).1,
      (∀ y, F (originalDiskGluing T w y) = truncC3Map T w y) →
      ∃ V : Set ℂ, IsOpen V ∧ z0∈V ∧ V⊆ball 0 R ∧
        ∀ z∈V, ContMDiffAt IPlane JFour ∞ F z ∧
          Function.Injective (mfderiv IPlane JFour F z)

end Poincare4D.ActualOriginalC3ProtectedGerm
#print axioms Poincare4D.ActualOriginalC3ProtectedGerm.originalC3ProtectedGermTarget
