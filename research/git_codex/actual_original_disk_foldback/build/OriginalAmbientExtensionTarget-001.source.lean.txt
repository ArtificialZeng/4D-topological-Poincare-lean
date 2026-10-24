import DiskFoldbackMain
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalDiskFoldback
open Set Metric Function
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour)

/-- Actual original global extension, with the native interior and exterior
smoothness required by the relative immersion consumer. Global immersion and
smoothness ON the original disk are not assumed or asserted. -/
def originalAmbientExtensionTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    ∃ F : ℂ → ieSet T (T.children 1 w).1, Continuous F ∧
      (∀ z, F (originalDiskGluing T w z) = truncC3Map T w z) ∧
      range F = range (truncC3Map T w) ∧
      (∀ z : ℂ, 2*R ≤ ‖z‖ → F z = F 0) ∧
      (∀ z : ℂ, JFour.IsInteriorPoint (F z)) ∧
      ∀ z : ℂ, z ∉ closedBall 0 (2*R) → ContMDiffAt IPlane JFour ∞ F z
end Poincare4D.ActualOriginalDiskFoldback
#print axioms Poincare4D.ActualOriginalDiskFoldback.originalAmbientExtensionTarget
