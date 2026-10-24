import OriginalDiskSourceMain
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalDiskFoldback
open Set Metric Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas.Incoming (ieSet)

def compactDiskExtensionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (R : ℝ) (hR : 0<R)
    (f : closedBall (0:ℂ) R → X), Continuous f →
    ∃ F : ℂ → X, Continuous F ∧
      (∀ z : closedBall (0:ℂ) R, F z = f z) ∧
      range F = range f ∧
      ∀ z : ℂ, 2*R ≤ ‖z‖ → F z = f ⟨0,by simpa using hR.le⟩

def originalDiskExtensionTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    ∃ F : ℂ → ieSet T (T.children 1 w).1, Continuous F ∧
      (∀ z, F (originalDiskGluing T w z) = truncC3Map T w z) ∧
      range F = range (truncC3Map T w) ∧
      ∀ z : ℂ, 2*R ≤ ‖z‖ → F z = F 0
end Poincare4D.ActualOriginalDiskFoldback
#print axioms Poincare4D.ActualOriginalDiskFoldback.compactDiskExtensionTarget
#print axioms Poincare4D.ActualOriginalDiskFoldback.originalDiskExtensionTarget
