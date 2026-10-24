import DiskFoldbackCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalDiskFoldback
open Set Metric Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas.Incoming (ieSet)

theorem originalDiskExtensionTarget_holds : originalDiskExtensionTarget := by
  intro T w
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  have hR : 0<R := mul_pos (by norm_num [t₁]) (FiniteKinkPorts.outerRadius_pos _)
  obtain ⟨_,_,_,f,hf,hglue,hrange⟩ := originalDiskSourceTarget_holds T w
  obtain ⟨F,hF,heq,hFrange,hout⟩ := compactDiskExtensionTarget_holds _ R hR f hf
  refine ⟨F,hF,fun z => (heq (originalDiskGluing T w z)).trans (hglue z),hFrange.trans hrange,?_⟩
  intro z hz
  exact (hout z hz).trans (heq ⟨0,by simpa using hR.le⟩).symm

theorem compactDiskExtension_raw :
  ∀ (X : Type) [TopologicalSpace X] (R : ℝ) (hR : 0<R)
    (f : closedBall (0:ℂ) R → X), Continuous f →
    ∃ F : ℂ → X, Continuous F ∧
      (∀ z : closedBall (0:ℂ) R, F z = f z) ∧
      range F = range f ∧
      ∀ z : ℂ, 2*R ≤ ‖z‖ → F z = f ⟨0,by simpa using hR.le⟩ :=
  compactDiskExtensionTarget_holds

theorem originalDiskExtension_raw :
  ∀ (T : LevelTree) (w : Vertex T 2),
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    ∃ F : ℂ → ieSet T (T.children 1 w).1, Continuous F ∧
      (∀ z, F (originalDiskGluing T w z) = truncC3Map T w z) ∧
      range F = range (truncC3Map T w) ∧
      ∀ z : ℂ, 2*R ≤ ‖z‖ → F z = F 0 :=
  originalDiskExtensionTarget_holds
end Poincare4D.ActualOriginalDiskFoldback
#print axioms Poincare4D.ActualOriginalDiskFoldback.originalDiskExtensionTarget_holds
#print axioms Poincare4D.ActualOriginalDiskFoldback.compactDiskExtension_raw
#print axioms Poincare4D.ActualOriginalDiskFoldback.originalDiskExtension_raw
