import FiniteAttachingWindowTarget
import AttachingWindowRecognitionCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars

theorem finiteAttachingWindowsTarget_holds : finiteAttachingWindowsTarget := by
  intro X _ _ _ _ cap g S C J D B H
  let R := fun i => Classical.choice (attachingWindowRecognitionTarget_holds _
    (branchBundle D i (B i)) (H.shrink i).collar)
  have hEq : ∀ i,closure (openAttachingWindow (branchBundle D i (B i)) (H.shrink i).collar)=
      range (bundleMap (branchBundle D i (B i)) (H.shrink i).collar.room.eps (H.shrink i).collar.room.eta) :=
    fun i => ((R i).closure_eq).trans (R i).closed_range.symm
  have hClosedIn : ∀ i,closure (openAttachingWindow (branchBundle D i (B i)) (H.shrink i).collar)⊆H.V i := by
    intro i z hz
    rw [hEq i] at hz
    obtain ⟨p,rfl⟩ := hz
    exact (H.shrink i).image_in (mem_univ p)
  have hDis : Pairwise (fun i j => Disjoint
      (closure (openAttachingWindow (branchBundle D i (B i)) (H.shrink i).collar))
      (closure (openAttachingWindow (branchBundle D j (B j)) (H.shrink j).collar))) := by
    intro i j hij
    rw [hEq i,hEq j]
    exact H.images_disjoint hij
  exact ⟨{
    recognition := R
    window_in := fun i => subset_closure.trans (hClosedIn i)
    closure_in := hClosedIn
    windows_disjoint := fun _ _ hij => (hDis hij).mono subset_closure subset_closure
    closures_disjoint := hDis
    compact_closure_support := by simpa only [hEq] using H.compact_support }⟩

end Poincare4D.ActualOriginalOpenWindows
#print axioms Poincare4D.ActualOriginalOpenWindows.finiteAttachingWindowsTarget_holds
