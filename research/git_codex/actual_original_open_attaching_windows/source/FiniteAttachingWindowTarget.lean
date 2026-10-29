import OpenAttachingWindowTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

/-- Every window uses the EXACT already selected shrink collar/cuts, retaining
its old dependent original branch packet. Empty families are included. -/
structure FiniteAttachingWindows (D : ResidualTubePair cap g S C J)
    (B : ∀ i : BranchIndex cap g S C,BranchPacket D i) (H : SeparatedOriginalCollars D B) where
  recognition : ∀ i,AttachingWindowRecognition (branchBundle D i (B i)) (H.shrink i).collar
  window_in : ∀ i,openAttachingWindow (branchBundle D i (B i)) (H.shrink i).collar⊆H.V i
  closure_in : ∀ i,closure (openAttachingWindow (branchBundle D i (B i)) (H.shrink i).collar)⊆H.V i
  windows_disjoint : Pairwise (fun i j => Disjoint
    (openAttachingWindow (branchBundle D i (B i)) (H.shrink i).collar)
    (openAttachingWindow (branchBundle D j (B j)) (H.shrink j).collar))
  closures_disjoint : Pairwise (fun i j => Disjoint
    (closure (openAttachingWindow (branchBundle D i (B i)) (H.shrink i).collar))
    (closure (openAttachingWindow (branchBundle D j (B j)) (H.shrink j).collar)))
  compact_closure_support : IsCompact (⋃ i,closure
    (openAttachingWindow (branchBundle D i (B i)) (H.shrink i).collar))

def finiteAttachingWindowsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B),Nonempty (FiniteAttachingWindows D B H)

end Poincare4D.ActualOriginalOpenWindows
#print axioms Poincare4D.ActualOriginalOpenWindows.finiteAttachingWindowsTarget
