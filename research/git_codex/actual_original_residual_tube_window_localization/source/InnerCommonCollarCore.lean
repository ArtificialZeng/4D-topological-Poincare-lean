import BoundaryWindowSupplyCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalTubeWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalOpenWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (W : FiniteAttachingWindows D B H)
  (Tc : ExistingTubeRefinement D.capTube (capCaller D H))
  (Tg : ExistingTubeRefinement D.opposingTube (opposingCaller D H))

include W in
/-- Reuse actual same-map open control with the ALREADY chosen old collar as
its retained input. Only smaller INNER cuts change; no wide-window survival claim. -/
theorem produce_inner_common_collars (hSource : ResidualSourceBoundary J) :
    Nonempty (∀ i,ControlledCollarShrink (innerBundle D H i)
      (oldWindow H i ∩ (if branchIsCap i=true then actualTubeImage Tc.tube else actualTubeImage Tg.tube))) := by
  have hOpen : ∀ i,IsOpen
      (oldWindow H i ∩ (if branchIsCap i=true then actualTubeImage Tc.tube else actualTubeImage Tg.tube)) := by
    intro i
    apply (W.recognition i).ambient_open.inter
    split_ifs
    · exact actual_tube_image_open Tc.tube
    · exact actual_tube_image_open Tg.tube
  have hCore : ∀ i,range (bundleCore (innerBundle D H i))⊆
      oldWindow H i ∩ (if branchIsCap i=true then actualTubeImage Tc.tube else actualTubeImage Tg.tube) := by
    intro i z hz
    have hzOld : z∈range (bundleCore (branchBundle D i (B i))) := hz
    exact ⟨(W.recognition i).core_inside hzOld,
      original_cores_in_refined_images D B hSource Tc.tube Tg.tube i hzOld⟩
  exact ⟨fun i => Classical.choice (produce_controlled_collar_shrink (innerBundle D H i) _
    (hOpen i) (hCore i))⟩

end Poincare4D.ActualOriginalTubeWindows
#print axioms Poincare4D.ActualOriginalTubeWindows.produce_inner_common_collars
