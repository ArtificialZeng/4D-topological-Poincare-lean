import OriginalSourceCircleSeparationCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameFamilySourceRooms
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalResidualPlumbingOverlap
open ActualFootProductIsotopy

/-- Finite tagged Hausdorff separation, pulled back on the genuine source
family and intersected with the SAME Q_i's actual open annulus. -/
theorem originalSameFamilySourceRoomsTarget_holds : originalSameFamilySourceRoomsTarget := by
  intro X _ _ _ _ cap g S C J D B H Q
  let : Finite (BranchIndex cap g S C) := H.index_finite
  obtain ⟨U,hUopen,hCircleU,hUsep⟩ := finite_compact_open_separation
    (taggedSourceCircle D B) (tagged_source_circle_compact D B)
    (tagged_source_circles_disjoint D B H)
  let W : BranchIndex cap g S C → Set ℂ := fun i =>
    (fun z : ℂ => (branchIsCap i,z)) ⁻¹' U i ∩ sourceBranchAnnulus D B Q i
  have hWopen : ∀ i, IsOpen (W i) := by
    intro i
    exact ((hUopen i).preimage (continuous_const.prodMk continuous_id)).inter
      (source_branch_annulus_open D B Q i)
  have hCircleW : ∀ i, sourceBranchCircle D B i ⊆ W i := by
    intro i z hz
    exact ⟨hCircleU i ⟨mem_singleton _,hz⟩,source_circle_in_actual_annulus D B Q i hz⟩
  have hWsep : Pairwise (fun i j => branchIsCap i = branchIsCap j → Disjoint (W i) (W j)) := by
    intro i j hij htag
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hzj' : (branchIsCap i,z) ∈ U j := by
      rw [htag]
      exact hzj.1
    exact Set.disjoint_left.mp (hUsep hij) hzi.1 hzj'
  exact ⟨{
    index_finite := H.index_finite
    circle_compact := source_circle_compact D B
    same_family_circle_disjoint := original_same_family_circle_disjoint D B H
    tagged_compact := tagged_source_circle_compact D B
    tagged_disjoint := tagged_source_circles_disjoint D B H
    W := W
    W_open := hWopen
    circle_in := hCircleW
    annulus_in := fun _ _ hz => hz.2
    same_family_disjoint := hWsep
  }⟩

end Poincare4D.ActualOriginalSameFamilySourceRooms
#print axioms Poincare4D.ActualOriginalSameFamilySourceRooms.originalSameFamilySourceRoomsTarget_holds
