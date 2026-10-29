import OriginalBranchSeparationCore
import ControlledCollarShrinkCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteCollars
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing ActualOriginalJointWholeSource ActualOriginalResidualNormalTubes

theorem finiteOriginalCollarsTarget_holds : finiteOriginalCollarsTarget := by
  intro X _ _ _ _ cap g S C J D B
  classical
  let : Finite (BranchIndex cap g S C) := original_branch_index_finite J
  let cores := fun i => range (bundleCore (branchBundle D i (B i)))
  have hCompact : ∀ i,IsCompact (cores i) := fun i => bundle_core_compact _
  have hDisjoint := original_core_disjoint D B
  obtain ⟨V,hOpen,hCore,hSep⟩ := finite_compact_open_separation cores hCompact hDisjoint
  let shrinks := fun i => Classical.choice (produce_controlled_collar_shrink
    (branchBundle D i (B i)) (V i) (hOpen i) (hCore i))
  have hImages : ∀ i,range (bundleMap (branchBundle D i (B i))
      (shrinks i).collar.room.eps (shrinks i).collar.room.eta)⊆V i := by
    intro i z hz
    obtain ⟨p,rfl⟩ := hz
    exact (shrinks i).image_in (mem_univ p)
  exact ⟨{
    index_finite := inferInstance
    core_compact := hCompact
    core_disjoint := hDisjoint
    V := V
    V_open := hOpen
    core_in := hCore
    V_disjoint := hSep
    shrink := shrinks
    images_disjoint := fun i j h => (hSep h).mono (hImages i) (hImages j)
    compact_support := isCompact_iUnion (fun i => (shrinks i).collar.compact) }⟩

end Poincare4D.ActualOriginalFiniteCollars
#print axioms Poincare4D.ActualOriginalFiniteCollars.finiteOriginalCollarsTarget_holds
