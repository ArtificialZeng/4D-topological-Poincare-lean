import NativePatchTransitionCore
import GraphQuotientTopologyCore
import OriginalPatchMarksCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalPatchGluing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalOpenWindows
open ActualOriginalTubeWindows ActualOriginalOpenNeighborhood

theorem markedPatchGluingTarget_holds : markedPatchGluingTarget := by
  intro X _ _ _ _ cap g S C J D B H L N
  obtain ⟨G⟩ := patchGeometryTarget_holds _ cap g S C J D B H L N
  exact ⟨{
    geometry := G
    relation_iff := graph_relation_iff N
    toPhysical := nativeGraphHomeomorph N
    toPhysical_mk := nativeGraphHomeomorph_mk N
    patch_openEmbedding := native_quotient_patch_embedding N
    cap_zero_mark := fun z => (nativeGraphHomeomorph_mk N _).trans (cap_zero_physical L z)
    opposing_zero_mark := fun z => (nativeGraphHomeomorph_mk N _).trans (opposing_zero_physical L z)
    foot_axis_mark := by
      intro i z hz
      obtain ⟨v,hv,hPhysical⟩ := original_foot_representative D B i z hz
      exact ⟨v,hv,(nativeGraphHomeomorph_mk N _).trans hPhysical⟩
    inner_interior := inner_interior_iff L
    inner_frontier := inner_frontier_iff L
    inner_tube_mark := by
      intro i p
      obtain ⟨u,hu⟩ := inner_tube_representative L i p
      exact ⟨u,hu,(nativeGraphHomeomorph_mk N _).trans hu⟩
    inner_graph := inner_actual_graph N }⟩

end Poincare4D.ActualOriginalPatchGluing
#print axioms Poincare4D.ActualOriginalPatchGluing.markedPatchGluingTarget_holds
