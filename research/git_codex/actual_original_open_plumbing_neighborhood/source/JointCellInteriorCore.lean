import JointInteriorSourceCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenNeighborhood
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource

theorem jointCellInteriorTarget_holds : jointCellInteriorTarget := by
  intro X _ _ _ _ cap g S C J hWhole
  let E : ∀ j, {z : X // z∈interior (jointCells J.mixed J.capSelf J.opposingSelf j)} ≃ₜ
      {v : ℂ × ℂ // v∈openPolydisk (cellRadius J j)} := by
    rintro (p|q|q)
    · exact mixedInteriorHomeomorph (J.mixed.localData p)
    · exact mixedInteriorHomeomorph (J.capSelf.localData q).localData
    · exact mixedInteriorHomeomorph (J.opposingSelf.localData q).localData
  exact ⟨{
    toModel := E
    toModel_apply := by rintro (p|q|q) z <;> rfl
    interior_chart := by
      rintro (p|q|q)
      · exact mixed_interior_chart (J.mixed.localData p)
      · exact mixed_interior_chart (J.capSelf.localData q).localData
      · exact mixed_interior_chart (J.opposingSelf.localData q).localData
    closure_cell := by
      rintro (p|q|q)
      · exact closure_mixed_interior (J.mixed.localData p)
      · exact closure_mixed_interior (J.capSelf.localData q).localData
      · exact closure_mixed_interior (J.opposingSelf.localData q).localData
    cap_preimage := joint_cap_open_preimage J hWhole
    opposing_preimage := joint_opposing_open_preimage J hWhole
    cap_feet_union := joint_cap_open_union J
    opposing_feet_union := joint_opposing_open_union J }⟩

end Poincare4D.ActualOriginalOpenNeighborhood
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.jointCellInteriorTarget_holds
