import SameGPushOffCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGPushOffCells
open Set Function Filter Metric Topology

/-- Actual current G, all original labels and whole cap source only. Uniform
numeric control and all collision/room/singleton facts are supplied internally. -/
theorem sameGPushOffCellsTarget_holds : sameGPushOffCellsTarget := by
  intro X _ _ _ _ cap S P G
  refine ⟨{
    s := (radii G).s
    epsilon := (radii G).epsilon
    s_pos := (radii G).s_pos
    s_lt_delta := (radii G).s_lt_delta
    s_lt_room := actual_s_lt_room G
    epsilon_pos := (radii G).epsilon_pos
    epsilon_lt_rho := (radii G).epsilon_lt_rho
    left_offset_small := actual_left_offset_small G
    right_offset_small := actual_right_offset_small G
    left_opposite_small := actual_left_opposite_small G
    right_opposite_small := actual_right_opposite_small G
    left_source_interior := actual_left_source_interior G
    right_source_interior := actual_right_source_interior G
    left_in_room := actual_left_in_room G
    right_in_room := actual_right_in_room G
    left_collision := actual_left_collision G
    right_collision := actual_right_collision G
    left_actual := actual_left_point G
    right_actual := actual_right_point G
    left_chart := actual_left_point_chart G
    right_chart := actual_right_point_chart G
    physical_distinct := actual_physical_distinct G
    left_source_pairs := actual_left_hits G
    right_source_pairs := actual_right_hits G
    left_count := ?_
    right_count := ?_
    points_in_room := actual_points_in_room G
    cross_disjoint := actual_cross_disjoint G
  }⟩
  · intro i delta hd hne
    rw [actual_left_hits G i delta hd hne]
    exact Set.ncard_singleton _
  · intro i delta hd hne
    rw [actual_right_hits G i delta hd hne]
    exact Set.ncard_singleton _

end Poincare4D.ActualSameGPushOffCells
#print axioms Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget_holds
