import SameGPushOffRadius

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGPushOffCells
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualGlobalPlumbingCompatibility ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}
  (G : CompatiblePlumbingData cap S P)

theorem actual_s_lt_room : (radii G).s<G.jets.rooms.radius := by
  linarith [(radii G).s_pos,(radii G).twice_s_lt_room]

theorem delta_in_rho (delta : ℂ) (hd : delta∈ball (0:ℂ) (radii G).epsilon) :
    delta∈ball (0:ℂ) G.rho :=
  ball_subset_ball (radii G).epsilon_lt_rho.le hd

theorem input_in_delta (u : ℂ) (hu : u∈closedBall (0:ℂ) (radii G).s) :
    u∈ball (0:ℂ) G.delta :=
  mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt (radii G).s_lt_delta)

theorem actual_left_offset_small (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) : leftOffset G i delta∈ball (0:ℂ) (radii G).s := by
  apply mem_ball_zero_iff.mpr
  simpa only [leftOffset,norm_neg] using left_A_small G i delta hd

theorem actual_right_offset_small (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) : rightOffset G i delta∈ball (0:ℂ) (radii G).s := by
  apply mem_ball_zero_iff.mpr
  simpa only [rightOffset,norm_neg] using right_A_small G i delta hd

theorem actual_left_opposite_small (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) :
    (G.jets.left i).change.B delta∈ball (0:ℂ) G.delta :=
  mem_ball_zero_iff.mpr ((left_B_small G i delta hd).trans (radii G).s_lt_delta)

theorem actual_right_opposite_small (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) :
    (G.jets.right i).change.B delta∈ball (0:ℂ) G.delta :=
  mem_ball_zero_iff.mpr ((right_B_small G i delta hd).trans (radii G).s_lt_delta)

theorem actual_left_source_interior (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) : leftSource G i delta∈interior S :=
  (G.source_interior i).2 ⟨(G.jets.left i).change.B delta,
    ball_subset_closedBall (actual_left_opposite_small G i delta hd),rfl⟩

theorem actual_right_source_interior (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) : rightSource G i delta∈interior S :=
  (G.source_interior i).1 ⟨(G.jets.right i).change.B delta,
    ball_subset_closedBall (actual_right_opposite_small G i delta hd),rfl⟩

theorem actual_room_closed_target (i : P.representatives) :
    closedPolydisk G.jets.rooms.radius⊆(P.normal_form i).chart.target := by
  simpa only [G.jets.rooms.same_radius i,G.jets.rooms.same_chart i] using
    (G.jets.rooms.plumbing i).closed_target

theorem actual_room_right_axis (i : P.representatives) (v : ℂ)
    (hv : v∈closedBall (0:ℂ) G.jets.rooms.radius) :
    (P.normal_form i).chart.symm (0,v)=cap (i.val.val.2+v) := by
  have hh := (G.jets.rooms.plumbing i).right_eq v
    (by simpa only [G.jets.rooms.same_radius i] using hv)
  simpa only [G.jets.rooms.same_chart i,H1] using hh

theorem actual_room_left_axis (i : P.representatives) (u : ℂ)
    (hu : u∈closedBall (0:ℂ) G.jets.rooms.radius) :
    (P.normal_form i).chart.symm (u,0)=cap (i.val.val.1+u) := by
  have hh := (G.jets.rooms.plumbing i).left_eq u
    (by simpa only [G.jets.rooms.same_radius i] using hu)
  simpa only [G.jets.rooms.same_chart i,H0] using hh

theorem actual_left_coordinates (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon)
    (u : ℂ) (hu : u∈closedBall (0:ℂ) (radii G).s) :
    (u+(G.jets.left i).change.A delta,(G.jets.left i).change.B delta)∈closedPolydisk G.jets.rooms.radius := by
  constructor
  · apply mem_closedBall_zero_iff.mpr
    apply le_of_lt
    calc
      ‖u+(G.jets.left i).change.A delta‖ ≤ ‖u‖+‖(G.jets.left i).change.A delta‖ := norm_add_le _ _
      _ ≤ (radii G).s+‖(G.jets.left i).change.A delta‖ := add_le_add_left (mem_closedBall_zero_iff.mp hu) _
      _ < (radii G).s+(radii G).s := add_lt_add_right (left_A_small G i delta hd) _
      _ = 2*(radii G).s := by ring
      _ < G.jets.rooms.radius := (radii G).twice_s_lt_room
  · exact mem_closedBall_zero_iff.mpr ((left_B_small G i delta hd).trans (actual_s_lt_room G)).le

theorem actual_right_coordinates (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon)
    (v : ℂ) (hv : v∈closedBall (0:ℂ) (radii G).s) :
    ((G.jets.right i).change.B delta,v+(G.jets.right i).change.A delta)∈closedPolydisk G.jets.rooms.radius := by
  constructor
  · exact mem_closedBall_zero_iff.mpr ((right_B_small G i delta hd).trans (actual_s_lt_room G)).le
  · apply mem_closedBall_zero_iff.mpr
    apply le_of_lt
    calc
      ‖v+(G.jets.right i).change.A delta‖ ≤ ‖v‖+‖(G.jets.right i).change.A delta‖ := norm_add_le _ _
      _ ≤ (radii G).s+‖(G.jets.right i).change.A delta‖ := add_le_add_left (mem_closedBall_zero_iff.mp hv) _
      _ < (radii G).s+(radii G).s := add_lt_add_right (right_A_small G i delta hd) _
      _ = 2*(radii G).s := by ring
      _ < G.jets.rooms.radius := (radii G).twice_s_lt_room

theorem actual_left_formula (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon)
    (u : ℂ) (hu : u∈closedBall (0:ℂ) (radii G).s) :
    leftPush G i delta u=(P.normal_form i).chart.symm
      (u+(G.jets.left i).change.A delta,(G.jets.left i).change.B delta) :=
  (G.left_matches i u (input_in_delta G u hu) delta (delta_in_rho G delta hd)).trans
    (congrArg (H0 (P.normal_form i)) ((G.jets.left i).change.formula u delta))

theorem actual_right_formula (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon)
    (v : ℂ) (hv : v∈closedBall (0:ℂ) (radii G).s) :
    rightPush G i delta v=(P.normal_form i).chart.symm
      ((G.jets.right i).change.B delta,v+(G.jets.right i).change.A delta) :=
  (G.right_matches i v (input_in_delta G v hv) delta (delta_in_rho G delta hd)).trans
    (congrArg (H1 (P.normal_form i)) ((G.jets.right i).change.formula v delta))

theorem actual_left_in_room (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon)
    (u : ℂ) (hu : u∈closedBall (0:ℂ) (radii G).s) :
    leftPush G i delta u∈closedRoom P i G.jets.rooms.radius :=
  ⟨_,actual_left_coordinates G i delta hd u hu,(actual_left_formula G i delta hd u hu).symm⟩

theorem actual_right_in_room (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon)
    (v : ℂ) (hv : v∈closedBall (0:ℂ) (radii G).s) :
    rightPush G i delta v∈closedRoom P i G.jets.rooms.radius :=
  ⟨_,actual_right_coordinates G i delta hd v hv,(actual_right_formula G i delta hd v hv).symm⟩

theorem actual_left_push_chart (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon)
    (u : ℂ) (hu : u∈closedBall (0:ℂ) (radii G).s) :
    (P.normal_form i).chart (leftPush G i delta u)=
      (u+(G.jets.left i).change.A delta,(G.jets.left i).change.B delta) :=
  (congrArg (P.normal_form i).chart (actual_left_formula G i delta hd u hu)).trans
    ((P.normal_form i).chart.toOpenPartialHomeomorph.right_inv
      (actual_room_closed_target G i (actual_left_coordinates G i delta hd u hu)))

theorem actual_right_push_chart (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon)
    (v : ℂ) (hv : v∈closedBall (0:ℂ) (radii G).s) :
    (P.normal_form i).chart (rightPush G i delta v)=
      ((G.jets.right i).change.B delta,v+(G.jets.right i).change.A delta) :=
  (congrArg (P.normal_form i).chart (actual_right_formula G i delta hd v hv)).trans
    ((P.normal_form i).chart.toOpenPartialHomeomorph.right_inv
      (actual_room_closed_target G i (actual_right_coordinates G i delta hd v hv)))

theorem actual_left_point (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) : leftPoint G i delta=cap (leftSource G i delta) := by
  have hu := ball_subset_closedBall (actual_left_offset_small G i delta hd)
  have hh := actual_left_formula G i delta hd (leftOffset G i delta) hu
  have hB : (G.jets.left i).change.B delta∈closedBall (0:ℂ) G.jets.rooms.radius :=
    mem_closedBall_zero_iff.mpr ((left_B_small G i delta hd).trans (actual_s_lt_room G)).le
  have heq : leftPoint G i delta=(P.normal_form i).chart.symm (0,(G.jets.left i).change.B delta) := by
    simpa only [leftPoint,leftOffset,neg_add_cancel] using hh
  exact heq.trans (actual_room_right_axis G i _ hB)

theorem actual_right_point (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) : rightPoint G i delta=cap (rightSource G i delta) := by
  have hv := ball_subset_closedBall (actual_right_offset_small G i delta hd)
  have hh := actual_right_formula G i delta hd (rightOffset G i delta) hv
  have hB : (G.jets.right i).change.B delta∈closedBall (0:ℂ) G.jets.rooms.radius :=
    mem_closedBall_zero_iff.mpr ((right_B_small G i delta hd).trans (actual_s_lt_room G)).le
  have heq : rightPoint G i delta=(P.normal_form i).chart.symm ((G.jets.right i).change.B delta,0) := by
    simpa only [rightPoint,rightOffset,neg_add_cancel] using hh
  exact heq.trans (actual_room_left_axis G i _ hB)

end Poincare4D.ActualSameGPushOffCells
#print axioms Poincare4D.ActualSameGPushOffCells.actual_left_point
