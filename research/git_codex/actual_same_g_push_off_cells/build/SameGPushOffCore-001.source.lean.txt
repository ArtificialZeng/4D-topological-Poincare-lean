import SameGPushOffGeometry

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

/-- SAME P's exact CLOSED-room preimage controls the ENTIRE original cap,
not just the two selected source parametrizations. -/
theorem actual_whole_source_feet (i : P.representatives) (z : ℂ) (hz : z∈S)
    (hroom : cap z∈closedRoom P i G.jets.rooms.radius) :
    z∈sourceClosedBall i.val.val.1 G.jets.rooms.radius ∪
      sourceClosedBall i.val.val.2 G.jets.rooms.radius := by
  have hh : z∈S ∩ cap ⁻¹' closedRoom P i G.jets.rooms.radius := ⟨hz,hroom⟩
  rw [G.jets.rooms.preimage_exact i] at hh
  exact hh.2

theorem actual_left_collision (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) (hne : delta≠0)
    (u : ℂ) (hu : u∈closedBall (0:ℂ) (radii G).s) (z : ℂ) (hz : z∈S) :
    cap z=leftPush G i delta u ↔ u=leftOffset G i delta ∧ z=leftSource G i delta := by
  constructor
  · intro h
    have hroom : cap z∈closedRoom P i G.jets.rooms.radius := by
      rw [h]
      exact actual_left_in_room G i delta hd u hu
    have hc := congrArg (P.normal_form i).chart h
    rw [actual_left_push_chart G i delta hd u hu] at hc
    rcases actual_whole_source_feet G i z hz hroom with hl|hr
    · rw [P.source_left_axis i z (G.jets.rooms.left_source i hl)] at hc
      have he : (G.jets.left i).change.B delta=0 := (congrArg Prod.snd hc).symm
      exact False.elim (hne ((G.jets.left i).change.B.injective (he.trans (map_zero (G.jets.left i).change.B).symm)))
    · rw [P.source_right_axis i z (G.jets.rooms.right_source i hr)] at hc
      constructor
      · exact eq_neg_iff_add_eq_zero.mpr (congrArg Prod.fst hc).symm
      · simpa only [leftSource,add_comm] using
          (sub_eq_iff_eq_add.mp (congrArg Prod.snd hc))
  · rintro ⟨rfl,rfl⟩
    exact (actual_left_point G i delta hd).symm

theorem actual_right_collision (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) (hne : delta≠0)
    (v : ℂ) (hv : v∈closedBall (0:ℂ) (radii G).s) (z : ℂ) (hz : z∈S) :
    cap z=rightPush G i delta v ↔ v=rightOffset G i delta ∧ z=rightSource G i delta := by
  constructor
  · intro h
    have hroom : cap z∈closedRoom P i G.jets.rooms.radius := by
      rw [h]
      exact actual_right_in_room G i delta hd v hv
    have hc := congrArg (P.normal_form i).chart h
    rw [actual_right_push_chart G i delta hd v hv] at hc
    rcases actual_whole_source_feet G i z hz hroom with hl|hr
    · rw [P.source_left_axis i z (G.jets.rooms.left_source i hl)] at hc
      constructor
      · exact eq_neg_iff_add_eq_zero.mpr (congrArg Prod.snd hc).symm
      · simpa only [rightSource,add_comm] using
          (sub_eq_iff_eq_add.mp (congrArg Prod.fst hc))
    · rw [P.source_right_axis i z (G.jets.rooms.right_source i hr)] at hc
      have he : (G.jets.right i).change.B delta=0 := (congrArg Prod.fst hc).symm
      exact False.elim (hne ((G.jets.right i).change.B.injective (he.trans (map_zero (G.jets.right i).change.B).symm)))
  · rintro ⟨rfl,rfl⟩
    exact (actual_right_point G i delta hd).symm

theorem actual_left_point_chart (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) :
    (P.normal_form i).chart (leftPoint G i delta)=(0,(G.jets.left i).change.B delta) := by
  simpa only [leftPoint,leftOffset,neg_add_cancel] using actual_left_push_chart G i delta hd
    (leftOffset G i delta) (ball_subset_closedBall (actual_left_offset_small G i delta hd))

theorem actual_right_point_chart (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) :
    (P.normal_form i).chart (rightPoint G i delta)=((G.jets.right i).change.B delta,0) := by
  simpa only [rightPoint,rightOffset,neg_add_cancel] using actual_right_push_chart G i delta hd
    (rightOffset G i delta) (ball_subset_closedBall (actual_right_offset_small G i delta hd))

theorem actual_physical_distinct (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) (hne : delta≠0) :
    leftPoint G i delta≠rightPoint G i delta := by
  intro h
  have he := congrArg (P.normal_form i).chart h
  rw [actual_left_point_chart G i delta hd,actual_right_point_chart G i delta hd] at he
  have hb : (G.jets.right i).change.B delta=0 := (congrArg Prod.fst he).symm
  exact hne ((G.jets.right i).change.B.injective (hb.trans (map_zero (G.jets.right i).change.B).symm))

theorem actual_left_hits (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) (hne : delta≠0) :
    leftHits G (radii G).s i delta={(leftSource G i delta,leftOffset G i delta)} := by
  ext p
  change (p.1∈S ∧ p.2∈closedBall (0:ℂ) (radii G).s ∧ cap p.1=leftPush G i delta p.2) ↔
    p=(leftSource G i delta,leftOffset G i delta)
  constructor
  · rintro ⟨hz,hu,h⟩
    obtain ⟨hU,hZ⟩ := (actual_left_collision G i delta hd hne p.2 hu p.1 hz).mp h
    exact Prod.ext hZ hU
  · rintro rfl
    exact ⟨interior_subset (actual_left_source_interior G i delta hd),
      ball_subset_closedBall (actual_left_offset_small G i delta hd),(actual_left_point G i delta hd).symm⟩

theorem actual_right_hits (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) (hne : delta≠0) :
    rightHits G (radii G).s i delta={(rightSource G i delta,rightOffset G i delta)} := by
  ext p
  change (p.1∈S ∧ p.2∈closedBall (0:ℂ) (radii G).s ∧ cap p.1=rightPush G i delta p.2) ↔
    p=(rightSource G i delta,rightOffset G i delta)
  constructor
  · rintro ⟨hz,hv,h⟩
    obtain ⟨hV,hZ⟩ := (actual_right_collision G i delta hd hne p.2 hv p.1 hz).mp h
    exact Prod.ext hZ hV
  · rintro rfl
    exact ⟨interior_subset (actual_right_source_interior G i delta hd),
      ball_subset_closedBall (actual_right_offset_small G i delta hd),(actual_right_point G i delta hd).symm⟩

theorem actual_points_in_room (i : P.representatives) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) :
    physicalPoints G i delta⊆closedRoom P i G.jets.rooms.radius := by
  intro z hz
  rcases hz with h|h
  · rw [h]
    exact actual_left_in_room G i delta hd _
      (ball_subset_closedBall (actual_left_offset_small G i delta hd))
  · have he : z=rightPoint G i delta := h
    rw [he]
    exact actual_right_in_room G i delta hd _
      (ball_subset_closedBall (actual_right_offset_small G i delta hd))

theorem actual_cross_disjoint (i j : P.representatives) (hij : i≠j) (delta eta : ℂ)
    (hd : delta∈ball (0:ℂ) (radii G).epsilon) (he : eta∈ball (0:ℂ) (radii G).epsilon) :
    Disjoint (physicalPoints G i delta) (physicalPoints G j eta) :=
  (G.jets.rooms.room_pairwise hij).mono (actual_points_in_room G i delta hd) (actual_points_in_room G j eta he)

end Poincare4D.ActualSameGPushOffCells
#print axioms Poincare4D.ActualSameGPushOffCells.actual_left_collision
#print axioms Poincare4D.ActualSameGPushOffCells.actual_cross_disjoint
