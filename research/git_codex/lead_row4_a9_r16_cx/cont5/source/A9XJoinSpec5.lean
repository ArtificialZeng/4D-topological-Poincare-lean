import A9XJoinSupport5
import A9XJoinStageRank5
import A9XJoinAvoidTorus5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

theorem joinTrack_baseline_or_ordinary {Q : LevelTree} (a : PortIndex Q 1) (m : unitInterval)
    (z : Plane) :
    joinTrack a (m,z) = coreJoinBaseline a (m,z) ∨
    ∃ (j : Bool) (u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)),
      u.val < 1 ∧ (joinTrack a (m,z)).val = ordinaryJoinMotion a j (m,u,s) ∧
        (coreJoinBaseline a (m,z)).val = ordinaryJoinMotion a j (0,u,s) := by
  by_cases hz : z ∈ ordinaryTaperSupport a
  · obtain ⟨w,hw,rfl⟩ := hz
    let q := coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) w
    have he : ∃ (j : Bool) (u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)),
        (ordinaryJoinMark a j s,u) = q := by
      rcases hw with ⟨p,_,hp⟩ | ⟨p,_,hp⟩
      · exact ⟨false,p.2,p.1,hp⟩
      · exact ⟨true,p.2,p.1,hp⟩
    obtain ⟨j,u,s,heq⟩ := he
    have hc₁ : joinCylinderTrack a (m,q) = ordinaryJoinMotion a j (m,u,s) := by
      rw [← heq]
      exact joinCylinderTrack_on_ordinary a j m u s
    have hc₂ : bendCylinderBaseline a (m,q) = ordinaryJoinMotion a j (0,u,s) := by
      rw [← heq]
      exact (bendCylinderBaseline_on_join a j m u s).trans (ordinaryJoinMotion_literal a j u s).symm
    have h₁ := (joinTrack_cylinder a m w).trans hc₁
    have h₂ := (coreJoinBaseline_cylinder a m w).trans hc₂
    rcases lt_or_ge u.val 1 with hu | hu
    · exact Or.inr ⟨j,u,s,hu,h₁,h₂⟩
    · have hh : u = 1 := Subtype.ext (le_antisymm u.property.2 hu)
      have hs : joinTaperWidth (Q.sign 1 a.1 a.2) u.val ≤ |s.val| := by
        simp [hh,joinTaperWidth]
      exact Or.inl (Subtype.ext (h₁.trans ((ordinaryJoinMotion_fixed a j m u s hs).trans h₂.symm)))
  · exact Or.inl (joinTrack_eq_baseline_off_ordinary_taper a m z hz)

private theorem baseline_off_boundary {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (m : unitInterval) (z : Plane) :
    (coreJoinBaseline a (m,z)).val ∉ physicalBoundary Q 2 := by
  by_cases h : Q.sign 1 a.1 a.2 = true
  · rw [coreJoinBaseline,dite_eq_left h]
    exact negativeCoreTrack_off_physicalBoundary S a h m z
  · rw [coreJoinBaseline,dite_eq_right h]
    change (actualExtendedCore Q a z).val ∉ physicalBoundary Q 2
    apply Disjoint.notMem_of_mem_left (Row34R3.extendedCoreSet_off_physicalBoundary Q a)
    rw [← actualExtendedCore_image Q a]
    exact ⟨actualExtendedCore Q a z,mem_range_self z,rfl⟩

theorem joinTrack_off_physicalBoundary {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (m : unitInterval) (z : Plane) :
    (joinTrack a (m,z)).val ∉ physicalBoundary Q 2 := by
  obtain h | ⟨j,u,s,hu,he,_⟩ := joinTrack_baseline_or_ordinary a m z
  · rw [h]
    exact baseline_off_boundary S a m z
  · rw [he]
    exact stageClosedPort_off_boundary S a j (ordinaryMotionPoint a j m u s)
      (ordinaryMotion_normal_lt a j m u s hu)

private theorem baseline_torus_incidence {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (m : unitInterval) (z : Plane) (p : S1 × S1) :
    coreJoinBaseline a (m,z) = A9A.inwardTorus Q r hr a p ↔
      actualExtendedCore Q a z = A9A.inwardTorus Q r hr a p := by
  by_cases h : Q.sign 1 a.1 a.2 = true
  · rw [coreJoinBaseline,dite_eq_left h]
    exact negativeCoreTrack_torus_incidence_iff a h r hr m z p
  · rw [coreJoinBaseline,dite_eq_right h]
    rfl

theorem joinTrack_torus_incidence_iff {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (m : unitInterval) (z : Plane) (p : S1 × S1) :
    joinTrack a (m,z) = A9A.inwardTorus Q r hr a p ↔
      actualExtendedCore Q a z = A9A.inwardTorus Q r hr a p := by
  rw [← baseline_torus_incidence a r hr m z p]
  obtain h | ⟨j,u,s,_,h₁,h₂⟩ := joinTrack_baseline_or_ordinary a m z
  · rw [h]
  · constructor
    · intro h
      exact (ordinaryJoinMotion_ne_inwardTorus a j r hr p m u s (h₁.symm.trans (congrArg Subtype.val h))).elim
    · intro h
      exact (ordinaryJoinMotion_ne_inwardTorus a j r hr p 0 u s (h₂.symm.trans (congrArg Subtype.val h))).elim

end Poincare4D.A9X
