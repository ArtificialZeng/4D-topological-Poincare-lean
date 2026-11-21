import A9XJoinBaseline5
import A9XAngularJoinPaste5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
open Set Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private def leftJoinCylinder {Q : LevelTree} (a : PortIndex Q 1) :
    C(JoinCylinderDomain a,Stage Q 2) :=
  pasteOrdinaryJoin a false (bendCylinderBaseline a) (bendCylinderBaseline_on_join a false)

private theorem leftJoinCylinder_on_right {Q : LevelTree} (a : PortIndex Q 1)
    (m u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    leftJoinCylinder a (m,ordinaryJoinMark a true s,u) =
      extendedCoreCylinderStage Q a (ordinaryJoinMark a true s,u) := by
  have h : ordinaryJoinMark a true s ∉ ordinaryOpenMark a false :=
    fun hh => Set.disjoint_left.mp (ordinaryClosedMarks_disjoint a)
      (ordinaryOpenMark_subset a false hh) (mem_range_self s)
  exact (pasteOrdinaryJoin_off a false (bendCylinderBaseline a) (bendCylinderBaseline_on_join a false)
    m (ordinaryJoinMark a true s,u) h).trans (bendCylinderBaseline_on_join a true m u s)

/-- The negative pin first rounds both negative bends. On each sign two
disjoint angular windows then round the ordinary port joins. -/
def joinCylinderTrack {Q : LevelTree} (a : PortIndex Q 1) :
    C(JoinCylinderDomain a,Stage Q 2) :=
  pasteOrdinaryJoin a true (leftJoinCylinder a) (leftJoinCylinder_on_right a)

theorem joinCylinderTrack_on_ordinary {Q : LevelTree} (a : PortIndex Q 1)
    (j : Bool) (m u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    joinCylinderTrack a (m,ordinaryJoinMark a j s,u) = ordinaryJoinMotion a j (m,u,s) := by
  cases j
  · have h : ordinaryJoinMark a false s ∉ ordinaryOpenMark a true :=
      fun hh => Set.disjoint_left.mp (ordinaryClosedMarks_disjoint a)
        (mem_range_self s) (ordinaryOpenMark_subset a true hh)
    exact (pasteOrdinaryJoin_off a true (leftJoinCylinder a) (leftJoinCylinder_on_right a)
      m (ordinaryJoinMark a false s,u) h).trans
      (pasteOrdinaryJoin_on a false (bendCylinderBaseline a) (bendCylinderBaseline_on_join a false) m u s)
  · exact pasteOrdinaryJoin_on a true (leftJoinCylinder a) (leftJoinCylinder_on_right a) m u s

theorem joinCylinderTrack_off_ordinary {Q : LevelTree} (a : PortIndex Q 1)
    (m : unitInterval) (p : coreCylinderDomain Q a)
    (hL : p.1 ∉ ordinaryOpenMark a false) (hR : p.1 ∉ ordinaryOpenMark a true) :
    joinCylinderTrack a (m,p) = bendCylinderBaseline a (m,p) :=
  (pasteOrdinaryJoin_off a true (leftJoinCylinder a) (leftJoinCylinder_on_right a) m p hR).trans
    (pasteOrdinaryJoin_off a false (bendCylinderBaseline a) (bendCylinderBaseline_on_join a false) m p hL)

theorem joinCylinderTrack_initial {Q : LevelTree} (a : PortIndex Q 1) (p : coreCylinderDomain Q a) :
    joinCylinderTrack a (0,p) = extendedCoreCylinderStage Q a p :=
  pasteOrdinaryJoin_initial a true (leftJoinCylinder a) (leftJoinCylinder_on_right a)
    (pasteOrdinaryJoin_initial a false (bendCylinderBaseline a) (bendCylinderBaseline_on_join a false)
      (bendCylinderBaseline_initial a)) p

theorem joinCylinderTrack_off_lower {Q : LevelTree} (a : PortIndex Q 1) (m : unitInterval)
    (p : coreCylinderDomain Q a) (hp : 0 < p.2.val) :
    joinCylinderTrack a (m,p) ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 :=
  pasteOrdinaryJoin_off_lower a true (leftJoinCylinder a) (leftJoinCylinder_on_right a)
    (pasteOrdinaryJoin_off_lower a false (bendCylinderBaseline a) (bendCylinderBaseline_on_join a false)
      (bendCylinderBaseline_off_lower a)) m p hp

theorem joinCylinderTrack_edge {Q : LevelTree} (a : PortIndex Q 1) (m : unitInterval)
    (p : coreCylinderDomain Q a) (hp : p.2 = 0 ∨ p.2 = 1) :
    joinCylinderTrack a (m,p) = extendedCoreCylinderStage Q a p := by
  have ht : joinTaperWidth (Q.sign 1 a.1 a.2) p.2.val = 0 := by
    rcases hp with h | h <;> rw [h] <;> norm_num [joinTaperWidth]
  have h₁ := pasteOrdinaryJoin_edge a true (leftJoinCylinder a) (leftJoinCylinder_on_right a) m p ht
  have h₂ := pasteOrdinaryJoin_edge a false (bendCylinderBaseline a) (bendCylinderBaseline_on_join a false) m p ht
  change joinCylinderTrack a (m,p) = leftJoinCylinder a (m,p) at h₁
  change leftJoinCylinder a (m,p) = bendCylinderBaseline a (m,p) at h₂
  rw [h₁,h₂]
  by_cases h : Q.sign 1 a.1 a.2 = true
  · rw [bendCylinderBaseline_negative a h]
    apply negativeBendCylinderTrack_edge_fixed
    rcases hp with hh | hh <;> rw [hh] <;> norm_num [bendWidth]
  · rw [bendCylinderBaseline_positive a h]
    rfl

end Poincare4D.A9X
