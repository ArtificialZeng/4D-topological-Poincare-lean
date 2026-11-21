import A9XJoinBaselineDef5
import A9XJoinDisjoint5
import A9XNegativeCylinderTrack4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
open Set Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
attribute [local irreducible] negativeBendCylinderTrack leftBendCylinderTrack extendedCoreCylinderStage

theorem bendCylinderBaseline_on_join {Q : LevelTree} (a : PortIndex Q 1)
    (j : Bool) (m u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    bendCylinderBaseline a (m,ordinaryJoinMark a j s,u) =
      extendedCoreCylinderStage Q a (ordinaryJoinMark a j s,u) := by
  by_cases h : Q.sign 1 a.1 a.2 = true
  · rw [bendCylinderBaseline_negative a h]
    have hs : ordinaryJoinMark a j s ∈ ordinaryClosedMark a j := ⟨s,rfl⟩
    have hd : ordinaryJoinMark a j s ∉ leftBendClosedMark a ∪ rightBendClosedMark a :=
      Set.disjoint_left.mp (ordinaryMark_disjoint_bends a h j) hs
    have hL : ordinaryJoinMark a j s ∉ leftBendOpenMark a :=
      fun hl => hd (Or.inl (leftBendOpenMark_subset a hl))
    have hR : ordinaryJoinMark a j s ∉ rightBendOpenMark a :=
      fun hr => hd (Or.inr (rightBendOpenMark_subset a hr))
    let p : coreCylinderDomain Q a := (ordinaryJoinMark a j s,u)
    exact (negativeBendCylinderTrack_off_right a h m p hR).trans
      (leftBendCylinderTrack_off_open a h m p hL)
  · rw [bendCylinderBaseline_positive a h]
    rfl

theorem bendCylinderBaseline_initial {Q : LevelTree} (a : PortIndex Q 1) (p : coreCylinderDomain Q a) :
    bendCylinderBaseline a (0,p) = extendedCoreCylinderStage Q a p := by
  by_cases h : Q.sign 1 a.1 a.2 = true
  · rw [bendCylinderBaseline_negative a h]
    exact negativeBendCylinderTrack_initial a h p
  · rw [bendCylinderBaseline_positive a h]
    rfl

theorem bendCylinderBaseline_off_lower {Q : LevelTree} (a : PortIndex Q 1) (m : unitInterval)
    (p : coreCylinderDomain Q a) (hp : 0 < p.2.val) :
    bendCylinderBaseline a (m,p) ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  by_cases h : Q.sign 1 a.1 a.2 = true
  · rw [bendCylinderBaseline_negative a h]
    exact negativeBendCylinderTrack_off_lower a h m p hp
  · rw [bendCylinderBaseline_positive a h]
    exact extendedCoreCylinderStage_off Q a p.1 p.2 hp

end Poincare4D.A9X
