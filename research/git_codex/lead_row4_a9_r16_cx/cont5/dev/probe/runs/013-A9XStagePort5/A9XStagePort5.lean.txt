import A9XClosedPort5
import A9XNegativeBoundary4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open DifferentialGeometry.Topology

abbrev ordinaryPort {Q : LevelTree} (a : PortIndex Q 1) (b : Bool) :
    Label (Q.kinkCount 1 a.1) := (a.2,b)

def stageClosedPort {Q : LevelTree} (a : PortIndex Q 1) (b : Bool) :
    C(closedPortSource (ordinaryPort a b),Stage Q 2) :=
  (blockIn Q 2 1 one_le_two a.1).comp (closedPortMap (Q.sign 1 a.1) (ordinaryPort a b))

theorem stageClosedPort_strict {Q : LevelTree} (a : PortIndex Q 1) (b : Bool)
    (p : closedPortSource (ordinaryPort a b)) (hp : ‖p.val.2‖ < normalRadius) :
    stageClosedPort a b p =
      blockIn Q 2 1 one_le_two a.1
        (ThreeStageSmoothAtlas.blockMap (Q.sign 1 a.1) (some (ordinaryPort a b))
          ⟨p.val,closedPortMem_open p hp⟩).val :=
  congrArg (blockIn Q 2 1 one_le_two a.1) (closedPortMap_open _ _ p hp)

theorem stageClosedPort_off_boundary {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1)
    (b : Bool) (p : closedPortSource (ordinaryPort a b)) (hp : ‖p.val.2‖ < normalRadius) :
    stageClosedPort a b p ∉ physicalBoundary Q 2 := by
  letI := S.charts
  letI := S.manifold
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 1 one_le_two a.1 (some (ordinaryPort a b))
  have he : p.val ∈ ThreeStageSmoothAtlas.blockSrc (some (ordinaryPort a b)) :=
    closedPortMem_open p hp
  have h := φ.map_source (hsrc.symm ▸ he)
  rw [hφ _ he,← stageClosedPort_strict a b p hp] at h
  exact Row34R3.not_physicalBoundary_of_euclideanChart S φ.toOpenPartialHomeomorph h

private theorem closedPort_not_core_local {n : ℕ} (sign : Fin n → Bool) (a : Label n)
    (p : closedPortSource a) (hp : dist p.val.1 (center a) ≤ portRadius)
    (hb : p.val.1 ≠ center a) (hn : p.val.2 ≠ 0) :
    closedPortMap sign a p ∉ FiniteKinkRetraction.coreSet sign := by
  rw [closedPortMap_local sign a p hp]
  intro h
  have h' : FiniteKinkPlumbing.localInclusion sign a.1 (closedPortPatch sign p hp) ∈
      PlacementContract.ActualCore sign := by
    change _ ∈ range (FiniteKinkCore.coreDisk sign)
    rwa [FiniteKinkRetraction.range_coreDisk]
  have ha := (BlockSpineConstruction.local_core_iff sign ⟨a.1,closedPortPatch sign p hp⟩).mp h'
  change (KinkyPlumbing.closedRealization (sign a.1) (by norm_num : normalRadius ≤ portRadius)
    (closedPortPatch sign p hp)).1 = 0 ∨
    (KinkyPlumbing.closedRealization (sign a.1) (by norm_num : normalRadius ≤ portRadius)
      (closedPortPatch sign p hp)).2 = 0 at ha
  rw [closedPortPatch,ThreeStageSmoothAtlas.realization_symm] at ha
  unfold ThreeStageSmoothAtlas.patchCoord ThreeStageSmoothAtlas.portMap at ha
  split at ha
  · change KinkyPlumbing.planeTwist (sign a.1) p.val.2 = 0 ∨
      KinkyPlumbing.planeTwist (sign a.1) (p.val.1-center a) = 0 at ha
    exact ha.elim
      (fun hz => hn ((KinkyPlumbing.planeTwist _).injective (hz.trans (map_zero _).symm)))
      (fun hz => hb (sub_eq_zero.mp ((KinkyPlumbing.planeTwist _).injective (hz.trans (map_zero _).symm))))
  · exact ha.elim (fun hz => hb (sub_eq_zero.mp hz)) hn

private theorem closedPort_not_core_outside {n : ℕ} (sign : Fin n → Bool) (a : Label n)
    (p : closedPortSource a) (hp : portRadius < dist p.val.1 (center a)) (hn : p.val.2 ≠ 0) :
    closedPortMap sign a p ∉ FiniteKinkRetraction.coreSet sign := by
  rw [closedPortMap_outside sign a p hp.le]
  rintro (⟨x,hx,he⟩ | ⟨q,_,he⟩)
  · have heq := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
    rw [heq] at hx
    exact hn hx
  · obtain ⟨a',_,hao⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
      FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) q _).mp he
    have hc : p.val.1 = center a'.1 + (a'.2.1 : ℂ) :=
      (congrArg (fun x : FiniteKinkPorts.Outside n => x.1.val) hao).symm
    have hh : dist p.val.1 (center a'.1) = portRadius := by
      rw [hc,dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp a'.2.1.property]
    by_cases ha : a'.1 = a
    · rw [ha] at hh
      exact hp.ne' hh
    · have hs := FiniteKinkPorts.center_separation a a'.1 (Ne.symm ha)
      have ht := dist_triangle (center a) p.val.1 (center a'.1)
      rw [hh] at ht
      have hd : dist (center a) p.val.1 ≤ 3/8 := by
        rw [dist_comm]
        exact p.property.1
      norm_num [portRadius] at ht
      linarith

theorem stageClosedPort_off_lower {Q : LevelTree} (a : PortIndex Q 1) (b : Bool)
    (p : closedPortSource (ordinaryPort a b))
    (hb : p.val.1 ≠ center (ordinaryPort a b)) (hn : p.val.2 ≠ 0) :
    stageClosedPort a b p ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  let q := closedPortMap (Q.sign 1 a.1) (ordinaryPort a b) p
  have hq : q ∉ FiniteKinkRetraction.coreSet (Q.sign 1 a.1) := by
    rcases le_or_gt (dist p.val.1 (center (ordinaryPort a b))) portRadius with hp | hp
    · exact closedPort_not_core_local _ _ p hp hb hn
    · exact closedPort_not_core_outside _ _ p hp hn
  let x := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 a.1 q
  intro h
  exact (ThreeStageMeridian.child_mem Q a.1 q hq).2
    (spine_pullback Q x (stageClosedPort a b p) (by rwa [r2_spines_eq]) (compare_block Q 1 a.1 q))

end Poincare4D.A9X
