import PositiveCylinderPieces
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPositiveTimeCylinderCover
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualFullLocalArcFormula
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane ICoord JFour)
open ActualC3CornerFormula (norm_real_smul_circle)

theorem piece_port_normal (T : LevelTree) (w : Vertex T 2) (p : Fin 3) (z : ℂ) (ht : z.re < 1) :
    ‖(pieceCoord T w p z).2‖ = (1-z.re)/8 := by
  have ha : 0 ≤ (1-z.re)/8 := by linarith
  fin_cases p
  · change ‖((1-z.re)/8 : ℝ) • (Circle.exp leftAngle : ℂ) + 0‖ = _
    rw [add_zero]
    exact norm_real_smul_circle _ _ ha
  · change ‖((1-z.re)/8 : ℝ) • (Circle.exp (if T.sign 1 (T.children 1 w).1 (T.children 1 w).2 then
        arcLongitudinal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) z.im else leftAngle) : ℂ) + 0‖ = _
    rw [add_zero]
    exact norm_real_smul_circle _ _ ha
  · change ‖KinkyPlumbing.planeTwist (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
      (((1-z.re)/8 : ℝ) • (Circle.exp (rightAngle (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)) : ℂ)) + 0‖ = _
    rw [add_zero,norm_planeTwist]
    exact norm_real_smul_circle _ _ ha

theorem piece_realization (T : LevelTree) (w : Vertex T 2) (p : Fin 3) (t : I) (τ : ℝ)
    (hτ : τ ∈ Icc (0:ℝ) (1/2))
    (hp : pieceCondition (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p τ) :
    ∃ q : GlobalSelfPlumbing.LocalPatch (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
      thirdCoreTrack T w t (circleAt T w τ) = blockIn T 1 (T.children 1 w).1
        (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q) ∧
      KinkyPlumbing.closedRealization (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
        (by norm_num : normalRadius ≤ portRadius) q =
          piecePhysical (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p ⟨(t:ℝ),τ⟩ := by
  obtain ⟨q,hq,hr⟩ := fullLocalArcTarget_holds T w τ hτ t
  exact ⟨q,hq,hr.trans (piece_formula _ p ⟨(t:ℝ),τ⟩ hp)⟩

theorem piece_block_readout (T : LevelTree) (w : Vertex T 2) (p : Fin 3) (t : I) (τ : ℝ)
    (ht0 : 0 < (t:ℝ)) (ht1 : (t:ℝ) < 1) (hτ : τ ∈ Icc (0:ℝ) (1/2))
    (hp : pieceCondition (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p τ) :
    ∃ hq : pieceCoord T w p ⟨(t:ℝ),τ⟩ ∈ blockSrc (some ((T.children 1 w).2,piecePort p)),
      gMap T (T.children 1 w).1 (some ((T.children 1 w).2,piecePort p)) ⟨_,hq⟩ =
        thirdCoreTrack T w t (circleAt T w τ) := by
  let v := (T.children 1 w).1
  let a : Label (T.kinkCount 1 v) := ((T.children 1 w).2,piecePort p)
  obtain ⟨q,hq,hr⟩ := piece_realization T w p t τ hτ hp
  have he : diskPoint (T.sign 1 v) a q = pieceCoord T w p ⟨(t:ℝ),τ⟩ := by
    unfold diskPoint
    change portMap (T.sign 1 v) a
      (KinkyPlumbing.closedRealization (T.sign 1 v a.1) (by norm_num : normalRadius ≤ portRadius) q) + (center a,0) = _
    rw [hr]
    rfl
  have hs : pieceCoord T w p ⟨(t:ℝ),τ⟩ ∈ blockSrc (some a) := by
    refine ⟨?_,?_⟩
    · rw [←he]
      exact (diskPoint_dist (T.sign 1 v) a q).trans_lt (by norm_num [portRadius])
    · rw [piece_port_normal T w p ⟨(t:ℝ),τ⟩ ht1]
      change (1-(t:ℝ))/8 < 1/8
      linarith
  refine ⟨hs,?_⟩
  change blockIn T 1 v (diskChart (T.sign 1 v) a ⟨_,hs⟩) = _
  have key : ∀ y : diskSource a, (y:Ambient) = diskPoint (T.sign 1 v) a q →
      diskChart (T.sign 1 v) a y = FiniteKinkPlumbing.localInclusion (T.sign 1 v) a.1 q := by
    rintro ⟨y,hy⟩ eq
    change y = diskPoint (T.sign 1 v) a q at eq
    subst y
    exact diskChart_diskPoint (T.sign 1 v) a q hy
  rw [key ⟨_,hs⟩ he.symm,hq]

theorem piece_mem_wSrc (T : LevelTree) (w : Vertex T 2) (p : Fin 3) (t : I) (τ : ℝ)
    (ht0 : 0 < (t:ℝ)) (ht1 : (t:ℝ) < 1) (hτ : τ ∈ Icc (0:ℝ) (1/2))
    (hp : pieceCondition (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p τ) :
    pieceCoord T w p ⟨(t:ℝ),τ⟩ ∈ wSrc T (T.children 1 w).1 (some ((T.children 1 w).2,piecePort p)) := by
  obtain ⟨hq,he⟩ := piece_block_readout T w p t τ ht0 ht1 hτ hp
  refine ⟨⟨_,hq⟩,?_,rfl⟩
  change gMap T (T.children 1 w).1 (some ((T.children 1 w).2,piecePort p)) ⟨_,hq⟩ ∉ ThreeStageMeridian.lowSpine T
  rw [he]
  exact (ActualTruncatedThirdCoreIncidence.track_mem T w t _ ht1).2
end Poincare4D.ActualPositiveTimeCylinderCover
