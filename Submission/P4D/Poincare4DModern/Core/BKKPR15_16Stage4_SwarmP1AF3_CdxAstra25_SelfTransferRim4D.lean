import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_89_ControlledSelfDonor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney10B1_SubdiscPipeAndPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The puncture left by a localized self-crossing transfer admits a
uniform, obstacle-clear framed rim on the actual transferred disc.
This also excludes all original cap cores on other branches. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift} {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

def cdxAstra25_selfSourceBand (u : Euc2) (d q : ℝ) : Set StandardHandle :=
  {t | d ≤ ‖t.1.1-u‖ ∧ ‖t.1.1-u‖ ≤ 2*d ∧ ‖t.2.1‖ ≤ q}

def cdxAstra25_selfSourceObstacles (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Set M := (s2bZopen Qv S1 ∪ s2bZcore sep x) ∪
      ⋃ y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y ≠ x}, Set.range (G.C y.1).disc.core

/-- The source radius can be prescribed arbitrarily small before applying
the push-down. Every transferred frame with the retained zero section
then has an embedded shell of positive normal width in the exterior. -/
theorem cdxAstra25_self_transfer_source_room
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (p : S2BPuncIdx Sel) (hs : p.1 = (Sel.partner p.1 p.2).1)
    (extra : Set M) (hextra : IsClosed extra) (hmark : (G.C p.1).disc.core p.2.1 ∉ extra)
    (cut : ℝ) (hcut : 0 < cut) :
    ∃ d > (0 : ℝ), d ≤ cut ∧ ‖p.2.1.1‖ + 2*d < 1 ∧
      ∀ W : CInfFramedDisc (s2bParBdry p.1),
        (∀ w : ClosedD2, d ≤ ‖w.1-p.2.1.1‖ → W.core w = (G.C p.1).disc.core w) →
        ∃ q > (0 : ℝ), q ≤ 1/2 ∧ InjOn W.framing (cdxAstra25_selfSourceBand p.2.1.1 d q) ∧
          Disjoint (W.framing '' cdxAstra25_selfSourceBand p.2.1.1 d q)
            (cdxAstra25_selfSourceObstacles (G := G) p.1 ∪ extra) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let x := p.1
  let u := p.2.1
  let O := cdxAstra25_selfSourceObstacles (G := G) x ∪ extra
  have hO : IsClosed O := by
    have hMain : IsClosed (s2bZopen Qv S1 ∪ s2bZcore sep x) :=
      (((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun l =>
        (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
        (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull) |>.union
          ((SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union
            (s2b_isClosed_iUnion_MA1_exactDualCore sep))
    exact (hMain.union (((G.lf.subset fun y => (G.C y).disc.range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed)).union hextra
  have hu : ‖u.1‖ < 1 := (Sel.P_lt_rcol x u p.2.2).trans (G.hr_col x).2
  have hfree : (G.C x).disc.core u ∉ O := by
    rintro h
    rcases h with h|h
    · rcases h with (ho|hm)|hf
      · exact G.open_disj x u (mem_ball_zero_iff.mpr hu) ho
      · exact disjoint_left.mp (G.core_disj x) ⟨u,rfl⟩ hm
      · obtain ⟨y,w,he⟩ := mem_iUnion.mp hf
        rcases Sel.partner_unique x p.2 y.1 w ((Sel.partner_hit x p.2).symm.trans he.symm) with h|h
        · exact y.2 (congrArg Prod.fst h)
        · exact y.2 ((congrArg Prod.fst h).trans hs.symm)
    · exact hmark h
  obtain ⟨e,he,hfreeNear⟩ := Metric.isOpen_iff.mp
    (hO.isOpen_compl.preimage (G.C x).disc.core.continuous) u hfree
  obtain ⟨δ,ε,hδ,hε,_,hLocal⟩ := disc_framing_uniform_local_inj_v3 (G.C x).disc
  let d := min cut (min (e/4) (min (δ/8) ((1-‖u.1‖)/4)))
  have hd : 0 < d := lt_min hcut (lt_min (by positivity) (lt_min (by positivity) (by linarith)))
  have hde : d ≤ e/4 := (min_le_right ..).trans (min_le_left ..)
  have hdδ : d ≤ δ/8 := ((min_le_right ..).trans (min_le_right ..)).trans (min_le_left ..)
  have hdU : d ≤ (1-‖u.1‖)/4 := ((min_le_right ..).trans (min_le_right ..)).trans (min_le_right ..)
  refine ⟨d,hd,min_le_left ..,by change ‖u.1‖ + 2*d < 1; linarith,?_⟩
  intro W htail
  let A := {w : ClosedD2 | d ≤ ‖w.1-u.1‖ ∧ ‖w.1-u.1‖ ≤ 2*d}
  have hA : IsCompact A :=
    ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
      (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)).isCompact
  have hInj : InjOn W.core A := by
    intro v hv w hw hwv
    by_contra hne
    have hdist : ‖v.1-w.1‖ < δ := by
      have h := dist_triangle v.1 u.1 w.1
      simp only [dist_eq_norm] at h
      rw [norm_sub_rev u.1 w.1] at h
      linarith [hv.2,hw.2]
    rw [htail v hv.1,htail w hw.1] at hwv
    exact hLocal v w 0 0 hdist (by simpa using hε) (by simpa using hε) (Or.inl hne)
      (((G.C x).disc.extMap_eq (v,⟨0,mem_closedBall_self zero_le_one⟩)).trans
        (hwv.trans ((G.C x).disc.extMap_eq (w,⟨0,mem_closedBall_self zero_le_one⟩)).symm))
  have hAvoid (w : ClosedD2) (hw : w ∈ A) : W.core w ∉ O := by
    rw [htail w hw.1]
    apply hfreeNear
    rw [mem_ball,Subtype.dist_eq,dist_eq_norm]
    linarith [hw.2]
  obtain ⟨s,hs',_,hS⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 W hA hO hAvoid
  obtain ⟨b,hb,_,hB⟩ := swarmW10_disc_framing_injOn_compact_of_core_inj W hA hInj
  let q := min (1/2) (min s b)
  have hqs : q ≤ s := (min_le_right ..).trans (min_le_left ..)
  have hqb : q ≤ b := (min_le_right ..).trans (min_le_right ..)
  refine ⟨q,lt_min (by norm_num) (lt_min hs' hb),min_le_left ..,?_,?_⟩
  · intro i hi j hj hij
    exact hB i j ⟨hi.1,hi.2.1⟩ ⟨hj.1,hj.2.1⟩ (hi.2.2.trans hqb) (hj.2.2.trans hqb) hij
  · apply hS.mono_left
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,⟨⟨ht.1,ht.2.1⟩,ht.2.2.trans hqs⟩,rfl⟩

#print axioms cdxAstra25_self_transfer_source_room
end Poincare4DModern.Core
