import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedCrossingDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledTransfer4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
There is no need for a globally finite puncture index to make all
donor top caps avoid all original crossing marks. Use the local finite
singleton carrier of actual selected marks and the compact receiving
corner chart. Only finitely many marks constrain each receiving
offset. The two banks remain globally locally finite, and so do their
full top-cap framings; the union of both is a closed obstacle avoiding
every original selected crossing. This does not control the later
moving source body after a transport.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private selectedHit_lf from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D
open private full_clear basis_sub from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedCrossingDonors4D
open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
  {hL : SwarmCliffordModelLiftEq_v5 Q}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL} {oc : Sub24OutwardCaps Q hL}
  {sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

theorem cdxSolUltra_cap_selected_donors_off_all_crossings
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q hL)
    (hExtra : SwM1DonorSepExtra sep)
    {ε : SwarmV5.SwarmV4CapLabel Q → ℝ} {Z : Set M}
    (clear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Q) S1) :
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)),
      (∀ p q, Disjoint (((R false).torus p).torusMap '' swarmFullThickTorus4D)
        (((R true).torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D) (cdxAstra25_crossingValues Sel)) ∧
      (∀ b, CdxAstra25DonorCaps (R b) (C b)) ∧ CdxAstra25ForeignDonorClear R C ∧
      LocallyFinite (fun i : Bool × S2BPuncIdx Sel => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun i : Bool × S2BPuncIdx Sel => range (C i.1 i.2 false).disc.framing ∪
        range (C i.1 i.2 true).disc.framing) := by
  classical
  let mark (p : S2BPuncIdx Sel) := (G.C p.1).disc.core p.2.1
  let pts (p : S2BPuncIdx Sel) : Set M := {mark p}
  have hMarkCl : IsClosed (cdxAstra25_crossingValues Sel) := by
    have hEq : cdxAstra25_crossingValues Sel = ⋃ p, pts p := by
      ext m
      constructor
      · rintro ⟨p,rfl⟩
        exact mem_iUnion.mpr ⟨p,rfl⟩
      · intro hm
        obtain ⟨p,hp⟩ := mem_iUnion.mp hm
        exact ⟨p,(mem_singleton_iff.mp hp).symm⟩
    rw [hEq]
    exact (selectedHit_lf Sel).isClosed_iUnion (fun _ => isClosed_singleton)
  let box (l : Q.Q.S.κ) := (Q.Q.cornerChart l).chart.imgBall
  let near (l : Q.Q.S.κ) := {p | (pts p ∩ box l).Nonempty}
  have hNear (l : Q.Q.S.κ) : (near l).Finite :=
    (selectedHit_lf Sel).finite_nonempty_inter_compact (Q.Q.cornerChart l).chart.isCompact_imgBall
  let O := cdxAstra25_stageUnion S1 ∪ cdxAstra25_crossingValues Sel
  have hCl : IsClosed O := ((s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
    (S1.T k).stage.toThickened.isCompact_thickening.isClosed).union hMarkCl
  have hM (l) : Disjoint (range (sep.M_A1 l).disc.core) O ∧ Disjoint (range (sep.M_B1 l).disc.core) O := by
    have hstage (k) : Disjoint (S1.T k).stage.toThickened.thickening
        (range (sep.M_A1 l).disc.core ∪ range (sep.M_B1 l).disc.core) := by
      rw [S1.stage1_thickening_eq]
      exact (sep.hM1_clear_retBase l k).union_left (disjoint_iUnion_left.mpr fun j =>
        (sep.hM1_clear_stage1Tor l k j).mono_right fun _ h => h.imp_right Or.inr)
    have hmark : Disjoint (cdxAstra25_crossingValues Sel) (range (sep.M_A1 l).disc.core ∪ range (sep.M_B1 l).disc.core) := by
      apply disjoint_left.mpr
      rintro _ ⟨p,rfl⟩ h
      exact disjoint_left.mp (G.core_disj p.1) ⟨_,rfl⟩
        (Or.inr (mem_iUnion.mpr ⟨l,h.imp_right Or.inr⟩))
    have h := ((disjoint_iUnion_left.mpr hstage).union_left hmark).symm
    exact ⟨h.mono_left subset_union_left,h.mono_left subset_union_right⟩
  obtain ⟨α,hα,build⟩ := swPosGenus_family_reservedDonor_topCaps_clear_all (sep := sep)
    hFull (c := 1/512) (by norm_num) hExtra.hM1_inner_clear_narrow512_global
    hExtra.hMA1_dp_inner hExtra.hMA1_self_transv hCl hM
  choose cutoff hpos hmiss using cdxAstra25_full_donors_below_point Q hL
  let f (l : Q.Q.S.κ) := (hNear l).toFinset
  let b (l : Q.Q.S.κ) := if h : (f l).Nonempty then (f l).inf' h (fun p => cutoff l (mark p)) else 1
  have hb (l : Q.Q.S.κ) : 0 < b l := by
    dsimp only [b]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun p _ => hpos l (mark p)
    · exact zero_lt_one
  have hsmall (l : Q.Q.S.κ) (p : S2BPuncIdx Sel) (hp : mark p ∈ box l) :
      b l ≤ cutoff l (mark p) := by
    have hp' : p ∈ f l := (hNear l).mem_toFinset.mpr ⟨mark p,rfl,hp⟩
    dsimp only [b]
    rw [dite_eq_left ⟨p,hp'⟩]
    exact Finset.inf'_le _ hp'
  let c l := min (α l) (b l) / 2
  obtain ⟨D,E,hD,hE,hDE⟩ := cdxAstraV3B_two_donor_families Sel hFull clear c
    (fun l => half_pos (lt_min (hα l).1 (hb l)))
  let R (b : Bool) : CdxAstraV3BDonorFamily Sel := if b then E else D
  let J := Bool × S2BPuncIdx Sel
  let l (i : J) := cdxAstra25_partnerBase Sel i.2
  have below (i : J) : (R i.1).num.offset i.2 < min (α (l i)) (b (l i)) := by
    have hc : (R i.1).num.offset i.2 ≤ c (l i) := by
      rcases i with ⟨b,p⟩; cases b
      · exact hD p
      · exact hE p
    exact hc.trans_lt (half_lt_self (lt_min (hα _).1 (hb _)))
  have hBox (i : J) :
      (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ⊆ box (l i) := by
    let D := R i.1
    rintro _ ⟨z,hz,rfl⟩
    rw [(D.torus i.2).torusMap_eq]
    apply (Q.Q.cornerChart (l i)).chart.scaledEmbed_subset_imgBall (Q.Q.cornerChart (l i)).scale_four.le
    exact ⟨_,ball_subset_closedBall (swarmParTorusMap_mem_ball4 false (D.num.offset_bd i.2) (D.num.width_pos i.2) (D.num.width_bd i.2) hz),rfl⟩
  have donorMiss (i : J) : Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D)
      (cdxAstra25_crossingValues Sel) := by
    apply disjoint_left.mpr
    rintro m ⟨z,hz,he⟩ ⟨p,rfl⟩
    let D := R i.1
    have hp : mark p ∈ box (l i) := hBox i ⟨z,hz,he⟩
    apply hmiss (l i) (mark p) false _ _ (D.num.offset_pos i.2) (D.num.offset_le i.2)
      (D.num.width_pos i.2) (D.num.width_le i.2) ((below i).trans_le ((min_le_right ..).trans (hsmall _ p hp)))
    exact ⟨z,hz,((D.torus i.2).torusMap_eq z).symm.trans he⟩
  have tClear (i : J) : Disjoint (((R i.1).torus i.2).torusMap '' modelPuncturedTorus4D) O :=
    (disjoint_iUnion_right.mpr ((R i.1).properties.2.2.1 i.2)).union_right ((donorMiss i).mono_left
        (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
  have pw : Pairwise (Disjoint on fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := by
    rintro ⟨s,p⟩ ⟨t,q⟩ hn
    cases s <;> cases t
    · exact D.properties.1 (fun e => hn (congrArg (Prod.mk false) e))
    · exact hDE p q
    · exact (hDE q p).symm
    · exact E.properties.1 (fun e => hn (congrArg (Prod.mk true) e))
  have hLF : LocallyFinite (fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := by
    intro x
    obtain ⟨U1, hU1, hF1⟩ := D.properties.2.1 x
    obtain ⟨U2, hU2, hF2⟩ := E.properties.2.1 x
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, ((hF1.image (Prod.mk false)).union (hF2.image (Prod.mk true))).subset ?_⟩
    rintro ⟨b,p⟩ ⟨y,hyT,hy1,hy2⟩
    cases b
    · exact Or.inl ⟨p,⟨y,hyT,hy1⟩,rfl⟩
    · exact Or.inr ⟨p,⟨y,hyT,hy2⟩,rfl⟩
  have allCaps := build l (fun _ => false) (fun i => (R i.1).num.offset i.2)
    (fun i => (R i.1).num.width i.2) (fun _ => 1/2)
    (fun i => (R i.1).num.offset_pos i.2) (fun i => (below i).trans_le (min_le_left ..))
    (fun i => (R i.1).num.width_pos i.2) (fun i => (R i.1).num.width_le i.2)
    (fun i => (R i.1).num.offset_bd i.2) (fun i => (R i.1).num.width_bd i.2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun i => (R i.1).torus i.2)
    pw hLF tClear
  choose C good own exterior foreign fin using allCaps
  have hFib (k : Q.Q.S.κ) : {i : J | l i = k}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (partnerBase_finite Sel k)).subset
      (fun _ h => ⟨Set.mem_univ _,h⟩)
  have hCapLF (s : Bool) : LocallyFinite (fun i : J => range (C i s).disc.framing) :=
    extra05E_lf_of_finite_fiber_and_control (η := extra05_r1CapRadius η)
      P.continuous_r P.proper_r l hFib Q.swarm_corner_balls_lf
      (fun i => ⟨(cdxAstra25_donorBasis (R i.1) i.2 s).map extra05E_baseAttPt,
        ⟨extra05E_baseAttPt.1,(C i s).disc.agrees_boundary extra05E_baseAttPt⟩,
        hBox i (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (basis_sub (R i.1) i.2 s ⟨extra05E_baseAttPt,rfl⟩))⟩)
      (fun i => (good i s).1)
  refine ⟨R,fun b p s => C (b,p) s,hDE,fun b p => donorMiss (b,p),?_,?_,hLF,?_⟩
  · intro b p s
    exact ⟨good (b,p) s,fin (b,p) s,own (b,p) s,
      full_clear (R b) p s _ (tClear (b,p)) (exterior (b,p) s)⟩

  · intro i j s hji
    exact full_clear (R i.1) i.2 s _ ((pw hji.symm).mono_left
      (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)) (foreign i s j hji)

  · intro x
    obtain ⟨U1,hU1,hF1⟩ := hCapLF false x
    obtain ⟨U2,hU2,hF2⟩ := hCapLF true x
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2,(hF1.union hF2).subset ?_⟩
    rintro i ⟨y,hy|hy,hy1,hy2⟩
    · exact Or.inl ⟨y,hy,hy1⟩
    · exact Or.inr ⟨y,hy,hy2⟩

#print axioms cdxSolUltra_cap_selected_donors_off_all_crossings
end Poincare4DModern.Core
