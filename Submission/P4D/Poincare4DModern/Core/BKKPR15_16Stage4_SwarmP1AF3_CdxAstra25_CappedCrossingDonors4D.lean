import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_01_DonorCapAndDoublePts4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01A_EnrichedSepSupply4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DonorAvoidMarkedPoints4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02G1_AssignedDisjointExteriorTubes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Donor caps and exterior annuli on a fixed finite set of actual crossings.
The offset is chosen after reserving all crossing values. The exterior annuli
are chosen after capping, with the entire closed top framings protected. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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

abbrev cdxAstra25_crossingValues (Sel : Extra05EPunctureSelection G) : Set M :=
  range fun p : S2BPuncIdx Sel => (G.C p.1).disc.core p.2.1

abbrev cdxAstra25_stageUnion (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL) : Set M :=
  ⋃ k, (S1.T k).stage.toThickened.thickening

abbrev cdxAstra25_donorBasis (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) (s : Bool) :=
  sub25BInj_thinDonorBoundary (D.torus p) (d := 1/2) (by norm_num) (by norm_num) s

private abbrev donorBody (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :=
  ((D.torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D

private theorem basis_sub (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) (s : Bool) :
    range (cdxAstra25_donorBasis D p s).map ⊆ (D.torus p).torusMap '' modelPuncturedTorus4D := by
  rintro _ ⟨q,rfl⟩
  have hm : (if s then torusBasisBMap q else torusBasisAMap q) ∈ modelPuncturedTorus4D := by
    cases s
    · exact (torusBasis_mem_and_not_bdry.1 q).1
    · exact (torusBasis_mem_and_not_bdry.2 q).1
  exact ⟨_,torusNormalScale_mem_torus (by norm_num : (0:ℝ)<1/2) (by norm_num) hm,rfl⟩

/-- Both sides of each occupied donor have top caps on the very same torus.
Their whole framings miss the crossing marks and all Stage-1 thickenings. -/
def CdxAstra25DonorCaps (D : CdxAstraV3BDonorFamily Sel)
    (C : ∀ p s, SmoothCap4D (cdxAstra25_donorBasis D p s)) : Prop :=
  ∀ p s, CdxUltra25TopCapGood (sep := sep) (C p s) ∧ (C p s).disc.doublePoints.Finite ∧
    Disjoint ((C p s).disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2}) (donorBody D p) ∧
    Disjoint (range (C p s).disc.framing) (cdxAstra25_stageUnion S1 ∪ cdxAstra25_crossingValues Sel)

/-- Keep the full cap framing clear across the outer boundary as well. -/
private theorem full_clear {Z : Set M} (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    (s : Bool) (C : SmoothCap4D (cdxAstra25_donorBasis D p s))
    (ht : Disjoint ((D.torus p).torusMap '' modelPuncturedTorus4D) Z)
    (ho : Disjoint (C.disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2}) Z) :
    Disjoint (range C.disc.framing) Z := by
  apply disjoint_left.mpr
  rintro _ ⟨q,rfl⟩ hz
  by_cases h : ‖q.1.1‖ < 1
  · exact disjoint_left.mp ho ⟨q,mem_ball_zero_iff.mpr h,rfl⟩ hz
  · let a : attachingRegion := ⟨q,mem_sphere_zero_iff_norm.mpr
        ((mem_closedBall_zero_iff.mp q.1.2).antisymm (le_of_not_gt h))⟩
    exact disjoint_left.mp ht (basis_sub D p s ⟨a,(C.disc.agrees_boundary a).symm⟩) hz

/-- Each full top framing clears every other full donor, including the second bank. -/
def CdxAstra25ForeignDonorClear (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)) : Prop :=
  ∀ (i j : Bool × S2BPuncIdx Sel) (s : Bool), j ≠ i →
    Disjoint (range (C i.1 i.2 s).disc.framing)
      (((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D)

theorem cdxAstra25_cap_selected_donors_off_crossings
    (Sel : Extra05EPunctureSelection G) [Finite (S2BPuncIdx Sel)]
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q hL)
    (hExtra : SwM1DonorSepExtra sep)
    {ε : SwarmV5.SwarmV4CapLabel Q → ℝ} {Z : Set M}
    (clear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Q) S1) :
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)),
      (∀ p q, Disjoint (((R false).torus p).torusMap '' swarmFullThickTorus4D)
        (((R true).torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D) (cdxAstra25_crossingValues Sel)) ∧
      (∀ b, CdxAstra25DonorCaps (R b) (C b)) ∧ CdxAstra25ForeignDonorClear R C := by
  classical
  let mf := (Set.finite_range (fun p : S2BPuncIdx Sel => (G.C p.1).disc.core p.2.1))
  let O := cdxAstra25_stageUnion S1 ∪ cdxAstra25_crossingValues Sel
  have hCl : IsClosed O := ((s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
    (S1.T k).stage.toThickened.isCompact_thickening.isClosed).union mf.isClosed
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
  obtain ⟨b,hb,hsmall⟩ : ∃ b : Q.Q.S.κ → ℝ, (∀ l, 0 < b l) ∧
      ∀ l m, m ∈ cdxAstra25_crossingValues Sel → b l ≤ cutoff l m := by
    let f := mf.toFinset
    let b (l : Q.Q.S.κ) := if h : f.Nonempty then f.inf' h (cutoff l) else 1
    refine ⟨b,fun l => ?_,fun l m hm => ?_⟩
    · dsimp [b]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun m _ => hpos l m
      · norm_num
    · have hm' : m ∈ f := mf.mem_toFinset.mpr hm
      dsimp only [b]; rw [dite_eq_left ⟨m,hm'⟩]; exact Finset.inf'_le _ hm'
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
  have donorMiss (i : J) : Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D)
      (cdxAstra25_crossingValues Sel) := by
    apply disjoint_left.mpr
    rintro m ⟨z,hz,he⟩ hmk
    let D := R i.1
    apply hmiss (l i) m false _ _ (D.num.offset_pos i.2) (D.num.offset_le i.2)
      (D.num.width_pos i.2) (D.num.width_le i.2) ((below i).trans_le ((min_le_right ..).trans (hsmall _ m hmk)))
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
  have allCaps := build l (fun _ => false) (fun i => (R i.1).num.offset i.2)
    (fun i => (R i.1).num.width i.2) (fun _ => 1/2)
    (fun i => (R i.1).num.offset_pos i.2) (fun i => (below i).trans_le (min_le_left ..))
    (fun i => (R i.1).num.width_pos i.2) (fun i => (R i.1).num.width_le i.2)
    (fun i => (R i.1).num.offset_bd i.2) (fun i => (R i.1).num.width_bd i.2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun i => (R i.1).torus i.2)
    pw (locallyFinite_of_finite _) tClear
  choose C good own exterior foreign fin using allCaps
  refine ⟨R,fun b p s => C (b,p) s,hDE,fun b p => donorMiss (b,p),?_,?_⟩
  · intro b p s
    exact ⟨good (b,p) s,fin (b,p) s,own (b,p) s,
      full_clear (R b) p s _ (tClear (b,p)) (exterior (b,p) s)⟩

  · intro i j s hji
    exact full_clear (R i.1) i.2 s _ ((pw hji.symm).mono_left
      (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)) (foreign i s j hji)

#print axioms cdxAstra25_cap_selected_donors_off_crossings
end Poincare4DModern.Core
