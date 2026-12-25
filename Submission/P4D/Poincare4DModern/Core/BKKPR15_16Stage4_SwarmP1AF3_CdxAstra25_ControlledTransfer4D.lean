import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanReservedTransfers4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02D_ActualSelectedCrossingCharts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Source charts for Figure 16.12 on the complement of the whole donor
family. Compactness on each receiving chart permits simultaneous choice
of the offsets even for marks attached to other receiving labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private selectedHit_lf from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D
open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift} {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

theorem cdxAstra25_full_donors_off_all_sources
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hc : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ R : CdxAstra25SelectedDonors Sel,
      (∀ p, R.offset p < cut (cdxAstra25_partnerBase Sel p)) ∧
      LocallyFinite (fun p => (R.torus p).torusMap '' swarmFullThickTorus4D) ∧
      ∀ p q : S2BPuncIdx Sel,
        (G.C q.1).disc.core q.2.1 ∉ (R.torus p).torusMap '' swarmFullThickTorus4D := by
  classical
  let lab := cdxAstra25_partnerBase Sel
  let mark (p : S2BPuncIdx Sel) := (G.C p.1).disc.core p.2.1
  let pts (p : S2BPuncIdx Sel) : Set M := {mark p}
  let box (l : Qv.Q.S.κ) := (Qv.Q.cornerChart l).chart.imgBall
  let near (l : Qv.Q.S.κ) := {q | (pts q ∩ box l).Nonempty}
  have hnear (l) : (near l).Finite :=
    (selectedHit_lf Sel).finite_nonempty_inter_compact (Qv.Q.cornerChart l).chart.isCompact_imgBall
  choose d hd hoff using cdxAstra25_full_donors_below_point Qv hLift
  let J (l) := (hnear l).toFinset
  let b (l) := if h : (J l).Nonempty then (J l).inf' h (fun q => d l (mark q)) else 1
  have hb (l) : 0 < b l := by
    dsimp only [b]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun q _ => hd l (mark q)
    · exact zero_lt_one
  obtain ⟨R,hR⟩ := cdxAstra25_selected_donor_reserve_below Sel hFull hc (fun l => min (cut l) (b l))
    (fun l => lt_min (hcut l) (hb l))
  let full (p : S2BPuncIdx Sel) := (R.torus p).torusMap '' swarmFullThickTorus4D
  have hbox (p) : full p ⊆ box (lab p) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [(R.torus p).torusMap_eq]
    apply (Qv.Q.cornerChart (lab p)).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart (lab p)).scale_four.le
    exact ⟨_,ball_subset_closedBall (swarmParTorusMap_mem_ball4 false (R.offset_bd p) (R.width_pos p) (R.width_bd p) hz),rfl⟩
  have hlf : LocallyFinite full := by
    intro z
    obtain ⟨U,hU,hfin⟩ := hFull.cornerChart_lf z
    refine ⟨U,hU,(hfin.biUnion fun k _ => partnerBase_finite Sel k).subset ?_⟩
    rintro p ⟨w,hw,hU'⟩
    exact mem_biUnion (x := lab p) ⟨w,hbox p hw,hU'⟩ rfl
  refine ⟨R,fun p => (hR p).trans_le (min_le_left ..),hlf,?_⟩
  intro p q h
  have hq : q ∈ J (lab p) := (hnear _).mem_toFinset.mpr ⟨mark q,rfl,hbox p h⟩
  have hbound : b (lab p) ≤ d (lab p) (mark q) := by
    dsimp only [b]
    rw [dite_eq_left ⟨q,hq⟩]
    exact Finset.inf'_le _ hq
  have H := hoff (lab p) (mark q) false (R.offset p) (R.width p) (R.offset_pos p) (R.offset_le p)
    (R.width_pos p) (R.width_le p) ((hR p).trans_le ((min_le_right ..).trans hbound))
  have heq : (R.torus p).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift (lab p) false
      (R.offset_bd p) (R.width_pos p) (R.width_bd p)).torusMap := funext (R.torus p).torusMap_eq
  rw [heq] at h
  exact H h

/-- Simultaneous controlled two-sheet charts disjoint from all donors
and from the fixed obstacles of both participating sheets. -/
def CdxAstra25TransferSourceCharts {Sel : Extra05EPunctureSelection G}
    (R : CdxAstra25SelectedDonors Sel) : Prop :=
  ∀ (δ : ControlRadius) (a b : S2BPuncIdx Sel → ℝ),
      (∀ p, 0 < a p) → (∀ p, 0 < b p) →
      let full := ⋃ q, (R.torus q).torusMap '' swarmFullThickTorus4D
      let A (p : S2BPuncIdx Sel) := discCoreMap4D (G.C p.1).disc '' (ball p.2.1.1 (a p) ∩ OpenD2)
      let B (p : S2BPuncIdx Sel) := discCoreMap4D (G.C (Sel.partner p.1 p.2).1).disc ''
        (ball (Sel.partner p.1 p.2).2.1 (b p) ∩ OpenD2)
      ∃ (U : S2BPuncIdx Sel → Set M) (T : ∀ p, SmoothTransverseChart r δ (U p)ᶜ (A p) (B p)
        ((G.C p.1).disc.core p.2.1)),
        LocallyFinite (fun p => (T p).chart.imgBall) ∧
        Pairwise (fun p q => Disjoint (T p).chart.imgBall (T q).chart.imgBall) ∧
        (∀ p, Disjoint (T p).chart.imgBall (full ∪ (s2bZopen Qv S1 ∪
          s2bZcore sep p.1 ∪ s2bZcore sep (Sel.partner p.1 p.2).1))) ∧
        (∀ p i (v : ClosedD2), (G.C i).disc.core v ∈ (T p).chart.imgBall →
          (i = p.1 ∧ v.1 ∈ ball p.2.1.1 (a p)) ∨
          (i = (Sel.partner p.1 p.2).1 ∧ v.1 ∈ ball (Sel.partner p.1 p.2).2.1 (b p))) ∧
        ∀ p z, z ∈ closedBall (0 : Euc4) 4 →
          ((T p).chart.scaledEmbed z ∈ (⋃ i, range (G.C i).disc.core) ↔ z ∈ PlaneA ∪ PlaneB) ∧
          (z ∈ PlaneA → (T p).chart.scaledEmbed z ∈ A p) ∧
          (z ∈ PlaneB → (T p).chart.scaledEmbed z ∈ B p)

/-- One transferred self-crossing and its retained annular chart. -/
def CdxAstra25TransferredSelfRimAt {Sel : Extra05EPunctureSelection G}
    (R : CdxAstra25SelectedDonors Sel) (p : S2BPuncIdx Sel) (cut : ℝ) (A : Cdx25B2RegularAnnulus M) : Prop :=
  let x := p.1
  let u := p.2.1
  ∃ (W : CInfFramedDisc (s2bParBdry x)) (a d q : ℝ),
    0 < a ∧ a ≤ d ∧ d ≤ cut ∧ ‖u.1‖ + 2*d < 1 ∧ 0 < q ∧ q ≤ 1/2 ∧
    W.core u = (R.torus p).torusMap (torusChordMap 0) ∧
    W.core u ∈ (S1.T x.1).stage.toThickened.thickening ∧ W.core u ∉ R.body p ∧
    (∀ m, Disjoint (range W.core)
      (range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ y, y ≠ x → range W.core ∩ range (G.C y).disc.core =
      range (G.C x).disc.core ∩ range (G.C y).disc.core) ∧
    HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range W.framing) ∧
    (∀ t : attachingRegion, W.framing t.1 = (G.C x).disc.framing t.1) ∧
    (∀ v : ClosedD2, a ≤ ‖v.1-u.1‖ → W.core v = (G.C x).disc.core v) ∧
    W.core '' {v : ClosedD2 | ‖v.1-u.1‖ ≤ a} ∩ W.core '' {v : ClosedD2 | a ≤ ‖v.1-u.1‖} =
      (((G.C x).disc.core '' {v : ClosedD2 | ‖v.1-u.1‖ ≤ a}) ∩
        ((G.C x).disc.core '' {v : ClosedD2 | a ≤ ‖v.1-u.1‖})) \ {(G.C x).disc.core u} ∧
    A.F = W.extMap ∘ affDisc4D u.1 d ∘ scaleV4D q ∧
    Disjoint (A.F '' cdx25B_annulus) (cdxAstra25_selfSourceObstacles (G := G) x) ∧
    ∀ t : S2BPuncIdx Sel, Disjoint (A.F '' cdx25B_annulus)
      ((R.torus t).torusMap '' swarmFullThickTorus4D)

/-- Actual annuli on the transferred discs of all self-crossings.
Different source annuli are disjoint, including on a single branch.
Every source annulus clears every full transverse donor. -/
def CdxAstra25TransferredSelfRims {Sel : Extra05EPunctureSelection G}
    (R : CdxAstra25SelectedDonors Sel) : Prop :=
  let I := {p : S2BPuncIdx Sel // p.1 = (Sel.partner p.1 p.2).1}
  ∀ cut : I → ℝ, (∀ p, 0 < cut p) →
    ∃ A : I → Cdx25B2RegularAnnulus M,
      LocallyFinite (fun p => (A p).F '' cdx25B_annulus) ∧
      Pairwise (fun p q => Disjoint ((A p).F '' cdx25B_annulus) ((A q).F '' cdx25B_annulus)) ∧
      ∀ p : I, CdxAstra25TransferredSelfRimAt R p.1 (cut p) (A p)

private theorem chooseTransferredSelfRims
    {Sel : Extra05EPunctureSelection G}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (R : CdxAstra25SelectedDonors Sel)
    (hlf : LocallyFinite (fun p => (R.torus p).torusMap '' swarmFullThickTorus4D))
    (hmiss : ∀ p q : S2BPuncIdx Sel,
      (G.C q.1).disc.core q.2.1 ∉ (R.torus p).torusMap '' swarmFullThickTorus4D) :
    CdxAstra25TransferredSelfRims R := by
  classical
  let I := {p : S2BPuncIdx Sel // p.1 = (Sel.partner p.1 p.2).1}
  intro cut hcut
  let full := ⋃ q, (R.torus q).torusMap '' swarmFullThickTorus4D
  have hcl : IsClosed full := hlf.isClosed_iUnion fun p => (cdxAstra25_selected_full_donor_isCompact R p).isClosed
  obtain ⟨V,hV,hcover,hVlf⟩ := exists_locallyFinite_open_expansion _ (selectedHit_lf Sel)
  obtain ⟨U,hU,hu,hsub,hdisj,_⟩ := cdxAstraV3B_disjoint_selected_crossing_rooms Sel
    (fun _ => 1) (fun _ => 1) (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (fun p => V p ∩ fullᶜ) (fun p => (hV p).inter hcl.isOpen_compl)
    (fun p => ⟨hcover p rfl,fun h => (mem_iUnion.mp h).elim fun q hq => hmiss q p hq⟩)
  have one (p : I) : ∃ A : Cdx25B2RegularAnnulus M,
      A.F '' cdx25B_annulus ⊆ U p.1 ∧ CdxAstra25TransferredSelfRimAt R p.1 (cut p) A := by
    obtain ⟨d,hd,hdCut,hroom,hRim⟩ := cdxAstra25_self_transfer_source_room hFull p.1 p.2
      (U p.1)ᶜ (hU p.1).isClosed_compl (not_not.mpr (hu p.1)) (cut p) (hcut p)
    obtain ⟨W,a,N,ha,had,_,_,_,hsmall,_,hfr,hpole,hst,_,hnot,hreg,hbd,htail,hdel,hforeign,hmain,_⟩ :=
      cdxAstra25_reserved_self_transfer hFull R p.1 p.2 (hmiss p.1 p.1) d hd
    obtain ⟨q,hq,hq1,hinj,hclear⟩ := hRim W (fun v hv => htail v (had.trans hv))
    obtain ⟨A,hA,hB⟩ := cdxAstra25_regular_self_source_annulus W p.1.2.1.1 hd hroom hq hq1 hreg hinj
    have hc := hclear.mono_left hB
    have hAU : A.F '' cdx25B_annulus ⊆ U p.1 := fun m hm => by
      by_contra hn
      exact disjoint_left.mp hc hm (Or.inr hn)
    refine ⟨A,hAU,W,a,d,q,ha,had,hdCut,hroom,hq,hq1,hpole,hst,hnot,hmain,hforeign,hsmall.mono hfr,hbd,htail,hdel,hA,
      hc.mono_right subset_union_left,?_⟩
    exact fun t => disjoint_left.mpr fun _ hm hn => (hsub p.1 (hAU hm)).2 (mem_iUnion.mpr ⟨t,hn⟩)
  choose A hAU hrest using one
  refine ⟨A,?_,fun p q hne => (hdisj (Subtype.val_injective.ne hne)).mono (hAU p) (hAU q),hrest⟩
  exact (hVlf.comp_injective (show Injective (Subtype.val : I → _) from Subtype.val_injective)).subset
    fun p => (hAU p).trans ((hsub p.1).trans inter_subset_left)

/-- For each prescribed pair of source radii the actual sheets have local
transverse coordinates with image disjoint from every reserved full torus.
The same donor choice works for all radii and all sources. -/
theorem cdxAstra25_source_charts_off_entire_donor_family
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hc : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1) :
    ∃ R : CdxAstra25SelectedDonors Sel,
      CdxAstra25TransferSourceCharts R ∧ CdxAstra25TransferredSelfRims R ∧ ∀ p : S2BPuncIdx Sel,
      p.1 = (Sel.partner p.1 p.2).1 → CdxAstra25ReservedSelfTransfer R p := by
  obtain ⟨R,_,hlf,hmiss⟩ := cdxAstra25_full_donors_off_all_sources Sel hFull hc (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨R,?_,chooseTransferredSelfRims hFull R hlf hmiss,fun p hs => cdxAstra25_reserved_self_transfer hFull R p hs (hmiss p p)⟩
  intro δ a b ha hb full A B
  have hcl : IsClosed full := hlf.isClosed_iUnion fun p => (cdxAstra25_selected_full_donor_isCompact R p).isClosed
  let walls (p : S2BPuncIdx Sel) := s2bZopen Qv S1 ∪ s2bZcore sep p.1 ∪
    s2bZcore sep (Sel.partner p.1 p.2).1
  have hO : IsClosed (s2bZopen Qv S1) :=
    (((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun k =>
      (S1.T k).stage.toThickened.isCompact_thickening.isClosed).union
        (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hC (x) : IsClosed (s2bZcore sep x) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  let U (p : S2BPuncIdx Sel) := (full ∪ walls p)ᶜ
  have hU (p) : IsOpen (U p) := (hcl.union ((hO.union (hC p.1)).union (hC _))).isOpen_compl
  have hu (p) : (G.C p.1).disc.core p.2.1 ∈ U p := by
    rintro (hf | ((ho | hm) | hn))
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hf
      exact hmiss q p hq
    · exact G.open_disj p.1 p.2.1 (mem_ball_zero_iff.mpr
        ((Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2)) ho
    · exact disjoint_left.mp (G.core_disj p.1) ⟨_,rfl⟩ hm
    · rw [Sel.partner_hit p.1 p.2] at hn
      exact disjoint_left.mp (G.core_disj _) ⟨_,rfl⟩ hn
  obtain ⟨T,hLF,hpair,hsheets,hplane⟩ :=
    cdxAstraV3B_simultaneous_selected_clean_charts Sel P.continuous_r δ a b ha hb U hU hu
  refine ⟨U,T,hLF,hpair,?_,hsheets,hplane⟩
  intro p
  apply disjoint_left.mpr
  intro z hz hbad
  have hzu : z ∈ U p := by
    by_contra hn
    exact disjoint_left.mp (T p).chart.disjoint_K hz hn
  exact hzu hbad

/-- A Euclidean legal input realizes a self-crossing on each side of a
single parallel handle. All the crossing charts avoid both of their
transverse donors as well as every donor assigned to any other crossing. -/
theorem cdxAstra25_euclidean_protected_transfer_sources (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η))
    ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (oc : Sub24OutwardCaps Q hL) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
      (sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1) (k : Q.Q.S.κ) (j : Fin (S1.C k).g)
      (H : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection H) (pa pb : S2BPuncIdx Sel) (R : CdxAstra25SelectedDonors Sel),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η) P Q hL ∧ 2 ≤ (S1.T k).stage.toThickened.genus ∧
      S1.isParTorus k j ∧ pa.1.1 = k ∧ pb.1.1 = k ∧
      (Sum.elim id id pa.1.2.1).val = j.val ∧ (Sum.elim id id pb.1.2.1).val = j.val ∧
      pa.1.2.1.isRight = false ∧ pb.1.2.1.isRight = true ∧
      pa.1 = (Sel.partner pa.1 pa.2).1 ∧ pb.1 = (Sel.partner pb.1 pb.2).1 ∧
      CdxAstra25TransferSourceCharts R ∧ CdxAstra25TransferredSelfRims R ∧
      CdxAstra25ReservedSelfTransfer R pa ∧ CdxAstra25ReservedSelfTransfer R pb := by
  intro P
  obtain ⟨Q,hL,oc,_,_,S1,sep,k,j,_,_,x,y,H,_,_,_,_,hp,_,_,_,_,_,hc,hg,hpar,
    hx,hy,ix,iy,sx,sy,_,_,_,_,_,_,⟨Sel,pa,pb,hpa,hpb,hpa',hpb'⟩,_⟩ :=
    cdxAstra25_euclidean_legal_selected_self_pairs η
  obtain ⟨R,hcharts,hrims,hself⟩ := cdxAstra25_source_charts_off_entire_donor_family Sel hp.toFull hc
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let side (t : I) := t.2.1.isRight
  let slot (t : I) := (Sum.elim id id t.2.1).val
  have ha := hpa.trans hpa'.symm
  have hb := hpb.trans hpb'.symm
  exact ⟨Q,hL,oc,S1,sep,k,j,H,Sel,pa,pb,R,hp,hg,hpar,
    (congrArg Sigma.fst hpa).trans hx,(congrArg Sigma.fst hpb).trans hy,
    (congrArg slot hpa).trans ix,(congrArg slot hpb).trans iy,
    (congrArg side hpa).trans sx,(congrArg side hpb).trans sy,ha,hb,hcharts,hrims,hself pa ha,hself pb hb⟩

#print axioms cdxAstra25_euclidean_protected_transfer_sources
#print axioms cdxAstra25_full_donors_off_all_sources
#print axioms cdxAstra25_source_charts_off_entire_donor_family
end Poincare4DModern.Core
