import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanSelectedSelfPairs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DonorAvoidMarkedPoints4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67A_ActualDonorRegularAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_FramedSelfRim4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Controlled first moves of Figure 16.12 on actual A and B self-crossings
of the same Euclidean parallel handle. Each motion is measured against the
same original generic family. Its marked point enters the retained base
at the pole of its assigned transverse torus. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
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

/-- The receiving chart and the source chart have disjoint closed images.
Both donor end maps include their normal coordinates. -/
def CdxAstra25SeparatedDonorRim (R : CdxAstra25SelectedDonors Sel) (p : S2BPuncIdx Sel)
    (A : Cdx25B2RegularAnnulus M) : Prop :=
  let H := R.map p ∘ torusChordMap
  ∃ (c : ℝ) (D : Cdx25B2RegularAnnulus M), 0 < c ∧ c < 1/4 ∧
    (∀ t : attachingRegion, D.F (handleToEuc4 t.1) =
      H (euc2ProdToEuc4 (c • t.1.1.1,t.1.2.1))) ∧
    (∀ t : attachingRegion, D.F (euc2ProdToEuc4 ((3/2 : ℝ) • t.1.1.1,t.1.2.1)) =
      H (euc2ProdToEuc4 ((1/4 : ℝ) • t.1.1.1,t.1.2.1))) ∧
    D.F '' cdx25B_annulus ∩ R.body p = H '' cdxUltra25_literalDonorRimDom ∧
    Disjoint (D.F '' cdx25B_openAnnulus) (R.body p) ∧
    (∀ k, Disjoint (R.body p ∪ D.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
    Disjoint (R.body p ∪ D.F '' cdx25B_annulus) (v0AllCapBdy Qv) ∧
    HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
      (R.body p ∪ D.F '' cdx25B_annulus) ∧
    Disjoint (A.F '' cdx25B_annulus) (R.body p ∪ D.F '' cdx25B_annulus)

/-- A framed self-crossing transfer up to the retained pole. The support is
measured on the source disk. The receiving stage is met at an interior
parameter while the punctured donor itself stays clear of that stage. -/
def CdxAstra25ReservedSelfTransfer (R : CdxAstra25SelectedDonors Sel) (p : S2BPuncIdx Sel) : Prop :=
  let x := p.1
  let u := p.2.1
  ∀ cut > (0 : ℝ), ∃ (W : CInfFramedDisc (s2bParBdry x)) (a : ℝ) (N : Set M),
    0 < a ∧ a ≤ cut ∧ u.1 ∈ OpenD2 ∧ ball u.1 a ⊆ OpenD2 ∧
    IsOpen N ∧ HasControlDiameter r (extra05E_r1BodyRadius η_fill) N ∧
    (S1.T x.1).stage.toThickened.thickening ⊆ N ∧ Set.range W.framing ⊆ N ∧
    W.core u = (R.torus p).torusMap (torusChordMap 0) ∧
    W.core u ∈ (S1.T x.1).stage.toThickened.thickening ∧
    W.core u ∈ s2bZopen Qv S1 ∧ W.core u ∉ R.body p ∧
    (∀ t : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 t)) ∘ W.extMap) (handleToEuc4 t))) ∧
    (∀ t : attachingRegion, W.framing t.1 = (G.C x).disc.framing t.1) ∧
    (∀ v : ClosedD2, a ≤ ‖v.1-u.1‖ → W.core v = (G.C x).disc.core v) ∧
    W.core '' {v : ClosedD2 | ‖v.1-u.1‖ ≤ a} ∩ W.core '' {v : ClosedD2 | a ≤ ‖v.1-u.1‖} =
      (((G.C x).disc.core '' {v : ClosedD2 | ‖v.1-u.1‖ ≤ a}) ∩
        ((G.C x).disc.core '' {v : ClosedD2 | a ≤ ‖v.1-u.1‖})) \ {(G.C x).disc.core u} ∧
    (∀ y, y ≠ x → Set.range W.core ∩ Set.range (G.C y).disc.core =
      Set.range (G.C x).disc.core ∩ Set.range (G.C y).disc.core) ∧
    (∀ m, Disjoint (Set.range W.core)
      (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ k, k ≠ x.1 → Disjoint (W.core '' {v : ClosedD2 | v.1 ∈ OpenD2})
      (S1.T k).stage.toThickened.thickening) ∧
    (∀ k, Disjoint (W.core '' {v : ClosedD2 | v.1 ∈ OpenD2 ∧ a ≤ ‖v.1-u.1‖})
      (S1.T k).stage.toThickened.thickening) ∧
    ∃ (d q : ℝ), a ≤ d ∧ d ≤ cut ∧ ‖u.1‖ + 2*d < 1 ∧ 0 < q ∧ q ≤ 1/2 ∧
      InjOn W.framing (cdxAstra25_selfSourceBand u.1 d q) ∧
      Disjoint (W.framing '' cdxAstra25_selfSourceBand u.1 d q) (cdxAstra25_selfSourceObstacles (G := G) x) ∧
      ∃ A : Cdx25B2RegularAnnulus M, A.F = W.extMap ∘ affDisc4D u.1 d ∘ scaleV4D q ∧
        A.F '' cdx25B_annulus ⊆ W.framing '' cdxAstra25_selfSourceBand u.1 d q ∧
        Disjoint (A.F '' cdx25B_annulus) (cdxAstra25_selfSourceObstacles (G := G) x) ∧
        CdxAstra25SeparatedDonorRim R p A

theorem cdxAstra25_reserved_self_transfer
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) (R : CdxAstra25SelectedDonors Sel)
    (p : S2BPuncIdx Sel) (hs : p.1 = (Sel.partner p.1 p.2).1)
    (hmiss : (G.C p.1).disc.core p.2.1 ∉ (R.torus p).torusMap '' swarmFullThickTorus4D) :
    CdxAstra25ReservedSelfTransfer R p := by
  have hb : cdxAstra25_partnerBase Sel p = p.1.1 := congrArg Sigma.fst hs.symm
  obtain ⟨z,_,hz,hr,hret,_⟩ := R.retained_pole p
  let pole : M := (R.torus p).torusMap (torusChordMap 0)
  let atBase (k : Qv.Q.S.κ) : Prop :=
    (Qv.Q.S.whitney k).core z = pole ∧
      (∀ j, (S1.δ k).1 j ≤ ‖z.1 - (S1.C k).u j‖) ∧
      pole ∈ S1.B.swarmRetainedBase S1.ρ k ∧ (Qv.Q.S.whitney k).core z ≠ Qv.Q.q k
  have h0 : atBase (cdxAstra25_partnerBase Sel p) :=
    ⟨hz,fun j => (hr j).le,hret,fun he => R.pole_ne_private p (hz.symm.trans he)⟩
  obtain ⟨hPole,hRad,hRet,hOff⟩ := (congrArg atBase hb).mp h0
  intro cut hcut
  let T := R.torus p
  let full := T.torusMap '' swarmFullThickTorus4D
  have closedFull : IsClosed full := (cdxAstra25_selected_full_donor_isCompact R p).isClosed
  obtain ⟨d,hd,hdCut,hdU,hRim⟩ := cdxAstra25_self_transfer_source_room hFull p hs full closedFull hmiss cut hcut
  obtain ⟨W,a,N,hNo,hdiam,hS,hF,hforeign,ha,hcut',hball,hm,hreg,hbd,hext,hdel,hothers,hmain,htail⟩ :=
    cdxUltra25B_controlled_localized_self_hit_to_retained_point Sel p.1 p.2 hs d hd z
      hRad hOff
  have he := hm.trans hPole
  have hstage : W.core p.2.1 ∈ (S1.T p.1.1).stage.toThickened.thickening := by
    rw [he,S1.stage1_thickening_eq]
    exact Or.inl hRet
  obtain ⟨q,hq,hq2,hinj,hclear⟩ := hRim W (fun w hw => hext w (hcut'.trans hw))
  obtain ⟨A,hA,hASub⟩ := cdxAstra25_regular_self_source_annulus W p.2.1.1 hd hdU hq hq2 hreg hinj
  have hAclear := hclear.mono_left hASub
  have hfrom : Disjoint (A.F '' cdx25B_annulus) full := hAclear.mono_right subset_union_right
  obtain ⟨c,D,hc,hc',hstart,hend,hrim,hinside,hstg,hwall,hsmall,hsub⟩ :=
    cdxUltra25_actual_donor_regular_annulus T
      (fun k => by simpa only [R.body_eq p,R.map_eq p] using R.stage_clear p k)
      (by simpa only [R.body_eq p,R.map_eq p] using R.wall_clear p)
  have hdonor : CdxAstra25SeparatedDonorRim R p A := by
    unfold CdxAstra25SeparatedDonorRim
    simp only [R.body_eq p,R.map_eq p]
    exact ⟨c,D,hc,hc',hstart,hend,hrim,hinside,hstg,hwall,hsmall,hfrom.mono_right hsub⟩
  exact ⟨W,a,N,ha,hcut'.trans hdCut,hball (mem_ball_self ha),hball,hNo,hdiam,hS,hF,he,hstage,
    Or.inl (Or.inl (mem_iUnion.mpr ⟨_,hstage⟩)),
    fun h => disjoint_left.mp (R.stage_clear p p.1.1) h hstage,
    hreg,hbd,hext,hdel,hothers,hmain,hforeign,htail,d,q,hcut',hdCut,hdU,hq,hq2,hinj,hclear.mono_right subset_union_left,A,hA,hASub,
    hAclear.mono_right subset_union_left,hdonor⟩

/-- One Euclidean upstream input realizes both kinds of cap self-crossing on
one parallel handle. It supplies two different reserved transverse donor bodies
and a controlled individual transfer for each of the two selected punctures. -/
def CdxAstra25ReservedTransfersAt (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι) : Prop :=
    ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (oc : Sub24OutwardCaps Q hL) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Q hL oc S1) (k : Q.Q.S.κ) (j : Fin (S1.C k).g)
      (H : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection H) (pa pb : S2BPuncIdx Sel) (R : CdxAstra25SelectedDonors Sel),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Q hL ∧ 2 ≤ (S1.T k).stage.toThickened.genus ∧
      S1.isParTorus k j ∧ pa.1.1 = k ∧ pb.1.1 = k ∧
      (Sum.elim id id pa.1.2.1).val = j.val ∧ (Sum.elim id id pb.1.2.1).val = j.val ∧
      pa.1.2.1.isRight = false ∧ pb.1.2.1.isRight = true ∧
      pa.1 = (Sel.partner pa.1 pa.2).1 ∧ pb.1 = (Sel.partner pb.1 pb.2).1 ∧
      (s2bZcore sep pa.1).Nonempty ∧ (s2bZcore sep pb.1).Nonempty ∧
      pa ≠ pb ∧ R.body pa ≠ R.body pb ∧ Disjoint (R.body pa) (R.body pb) ∧
      CdxAstra25ReservedSelfTransfer R pa ∧ CdxAstra25ReservedSelfTransfer R pb

private theorem reservedTransfersAt (h : CdxAstra25LegalSelectedPairsAt η_fill P) :
    CdxAstra25ReservedTransfersAt η_fill P := by
  obtain ⟨Q,hL,oc,_,_,S1,sep,k,j,_,_,x,y,H,_,_,_,_,hp,_,_,_,_,_,hreserve,hg,hpar,
    hx,hy,ix,iy,sx,sy,zx,zy,_,_,_,_,⟨Sel,pa,pb,hpa,hpb,hpa',hpb'⟩,_⟩ :=
    h
  obtain ⟨R,hmiss⟩ := cdxAstra25_selected_donors_off_marks Sel hp.toFull hreserve
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let side (t : I) := t.2.1.isRight
  let slot (t : I) := (Sum.elim id id t.2.1).val
  have sideA := (congrArg side hpa).trans sx
  have sideB := (congrArg side hpb).trans sy
  have hne : pa ≠ pb := by
    intro h
    exact Bool.noConfusion (sideA.symm.trans ((congrArg (fun t : S2BPuncIdx Sel => side t.1) h).trans sideB))
  have ha := hpa.trans hpa'.symm
  have hb := hpb.trans hpb'.symm
  exact ⟨Q,hL,oc,S1,sep,k,j,H,Sel,pa,pb,R,hp,hg,hpar,
    (congrArg Sigma.fst hpa).trans hx,(congrArg Sigma.fst hpb).trans hy,
    (congrArg slot hpa).trans ix,(congrArg slot hpb).trans iy,sideA,sideB,ha,hb,
    (congrArg (fun t : I => (s2bZcore sep t).Nonempty) hpa).mpr zx,
    (congrArg (fun t : I => (s2bZcore sep t).Nonempty) hpb).mpr zy,hne,
    cdxAstra25_donor_images_ne R hne,R.pair_disj hne,
    cdxAstra25_reserved_self_transfer hp.toFull R pa ha (hmiss pa),cdxAstra25_reserved_self_transfer hp.toFull R pb hb (hmiss pb)⟩

theorem cdxAstra25_euclidean_reserved_self_transfers (η_fill : ControlRadius) :
    CdxAstra25ReservedTransfersAt η_fill
      (a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill))) :=
  reservedTransfersAt (cdxAstra25_euclidean_legal_selected_self_pairs η_fill)

#print axioms cdxAstra25_reserved_self_transfer
#print axioms cdxAstra25_euclidean_reserved_self_transfers
end Poincare4DModern.Core
