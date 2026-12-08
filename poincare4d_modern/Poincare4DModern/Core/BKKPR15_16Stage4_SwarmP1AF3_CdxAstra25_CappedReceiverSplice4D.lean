import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceivingCollar4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D
import Poincare4DModern.Core.BKKPR15_16_A4_CliffordModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01B_TubedDonorHandleSplice4D

/-! Splicing a capped receiver at an occupied transfer site. The smoothing
room avoids every top framing, and both original cap attachment maps survive. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private selectedHit_lf from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D
open private a4_torusBasis_props from Poincare4DModern.Core.BKKPR15_16_A4_CliffordModel4D
open private own_rim_clear from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceivingCollar4D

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

def CdxAstra25SplicedDonor (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (i : Bool × S2BPuncIdx Sel) (c d : ℝ) (bq : Bool) (L : Euc4 → M) : Prop :=
    let T := (R i.1).torus i.2
    let F := T.torusMap ∘ torusNormalScale (1/2)
    let H := F ∘ torusChordMap
    ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L U ∧
        (∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z)) ∧ InjOn L modelPuncturedTorus4D ∧
        (∀ q : attachingRegion, L (torusThickMap
          (SwarmV5.swarmNeckSeamParam bq ⟨q.1.1.1,q.2⟩).1.1.1
          (SwarmV5.swarmNeckSeamParam bq ⟨q.1.1.1,q.2⟩).1.2.1 q.1.2.1) =
          H (euc2ProdToEuc4 (c • tgReflX2D bq q.1.1.1, d • q.1.2.1))) ∧
        (∀ s (q : attachingRegion), L (if s then torusBasisBMap q else torusBasisAMap q) =
          (C i.1 i.2 s).disc.framing q.1) ∧
        Disjoint (L '' modelPuncturedTorus4D)
          (cdxAstra25_stageUnion S1 ∪ (v0AllCapBdy Q ∪ cdxAstra25_crossingValues Sel)) ∧
        (∀ j : Bool × S2BPuncIdx Sel, ∀ s, Disjoint (L '' modelPuncturedTorus4D)
          ((C j.1 j.2 s).disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2})) ∧
        (∀ j : Bool × S2BPuncIdx Sel, j ≠ i → ∀ s, Disjoint (L '' modelPuncturedTorus4D)
          (range (C j.1 j.2 s).disc.framing)) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η)) (L '' modelPuncturedTorus4D)

def CdxAstra25CappedSpliceAt (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (i : Bool × S2BPuncIdx Sel) : Prop :=
    let T := (R i.1).torus i.2
    let F := T.torusMap ∘ torusNormalScale (1/2)
    let H := F ∘ torusChordMap
    ∃ c : ℝ, 0 < c ∧ c < 1/4 ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ bq : Bool,
      ∀ V : Set M, IsOpen V →
      (∀ q : attachingRegion, H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1)) ∈ V) →
      ∃ L, CdxAstra25SplicedDonor R C i c d bq L ∧
        L '' modelPuncturedTorus4D ⊆ T.torusMap '' swarmFullThickTorus4D ∪ V

/-- Absorb the receiving annulus, shrink the smoothing room off all cap
framings, and keep a full incoming face of any prescribed normal width. -/
theorem cdxAstra25_splice_given_receiver
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (caps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    (foreign : CdxAstra25ForeignDonorClear R C)
    (i : Bool × S2BPuncIdx Sel) (c d : ℝ) (bq : Bool) (A : Cdx25B2RegularAnnulus M) :
    let T := (R i.1).torus i.2
    let F := T.torusMap ∘ torusNormalScale (1/2)
    let H := F ∘ torusChordMap
    let B := F '' modelPuncturedTorus4D
    (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
      H (euc2ProdToEuc4 (c • tgReflX2D bq q.1.1.1,d • q.1.2.1))) →
    (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
      H (euc2ProdToEuc4 ((1/4:ℝ) • tgReflX2D bq q.1.1.1,q.1.2.1))) →
    (∀ (j : Bool × S2BPuncIdx Sel) s, Disjoint (A.F '' cdx25B_annulus) (range (C j.1 j.2 s).disc.framing)) →
    Disjoint (A.F '' cdx25B_openAnnulus) B →
    (∀ k, Disjoint (B ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) →
    Disjoint (B ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Q ∪ cdxAstra25_crossingValues Sel) →
    B ∪ A.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D →
    IsClosed (⋃ (j : Bool × S2BPuncIdx Sel) (s : Bool), range (C j.1 j.2 s).disc.framing) →
    ∀ V : Set M, IsOpen V →
      (∀ q : attachingRegion, H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1)) ∈ V) →
      ∃ L, CdxAstra25SplicedDonor R C i c d bq L ∧
        L '' modelPuncturedTorus4D ⊆ (B ∪ A.F '' cdx25B_annulus) ∪ V := by
  classical
  intro T F H B hIn hOut hTop hOpen hStage hWall hFull topClosed V hV hVrim
  let J := B ∪ A.F '' cdx25B_annulus
  let O := cdxAstra25_stageUnion S1 ∪ (v0AllCapBdy Q ∪ cdxAstra25_crossingValues Sel)
  let tops := ⋃ (j : Bool × S2BPuncIdx Sel) (s : Bool), range (C j.1 j.2 s).disc.framing
  have markClosed : IsClosed (cdxAstra25_crossingValues Sel) := by
    let mark (p : S2BPuncIdx Sel) := (G.C p.1).disc.core p.2.1
    have hEq : cdxAstra25_crossingValues Sel = ⋃ p, {mark p} := by
      ext z
      constructor
      · rintro ⟨p,rfl⟩
        exact mem_iUnion.mpr ⟨p,rfl⟩
      · intro h
        obtain ⟨p,hp⟩ := mem_iUnion.mp h
        exact ⟨p,(mem_singleton_iff.mp hp).symm⟩
    rw [hEq]
    exact (selectedHit_lf Sel).isClosed_iUnion (fun _ => isClosed_singleton)
  have hO : IsClosed O := ((s2b_stage1_thickening_lf S1).isClosed_iUnion
    (fun k => (S1.T k).stage.toThickened.isCompact_thickening.isClosed)).union
      ((v0AllCapBdy_isClosed Q).union markClosed)
  have hGood : Disjoint J O := (disjoint_iUnion_right.mpr hStage).union_right hWall
  have hCompact := SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
    (T.htor_cd.continuousOn.mono T.htor_dom_full)
  obtain ⟨N,hN,hFN,hSmall⟩ := s2b_exists_open_nhd_controlDiam P.continuous_r hCompact T.small
  let W := (V ∩ N) \ (O ∪ tops)
  have hW : IsOpen W := (hV.inter hN).sdiff (hO.union topClosed)
  have hRim (q : attachingRegion) :
      H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1)) ∈ W := by
    let z := euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1)
    have hnorm : ‖(1/4:ℝ) • q.1.1.1‖ = 1/4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),mem_sphere_zero_iff_norm.mp q.2,mul_one]
    have hz : z ∈ cdxUltra25_literalDonorRimDom := by
      exact ⟨by simpa [z] using hnorm,by simpa [z] using mem_closedBall_zero_iff.mp q.1.2.2⟩
    have hm := (cdxUltra25_chordMap_mem_donorLevel (1/16) z (hz.1.le.trans (by norm_num)) hz.2).mpr
      (by rw [hz.1]; norm_num)
    have hj : H z ∈ J := Or.inl ⟨_,hm,rfl⟩
    refine ⟨⟨hVrim q,hFN (hFull hj)⟩,?_⟩
    rintro (h | h)
    · exact disjoint_left.mp hGood hj h
    · obtain ⟨j,s,hs⟩ := mem_iUnion₂.mp h
      by_cases he : j = i
      · subst j
        exact own_rim_clear (R i.1) (C i.1) (caps i.1) i.2 z hz s hs
      · exact disjoint_left.mp (foreign j i s (Ne.symm he)) hs (hFull hj)
  obtain ⟨L,U,hU,hDom,hcd,hbij,hinj,hSeam,_,hbA,hbB,hCarrier,_⟩ :=
    swRSplice_glue_annulus_onto_thinDonor_torusMap T (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) bq A hOut hOpen hW hRim
  have hJW : L '' modelPuncturedTorus4D ⊆ J ∪ W := by
    intro z hz
    rcases hCarrier hz with (h | h) | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have topSub (j : Bool × S2BPuncIdx Sel) (s : Bool) :
      range (C j.1 j.2 s).disc.framing ⊆ tops := fun _ h => mem_iUnion₂.mpr ⟨j,s,h⟩
  have foreignClear (j : Bool × S2BPuncIdx Sel) (hj : j ≠ i) (s : Bool) :
      Disjoint (L '' modelPuncturedTorus4D) (range (C j.1 j.2 s).disc.framing) := by
    refine disjoint_left.mpr fun _ hx h => (hJW hx).elim ?_ (fun hw => hw.2 (Or.inr (topSub j s h)))
    exact fun hm => disjoint_left.mp (foreign j i s hj.symm) h (hFull hm)
  refine ⟨L,?_,fun _ h => (hJW h).elim (fun hj => Or.inl hj) (fun hw => Or.inr hw.1.1)⟩
  refine ⟨U,hU,hDom,hcd,hbij,hinj,fun q => (hSeam q).symm.trans (hIn q),?_,
    disjoint_left.mpr (fun _ hz ho => (hJW hz).elim (fun hj => disjoint_left.mp hGood hj ho)
      (fun hw => hw.2 (Or.inl ho))),?_,foreignClear,
    hSmall.mono (fun _ hz => (hJW hz).elim (fun hj => hFN (hFull hj)) (fun hw => hw.1.2))⟩
  · intro s q
    cases s
    · exact (hbA q).trans ((C i.1 i.2 false).disc.agrees_boundary q).symm
    · exact (hbB q).trans ((C i.1 i.2 true).disc.agrees_boundary q).symm
  · intro j s
    by_cases he : j = i
    · subst j
      refine disjoint_left.mpr fun z hz he => ?_
      have hr := image_subset_range _ _ he
      rcases hJW hz with (hb | ha) | hw
      · exact disjoint_left.mp (caps i.1 i.2 s).2.2.1 he hb
      · exact disjoint_left.mp (hTop i s) ha hr
      · exact hw.2 (Or.inr (topSub i s hr))
    · exact (foreignClear j he s).mono_right (image_subset_range _ _)

/-- Absorb the receiving annulus, shrink the smoothing room off all cap
framings, and keep a full incoming face of any prescribed normal width. -/
theorem cdxAstra25_capped_receiver_splice_of_closed
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (caps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    (foreign : CdxAstra25ForeignDonorClear R C)
    (i : Bool × S2BPuncIdx Sel) (rec : CdxAstra25CappedReceiverAt R C i)
    (topClosed : IsClosed (⋃ (j : Bool × S2BPuncIdx Sel) (s : Bool), range (C j.1 j.2 s).disc.framing)) :
    CdxAstra25CappedSpliceAt R C i := by
  classical
  unfold CdxAstra25CappedSpliceAt
  intro T F H
  obtain ⟨c,hc,hc',hRec⟩ := rec
  refine ⟨c,hc,hc',?_⟩
  intro d hd hd' bq V hV hVrim
  obtain ⟨A,hIn,hOut,hTop,hOpen,hStage,hWall,_,hFull⟩ := hRec d hd hd' bq true
  have hid (v : Euc2) : tgReflX2D true v = v := by ext t; fin_cases t <;> simp [tgReflX2D]
  simp only [hid] at hIn hOut
  obtain ⟨L,hL,hCarrier⟩ := cdxAstra25_splice_given_receiver R C caps foreign i c d bq A
    hIn hOut hTop hOpen hStage hWall hFull topClosed V hV hVrim
  exact ⟨L,hL,hCarrier.trans (union_subset_union_left V hFull)⟩

/-- The finite marked family supplies closedness of the union of full framings. -/
theorem cdxAstra25_capped_receiver_splice [Finite (S2BPuncIdx Sel)]
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (caps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    (foreign : CdxAstra25ForeignDonorClear R C)
    (i : Bool × S2BPuncIdx Sel) (rec : CdxAstra25CappedReceiverAt R C i) :
    CdxAstra25CappedSpliceAt R C i := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  exact cdxAstra25_capped_receiver_splice_of_closed R C caps foreign i rec
    (isCompact_iUnion fun j : Bool × S2BPuncIdx Sel => isCompact_iUnion fun s : Bool =>
      isCompact_range (C j.1 j.2 s).disc.framing.continuous).isClosed

/-- At a spliced receiving body the whole family of top framings is
one-to-one. Its parameters there are precisely the two attaching solid tori
of this receiver. All other top-cap intersections are available off this body. -/
theorem cdxAstra25_spliced_body_top_contact
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    {C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)}
    {i : Bool × S2BPuncIdx Sel} {c d : ℝ} {bq : Bool} {L : Euc4 → M}
    (h : CdxAstra25SplicedDonor R C i c d bq L) :
    let eval (a : (Bool × S2BPuncIdx Sel) × Bool × StandardHandle) :=
      (C a.1.1 a.1.2 a.2.1).disc.framing a.2.2
    (∀ a, eval a ∈ L '' modelPuncturedTorus4D ↔ a.1 = i ∧ ‖a.2.2.1.1‖ = 1) ∧
    InjOn eval (eval ⁻¹' (L '' modelPuncturedTorus4D)) := by
  classical
  intro eval
  obtain ⟨_,_,_,_,_,hEmb,_,hbasis,_,hOp,hFore,_⟩ := h
  let basis (s : Bool) (q : attachingRegion) := if s then torusBasisBMap q else torusBasisAMap q
  have hBasisMem (s : Bool) (q : attachingRegion) : basis s q ∈ modelPuncturedTorus4D := by
    cases s
    · exact (torusBasis_mem_and_not_bdry.1 q).1
    · exact (torusBasis_mem_and_not_bdry.2 q).1
  have hContact (a : (Bool × S2BPuncIdx Sel) × Bool × StandardHandle) :
      eval a ∈ L '' modelPuncturedTorus4D ↔ a.1 = i ∧ ‖a.2.2.1.1‖ = 1 := by
    rcases a with ⟨j,s,u⟩
    constructor
    · intro hm
      have hj : j = i := by
        by_contra hn
        exact disjoint_left.mp (hFore j hn s) hm ⟨u,rfl⟩
      have hn := mem_closedBall_zero_iff.mp u.1.2
      refine ⟨hj,hn.antisymm (le_of_not_gt ?_)⟩
      intro hu
      exact disjoint_left.mp (hOp j s) hm ⟨u,mem_ball_zero_iff.mpr hu,rfl⟩
    · rintro ⟨rfl,hu⟩
      let q : attachingRegion := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
      exact ⟨_,hBasisMem s q,hbasis s q⟩
  refine ⟨hContact,?_⟩
  rintro ⟨j,s,u⟩ hu ⟨k,t,v⟩ hv he
  obtain ⟨hj,hu'⟩ := (hContact _).mp hu
  obtain ⟨hk,hv'⟩ := (hContact _).mp hv
  change j = i at hj
  change k = i at hk
  subst j k
  let p : attachingRegion := ⟨u,mem_sphere_zero_iff_norm.mpr hu'⟩
  let q : attachingRegion := ⟨v,mem_sphere_zero_iff_norm.mpr hv'⟩
  have eq := hEmb (hBasisMem s p) (hBasisMem t q) ((hbasis s p).trans (he.trans (hbasis t q).symm))
  have ⟨eA,eB,disj,_⟩ := a4_torusBasis_props
  cases s <;> cases t
  · have hh : u = v := congrArg Subtype.val (eA.injective eq)
    rw [hh]
  · exact ((disjoint_left.mp disj ⟨p,rfl⟩ ⟨q,eq.symm⟩)).elim
  · exact ((disjoint_left.mp disj ⟨q,eq.symm⟩ ⟨p,rfl⟩)).elim
  · have hh : u = v := congrArg Subtype.val (eB.injective eq)
    rw [hh]

private theorem ambient_nhd_injOn {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    (f : C(X,Y)) (hLoc : ∀ x, ∃ U ∈ 𝓝 x, InjOn f U)
    {B : Set Y} (closed : IsClosed B) (inj : InjOn f (f ⁻¹' B)) :
    ∃ W : Set Y, IsOpen W ∧ B ⊆ W ∧ InjOn f (f ⁻¹' W) := by
  obtain ⟨U,hU,hBU,hInj⟩ := caseASep_exists_open_nhd_injOn f hLoc (closed.preimage f.continuous) inj
  refine ⟨(f '' Uᶜ)ᶜ, (hU.isClosed_compl.isCompact.image f.continuous).isClosed.isOpen_compl,?_,
    hInj.mono ?_⟩
  · rintro _ hb ⟨u,hu,rfl⟩
    exact hu (hBU hb)
  · intro u hu
    by_contra hn
    exact hu ⟨u,hn,rfl⟩

/-- There is positive metric clearance from all collisions of the labelled
top framings, including self-collisions. The common width here belongs to
one chosen receiving body; the locally finite family of caps may be infinite. -/
theorem cdxAstra25_spliced_body_collision_clearance
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    {C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)}
    {i : Bool × S2BPuncIdx Sel} {c d : ℝ} {bq : Bool} {L : Euc4 → M}
    (h : CdxAstra25SplicedDonor R C i c d bq L)
    (lf : LocallyFinite (fun j : Bool × S2BPuncIdx Sel => range (C j.1 j.2 false).disc.framing ∪
      range (C j.1 j.2 true).disc.framing)) :
    let eval (a : (Bool × S2BPuncIdx Sel) × Bool × StandardHandle) := (C a.1.1 a.1.2 a.2.1).disc.framing a.2.2
    ∃ δ : ℝ, 0 < δ ∧ InjOn eval (eval ⁻¹' cthickening δ (L '' modelPuncturedTorus4D)) := by
  classical
  intro eval
  let B := L '' modelPuncturedTorus4D
  let I := Bool × S2BPuncIdx Sel
  let f (j : I) (s : Bool) := (C j.1 j.2 s).disc.framing
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have ⟨contact,unique⟩ := cdxAstra25_spliced_body_top_contact h
  obtain ⟨U,_,hDom,hcd,_,_,_,_,_,_,_,_⟩ := h
  have compact : IsCompact B := s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn (hcd.continuousOn.mono hDom)
  have selfInj (s : Bool) : InjOn (f i s) ((f i s) ⁻¹' B) := by
    intro u hu v hv he
    exact congrArg (fun a => a.2.2) (unique (x₁ := (i,s,u)) (x₂ := (i,s,v)) hu hv he)
  choose W hW hBW hInj using fun s =>
    ambient_nhd_injOn (f i s) (C i.1 i.2 s).disc.locally_injective compact.isClosed (selfInj s)
  let pair (j : I) := range (f j false) ∪ range (f j true)
  let other (j : I) := if j = i then ∅ else pair j
  have hCl (j : I) (s : Bool) : IsClosed (range (f j s)) := (isCompact_range (f j s).continuous).isClosed
  have lfO : LocallyFinite other := lf.subset (fun j => by by_cases hh : j = i <;> simp [other,hh,pair,f])
  have clO : IsClosed (⋃ j, other j) := lfO.isClosed_iUnion fun j => by
    by_cases hh : j = i
    · simpa only [other,ite_eq_left hh] using (isClosed_empty : IsClosed (∅ : Set M))
    · simpa only [other,ite_eq_right hh,pair] using (hCl j false).union (hCl j true)
  let cross := range (f i false) ∩ range (f i true)
  let V := (W false ∩ W true) \ (cross ∪ ⋃ j, other j)
  have hV : IsOpen V := ((hW false).inter (hW true)).sdiff (((hCl i false).inter (hCl i true)).union clO)
  have toOther {j : I} (hn : j ≠ i) (s : Bool) (u : StandardHandle) : f j s u ∈ ⋃ j, other j := by
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    simp only [other,ite_eq_right hn,pair]
    cases s
    · exact Or.inl ⟨u,rfl⟩
    · exact Or.inr ⟨u,rfl⟩
  have hBV : B ⊆ V := by
    intro z hz
    refine ⟨⟨hBW false hz,hBW true hz⟩,?_⟩
    rintro (⟨⟨u,hu⟩,⟨v,hv⟩⟩ | ho)
    · have he := unique (x₁ := (i,false,u)) (x₂ := (i,true,v)) (show (f i false) u ∈ B from hu.symm ▸ hz) (show (f i true) v ∈ B from hv.symm ▸ hz) (hu.trans hv.symm)
      exact Bool.noConfusion (congrArg (fun a => a.2.1) he)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp ho
      by_cases hi : j = i
      · simp [other,hi] at hj
      · simp only [other,ite_eq_right hi,pair] at hj
        rcases hj with ⟨u,hu⟩ | ⟨v,hv⟩
        · exact hi ((contact (j,false,u)).mp (show (f j false) u ∈ B from hu.symm ▸ hz)).1
        · exact hi ((contact (j,true,v)).mp (show (f j true) v ∈ B from hv.symm ▸ hz)).1
  obtain ⟨δ,hδ,hsub⟩ := compact.exists_cthickening_subset_open hV hBV
  refine ⟨δ,hδ,?_⟩
  rintro ⟨j,s,u⟩ hu ⟨k,t,v⟩ hv he
  have hm : f j s u ∈ V := hsub hu
  have hn : f k t v ∈ V := hsub hv
  have hj : j = i := by by_contra hj; exact hm.2 (Or.inr (toOther hj s u))
  have hk : k = i := by by_contra hk; exact hn.2 (Or.inr (toOther hk t v))
  subst j k
  cases s <;> cases t
  · rw [hInj false hm.1.1 hn.1.1 he]
  · exact (hm.2 (Or.inl ⟨⟨u,rfl⟩,⟨v,he.symm⟩⟩)).elim
  · exact (hm.2 (Or.inl ⟨⟨v,he.symm⟩,⟨u,rfl⟩⟩)).elim
  · rw [hInj true hm.1.2 hn.1.2 he]

#print axioms cdxAstra25_spliced_body_collision_clearance
#print axioms cdxAstra25_splice_given_receiver
#print axioms cdxAstra25_spliced_body_top_contact
#print axioms cdxAstra25_capped_receiver_splice_of_closed
#print axioms cdxAstra25_capped_receiver_splice
end Poincare4DModern.Core
