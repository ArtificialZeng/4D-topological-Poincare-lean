import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SameBodyGeometry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_53_KeepProtectedDepartureIntoDescent4D

/-! A regular predecessor on the inside of a prescribed full meridian face. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Extend the entire inner face of a regular annulus across its rim into any
open neighborhood of that face. The new open annulus misses the old closed one. -/
theorem cdxAstra25_regular_predecessor_at_inner_face (E : Cdx25B2RegularAnnulus M)
    {R : Set M} (hR : IsOpen R) (hFace : ∀ q : attachingRegion, E.F (handleToEuc4 q.1) ∈ R) :
    ∃ (c : ℝ) (T : Cdx25B2RegularAnnulus M), 0 < c ∧ c < 1 ∧
      (∀ q : attachingRegion, T.F (handleToEuc4 q.1) =
        E.F (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))) ∧
      (∀ q : attachingRegion, T.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        E.F (handleToEuc4 q.1)) ∧
      T.F '' cdx25B_annulus ⊆ R ∧
      Disjoint (T.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) := by
  obtain ⟨b,hb,hbU,hInj⟩ := exists_thickening_injOn_of_compact_injOn_immersion
    E.hU cdx25B_annulus_compact E.hSub E.hcd E.hbij E.hinj
  let V := Metric.thickening b cdx25B_annulus
  have hV : IsOpen V := Metric.isOpen_thickening
  have hAnnV : cdx25B_annulus ⊆ V := Metric.self_subset_thickening hb _
  let W := V ∩ E.F ⁻¹' R
  have hW : IsOpen W := (E.hcd.continuousOn.mono hbU).isOpen_inter_preimage hV hR
  let f : ℝ × attachingRegion → Euc4 :=
    fun p => euc2ProdToEuc4 (p.1 • p.2.1.1.1,p.2.1.2.1)
  have hf : Continuous f := by
    change Continuous (fun p : ℝ × attachingRegion =>
      euc2ProdToEuc4CLM (p.1 • p.2.1.1.1,p.2.1.2.1))
    fun_prop
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0:Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hSlice : {(1:ℝ)} ×ˢ (univ : Set attachingRegion) ⊆ f ⁻¹' W := by
    rintro ⟨s,q⟩ ⟨hs,_⟩
    rcases Set.mem_singleton_iff.mp hs with rfl
    have h := cdx25B2_param_mem (by norm_num : (1:ℝ) ≤ 1) (by norm_num) q
    exact ⟨hAnnV h,by simpa [f,handleToEuc4] using hFace q⟩
  obtain ⟨U,S,hU,_,h1,hS,hUS⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hW.preimage hf) hSlice
  obtain ⟨e,he,heU⟩ := Metric.isOpen_iff.mp hU 1 (h1 rfl)
  let c := 1-min (e/2) (1/2)
  have hc : 0 < c := by dsimp [c]; linarith [min_le_right (e/2) (1/2:ℝ)]
  have hc1 : c < 1 := by dsimp [c]; linarith [lt_min (half_pos he) (by norm_num : (0:ℝ) < 1/2)]
  have hBand {s : ℝ} (hs : c ≤ s) (hs' : s ≤ 1) (q : attachingRegion) :
      f (s,q) ∈ W := by
    apply hUS
    refine ⟨heU ?_,hS (mem_univ _)⟩
    rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs')]
    dsimp only [c] at hs
    linarith [min_le_left (e/2) (1/2:ℝ)]
  let L := 2 * (1-c) / c
  let J := cdx25B2_radAffine c L
  have hL : 0 < L := div_pos (mul_pos (by norm_num) (sub_pos.mpr hc1)) hc
  have hmul : c * L = 2 * (1-c) := by dsimp only [L]; field_simp
  have hLin (s : ℝ) : c*(1-L*(1-s)) = c+(2*(1-c))*(s-1) := by rw [← hmul]; ring
  have hDom (z : Euc4) (hz : z ∈ cdx25B_annulus) : z ∈ cdx25B2_radAffineDom L :=
    ⟨lt_of_lt_of_le zero_lt_one hz.1,by
      have := mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr hz.1)
      linarith⟩
  have hNorm (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      ‖(euc4ToEuc2Prod (J z)).1‖ = c+2*(1-c)*(‖(euc4ToEuc2Prod z).1‖-1) :=
    (cdx25B2_radAffine_norm hc (hDom z hz)).trans (hLin _)
  have hJW (z : Euc4) (hz : z ∈ cdx25B_annulus) : J z ∈ W := by
    let s := ‖(euc4ToEuc2Prod (J z)).1‖
    have hs : c ≤ s := by
      dsimp only [s]; rw [hNorm z hz]
      linarith only [mul_nonneg (show 0 ≤ 2*(1-c) by linarith) (sub_nonneg.mpr hz.1)]
    have hs' : s ≤ 1 := by
      dsimp only [s]; rw [hNorm z hz]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (sub_nonneg.mpr hz.2.1)]
    obtain ⟨q,hq⟩ := cdx25B2_at_radius s (hc.trans_le hs) (rfl : ‖(euc4ToEuc2Prod (J z)).1‖ = s)
      (show ‖(euc4ToEuc2Prod (J z)).2‖ ≤ 1 by rw [cdx25B2_radAffine_snd]; exact hz.2.2)
    exact hq ▸ hBand hs hs' q
  obtain ⟨hJcd,hJbij,hJinj⟩ := cdx25B2_radAffine_regular hc hL
  obtain ⟨hTU,hTcd,hTbij⟩ := cdx25B2_precomp_regular
    (cdx25B2_radAffineDom_open L) E.hU E.hcd E.hbij hJcd hJbij
  let T : Cdx25B2RegularAnnulus M :=
    ⟨_,E.F ∘ J,hTU,fun z hz => ⟨hDom z hz,hbU (hJW z hz).1⟩,hTcd,hTbij,
      fun z hz w hw hEq => hJinj (hDom z hz) (hDom w hw) (hInj (hJW z hz).1 (hJW w hw).1 hEq)⟩
  refine ⟨c,T,hc,hc1,?_,?_,?_,?_⟩
  · intro q
    change E.F (J (handleToEuc4 q.1)) = _
    simpa only [one_smul,sub_self,mul_zero,sub_zero,mul_one,handleToEuc4,J] using
      congrArg E.F (cdx25B2_radAffine_boundary c L zero_lt_one q)
  · intro q
    change E.F (J _) = _
    dsimp only [J]
    rw [cdx25B2_radAffine_boundary _ _ (by norm_num : (0:ℝ)<3/2),hLin]
    have hEq : c+2*(1-c)*((3/2:ℝ)-1) = 1 := by ring
    rw [hEq,one_smul]
    rfl
  · rintro _ ⟨z,hz,rfl⟩
    exact (hJW z hz).2
  · rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩
    have hz' : z ∈ cdx25B_annulus := ⟨hz.1,hz.2.1.le,hz.2.2⟩
    have heq' : w = J z := hInj (hAnnV hw) (hJW z hz').1 heq
    have hlow := hw.1
    rw [heq',hNorm z hz'] at hlow
    nlinarith only [hlow,mul_pos (sub_pos.mpr hc1) (sub_pos.mpr hz.2.1)]

#print axioms cdxAstra25_regular_predecessor_at_inner_face

variable [SecondCountableTopology M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- On the fixed body the new piece T approaches the narrowed exit E from its
free side. Its open image misses E, and both of its full faces are specified.
The incoming sphere pieces A and J stay disjoint from the whole of T. -/
theorem cdxAstra25_same_body_descent_predecessor
    (D : CdxUltra25SelectedWideBodyData Sel) (CA : Extra05ESub25ChildAData D.Body)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (i : Cdx25p1SelectedBodyPuncIdx D) {τ_m : ℝ} (hτm : 0 < τ_m) :
    let p := cdx25p1_selectedPunc D i.1 i.2
    let t := cdx25p1_selectedPartnerTorus D i
    let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z.1
    ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv) t.1)
      (A J T E : Cdx25B2RegularAnnulus M) (r₁ ν d σ c : ℝ),
      let Z := cdx25p1_actualChildAFullUnion D CA ∪ A.F '' cdx25B_annulus ∪ J.F '' cdx25B_annulus
      let X := stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
      let O := cdxUltra25_directChildCarrierObs D.B i.1
      1 < r₁ ∧ 0 < ν ∧ 0 < d ∧ d ≤ 1/16 ∧ 0 < σ ∧ σ ≤ 1 ∧ 0 < c ∧ c < 1 ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        J.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, J.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (a+ν • q.1.2.1,r₁ • q.1.1.1))) ∧
      (∀ q : attachingRegion, T.F (handleToEuc4 q.1) =
        E.F (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))) ∧
      (∀ q : attachingRegion, T.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        E.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
        cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1
          (torusThickMap (rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
            q.1.1.1 ((1+d) • rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      (∀ q : attachingRegion, E.F (handleToEuc4 q.1) ∈ cdxUltra25_selectedDescentReserve D.W p τ_m) ∧
      (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        ((D.Body.branch i.1).bB i.2).map q) ∧
      Disjoint (T.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) ∧
      Disjoint (T.F '' cdx25B_annulus) (O ∪ X ∪ range Sph.D_sph.disc.framing ∪ Z) ∧
      Disjoint (E.F '' cdx25B_annulus) (X ∪ range Sph.D_sph.disc.framing ∪ Z) ∧
      Disjoint (E.F '' cdx25B_openAnnulus) O ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill)
        (T.F '' cdx25B_annulus ∪ E.F '' cdx25B_annulus) := by
  intro p t z a
  obtain ⟨Sph,A,J,r₁,ν,d,hr,hν,hIn,hAJ,hJout,_,_,_,hready,hClearExit⟩ :=
    cdxAstra25_same_body_protected_meridian_seam D CA hFull probe hClear i
  obtain ⟨hd,hd',hOpen,hExact,hSphere,hSmall⟩ := hready
  obtain ⟨σ,E,hσ,hσ',hB,hFrame,hReserve,hESub,hEOpen⟩ :=
    cdx25p1_keep_nativeExit_into_descentReserve D i hd hd' hτm
  let X := stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let O := cdxUltra25_directChildCarrierObs D.B i.1
  let Z := cdx25p1_actualChildAFullUnion D CA ∪ A.F '' cdx25B_annulus ∪ J.F '' cdx25B_annulus
  have hXc : IsClosed X := by
    apply Qv.Q.S.isClosed_obstacleW.union
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hZc := (((cdx25p1_actualChildAFull_closed_clear_meridianSeams D CA).1.union
    (cdx25B_regular_annulus_compact A).isClosed).union (cdx25B_regular_annulus_compact J).isClosed)
  have hSc := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
  let Zall := O ∪ X ∪ range Sph.D_sph.disc.framing ∪ Z
  have hClosed : IsClosed Zall := (((cdxUltra25_directChildCarrierObs_isClosed D.B i.1).union hXc).union hSc).union hZc
  have hEavoid : Disjoint (E.F '' cdx25B_annulus) (X ∪ range Sph.D_sph.disc.framing ∪ Z) :=
    ((hExact.union_right hSphere).union_right hClearExit).mono_left hESub
  have hEO : Disjoint (E.F '' cdx25B_openAnnulus) O := hOpen.mono_left hEOpen
  obtain ⟨Room,hRoom,hRoomE,hRoomSize⟩ := s2b_exists_open_nhd_controlDiam P.continuous_r
    (cdx25B_regular_annulus_compact E) (hSmall.mono hESub)
  have hFace (q : attachingRegion) : E.F (handleToEuc4 q.1) ∈ Room ∩ Zallᶜ := by
    have hc : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1:ℝ)≤1) (by norm_num) q
    have ho : handleToEuc4 q.1 ∈ cdx25B_openAnnulus := by
      refine ⟨hc.1,?_,hc.2.2⟩
      rw [euc4ToEuc2Prod_handleToEuc4,mem_sphere_zero_iff_norm.mp q.2]
      norm_num
    have hcE := mem_image_of_mem E.F hc
    refine ⟨hRoomE hcE,?_⟩
    rintro (((h|h)|h)|h)
    · exact disjoint_left.mp hEO (mem_image_of_mem E.F ho) h
    · exact disjoint_left.mp hEavoid hcE (Or.inl (Or.inl h))
    · exact disjoint_left.mp hEavoid hcE (Or.inl (Or.inr h))
    · exact disjoint_left.mp hEavoid hcE (Or.inr h)
  obtain ⟨c,T,hc,hc1,hTin,hTE,hTR,hSep⟩ :=
    cdxAstra25_regular_predecessor_at_inner_face E (hRoom.inter hClosed.isOpen_compl) hFace
  exact ⟨Sph,A,J,T,E,r₁,ν,d,σ,c,hr,hν,hd,hd',hσ,hσ',hc,hc1,hIn,hAJ,hJout,hTin,hTE,
    hFrame,hReserve,hB,hSep,disjoint_left.mpr (fun _ hw => (hTR hw).2),
    hEavoid,hEO,hRoomSize.mono (union_subset (hTR.trans inter_subset_left) hRoomE)⟩

#print axioms cdxAstra25_same_body_descent_predecessor

end Poincare4DModern.Core
