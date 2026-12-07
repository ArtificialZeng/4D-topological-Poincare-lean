import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_03_SubtowerClearances4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_04_PushDownClearFinalize4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P1_03_CloseEmbeddedP1AndStep2K1_4D

/- Modularized from the parallel P181S3_S2P2_02 draft; independently checked in this lane. -/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section S2P2Close

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1600000 in
/-- **UNCONDITIONAL CLOSURE (`k = 0`) of Step 2 Piece 2 (`P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted`)**! -/
theorem cdxS2P2_step2_P2_uncond :
    P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 P1 r_L _hr0 _hr1 k T6_tw
    _htow_tw hCol_eq hBase_eq _hL_eq _hW_sub hEqΦ j o t' ht'_bdy w h h_sm hh hgen _hfirst hTw_germ
    a₁ a₄ R₃ ε_bl G_bl b' D' ha₁0 ha₁₄ ha₄1 h1R₃ hεbl hGen' hBal' hG_cd hG_core hG_out hG_bij
    hD'_open_own hD'_foreign hD'_obs hD'_guard hD'_mixed
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {q : StandardHandle | (1 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
  rcases j with ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, hj_neg⟩
  let T6₁ := P1.T6₁ k
  let dec := P1.dec₁ k
  let st := dec.r₆ i₁ i₂ i₃ i₄ i₅
  let p := o.1.1
  let anchor : M := T6₁.collar.collarMap p1bStep3_t6_anchorCollarPt
  have hisPlus2_false : dec.isPlus2 i₂ = false := hj_neg
  have hst_sub_T : st.support ⊆ T6₁.tower.support := dec.stage6_subset ⟨i₁, i₂, i₃, i₄, i₅⟩
  have hst_W : st.support ⊆ T6₁.W := hst_sub_T.trans (subset_union_left.trans T6₁.base_sub)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6₁.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hr2_surf_eq : (dec.r₂ i₁).support = (dec.r₂ i₁).surface.image :=
    (dec.r₂ i₁).support_of_single_sheet (by simp)
  have hst_sub_h1 : st.support ⊆ (dec.h₁ i₁).support :=
    ((((s2p2_r6_sub_h5 dec i₁ i₂ i₃ i₄ i₅).trans (s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ i₅)).trans
      (s2p2_h4_sub_h3 dec i₁ i₂ i₃ i₄)).trans (s2p2_h3_sub_h2 dec i₁ i₂ i₃)).trans (s2p2_h2_sub_h1 dec i₁ i₂)
  -- Step 0: Open room `Ω_star`
  let A_for (l : OG.κ) : Set M := if l = k then ∅ else (P1.T6₁ l).baseCarrier
  have hZfor_lf : LocallyFinite A_for :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega) A_for
      fun l x hx => by
        dsimp only [A_for] at hx; split_ifs at hx with hl
        · exact hx.elim
        · exact p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
  let Z_forBase : Set M := ⋃ l : OG.κ, A_for l
  have hZfor_cl : IsClosed Z_forBase := hZfor_lf.isClosed_iUnion fun l => by
    dsimp only [A_for]; split_ifs
    · exact isClosed_empty
    · exact (P1.T6₁ l).isCompact_baseCarrier.isClosed
  let Z_guard : Set M :=
    ⋃ a : Σ l : OG.κ, {s : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal s = true},
      p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)
  have hZgrd_lf : LocallyFinite (fun a : Σ l : OG.κ, {s : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal s = true} =>
      p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 10) (by omega) (by omega)
      (fun l s => p1bStep3_height2Grope_guardSet (P1.G7_pos l s) (r_L l s))
      (fun l s x hx => P1.G7_pos_mixed l s x (p1bStep3_height2Grope_guardSet_subset_carrier _ _ hx))
  have hZgrd_cl : IsClosed Z_guard := hZgrd_lf.isClosed_iUnion fun a =>
    (p1bStep3_height2Grope_guardSet_isCompact (P1.G7_pos a.1 a.2) (r_L a.1 a.2)).isClosed
  let Ω_star : Set M :=
    {x : M | P1BStep3MixedChain r ε 12 40 x anchor} \ (OG.obstacleWExt ∪ Z_forBase ∪ Z_guard)
  have hΩ_o : IsOpen Ω_star :=
    (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) anchor).sdiff
      ((OG.isClosed_obstacleWExt.union hZfor_cl).union hZgrd_cl)
  have hΩ_obs : Disjoint Ω_star OG.obstacleWExt :=
    disjoint_left.mpr fun _ hx hK => hx.2 (Or.inl (Or.inl hK))
  have hD'_Ω : range D'.disc.core ⊆ Ω_star := by
    intro x hx
    refine ⟨p1bStep3_mixedChain_mono (by omega) (by omega) (hD'_mixed x hx), ?_⟩
    rintro ((hK | hF) | hG)
    · exact disjoint_left.mp hD'_obs hx hK
    · rcases mem_iUnion.mp hF with ⟨l, hl⟩
      dsimp only [A_for] at hl; split_ifs at hl with hlk
      · exact hl
      · exact disjoint_left.mp (hD'_foreign l hlk) hx hl
    · rcases mem_iUnion.mp hG with ⟨⟨l, s⟩, hgs⟩
      exact disjoint_left.mp (hD'_guard l s) hx hgs
  -- Step 1: Local collar chart on `T6_tw` and Rodrigues splice (`FillTwist_02B`)!
  let g_tw : FramedCircle := T6_tw.tower.terminalBoundary t'
  have hg_W : g_tw.support ⊆ T6_tw.W :=
    (T6_tw.tower.outlet_subset t').trans (subset_union_left.trans T6_tw.base_sub)
  obtain ⟨U_col, V_col, Φ_inv, d_c, R_c, ε_c, hUcol_o, hVcol_o, hd_c0, hd_c1, hR_c1, hε_c0,
      hAnn_U, hΨ_cd, hΨ_bij, hΨ_maps, hΦinv_cd, hΦ_left, hΦ_right⟩ :=
    p1bStep3_local_collar_chart_of_embedded T6_tw.openW T6_tw.smooth T6_tw.regular T6_tw.injective g_tw hg_W
  let Ψ_tw : Euc4 → M := T6_tw.Φ ∘ g_tw.chart ∘ complexTwoToEuc4CLE_A8.symm
  have hGerm_tw : Ψ_tw =ᶠ[𝓝ˢ (euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}))]
      (T6₁.Φ ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘ st.surface.sites.outletChart p.1 .second 1 ∘
        complexTwoToEuc4CLE_A8.symm) := by
    obtain ⟨U_c, hUc_o, hAtt_Uc, hEq_Uc⟩ := mem_nhdsSet_iff_exists.mp hTw_germ
    have hS1_eq : complexTwoToEuc4CLE_A8 '' attachingCircle =
        euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}) := by
      ext z; constructor
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        rw [attachingCircle_iff] at hab; rcases hab with ⟨ha1, rfl⟩
        exact ⟨(complexToEuc2CLE_A8 a, 0),
          ⟨mem_sphere_zero_iff_norm.mpr (by rw [complexToEuc2CLE_A8_norm]; exact ha1), rfl⟩,
          by simp [complexTwoToEuc4CLE_A8_apply]⟩
      · rintro ⟨⟨u, v⟩, ⟨hu1, hv0⟩, rfl⟩
        have hv : v = 0 := hv0; subst hv
        refine ⟨(complexToEuc2CLE_A8.symm u, 0), attachingCircle_iff.mpr
          ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp hu1, rfl⟩, ?_⟩
        simp [complexTwoToEuc4CLE_A8_apply]
    refine Filter.eventually_of_mem (mem_nhdsSet_iff_exists.mpr ⟨complexTwoToEuc4CLE_A8 '' U_c,
      complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap _ hUc_o, hS1_eq ▸ image_mono hAtt_Uc, Subset.rfl⟩) ?_
    rintro _ ⟨q, hqU, rfl⟩
    change (T6_tw.Φ ∘ g_tw.chart) (complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 q)) =
      (T6₁.Φ ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘ st.surface.sites.outletChart p.1 .second 1)
        (complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 q))
    rw [complexTwoToEuc4CLE_A8.symm_apply_apply]
    exact hEq_Uc hqU
  let K_rest_T : Set complexTwoSpace := T6₁.tower.support \ st.interiorSupport
  have hKrestT_cpt : IsCompact K_rest_T := s2p2_K_rest_T_isCompact dec T6₁.admissible ⟨i₁, i₂, i₃, i₄, i₅⟩
  let Z_rod : Set M := T6₁.Φ '' (K_rest_T ∪ T6₁.L) ∪ range T6₁.collar.collarMap
  have hZrod_cl : IsClosed Z_rod :=
    (((hKrestT_cpt.union T6₁.compactL).image_of_continuousOn
      (T6₁.smooth.continuousOn.mono ((union_subset_union_left _ sdiff_subset).trans T6₁.base_sub))).union
      (isCompact_range T6₁.collar.isEmbedding.continuous)).isClosed
  have hZrod_sub_base : Z_rod ⊆ T6₁.baseCarrier :=
    union_subset_union_left _ (image_mono (union_subset_union_left _ sdiff_subset))
  have hD'_open_Zrod : Disjoint (D'.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) Z_rod := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hZ
    exact hD'_open_own u.1 hu (by rw [discCoreMap4D_eq_core]; exact hZrod_sub_base hZ)
  have hBdy_sub_stInt : (st.surface.outgoingBoundary (p, .second)).support ⊆ st.interiorSupport :=
    fun _ hx => Or.inl (st.surface.outgoingBoundary_subset_interior (p, .second) hx)
  have hBdy_Zrod : Disjoint (T6₁.Φ '' (st.surface.outgoingBoundary (p, .second)).support) Z_rod := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ (⟨y, hyK | hyL, hyEq⟩ | hyC)
    · have hxy := T6₁.injective (T6₁.base_sub (Or.inl hyK.1)) (hst_W (st.nostrict (hBdy_sub_stInt hx))) hyEq
      exact hyK.2 (hxy ▸ hBdy_sub_stInt hx)
    · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inr ⟨y, hyL, hyEq⟩)
        ⟨x, hst_sub_h1 (st.nostrict (hBdy_sub_stInt hx)), rfl⟩
    · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inl hyC)
        ⟨x, hst_sub_h1 (st.nostrict (hBdy_sub_stInt hx)), rfl⟩
  have hD'_open_st : Disjoint (D'.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) (T6₁.Φ '' st.support) := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨y, hy, hyEq⟩
    exact hD'_open_own u.1 hu (by rw [discCoreMap4D_eq_core, ← hyEq]; exact Or.inl ⟨y, Or.inl (hst_sub_T hy), rfl⟩)
  obtain ⟨b_rod, C_rod, d_t, r_in, R_t, θ, hdc_dt, hdt0, hdt_rin, hrin_lt1, h1Rt, hRt_Rc,
      hCrod_Ω, hCrod_gen, hCrod_bal, hCrod_col, hCrod_reg, hCrod_det, hθ_cd, hθ_trig,
      hCrod_Zrod, hCrod_caps, hCrod_outSt, hCrod_in_out, hCrod_finSt, hCrod_goodSt⟩ :=
    p1bStep3_rodrigues_splice_on_stage6 P.orient st p T6₁.openW T6₁.smooth T6₁.injective T6₁.regular hst_W
      D' ha₁0 ha₁₄ ha₄1 h1R₃ hεbl hGen' hBal' hG_cd hG_core hG_out hG_bij
      hΩ_o hΩ_obs hD'_Ω hZrod_cl hD'_open_Zrod hBdy_Zrod hD'_open_st h h_sm hh hgen
      hUcol_o hVcol_o hd_c0 hd_c1 hR_c1 hε_c0 hAnn_U hΨ_cd hΨ_bij hΨ_maps hΦinv_cd hΦ_left hΦ_right hGerm_tw
  have hRaw_inj : InjOn (fun u : Euc2 => Ψ_tw (euc2ProdToEuc4 (u, 0))) {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have h1 : euc2ProdToEuc4 (u₁, 0) ∈ U_col :=
      hAnn_U ⟨by simpa using hdc_dt.trans_lt hu₁.1, by simpa using hu₁.2.trans_le hRt_Rc, by simpa using hε_c0⟩
    have h2 : euc2ProdToEuc4 (u₂, 0) ∈ U_col :=
      hAnn_U ⟨by simpa using hdc_dt.trans_lt hu₂.1, by simpa using hu₂.2.trans_le hRt_Rc, by simpa using hε_c0⟩
    have hq := (hΦ_left _ h1).symm.trans ((congrArg Φ_inv hEq).trans (hΦ_left _ h2))
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun q => (euc4ToEuc2Prod q).1) hq
  have hCrod_outer_disj_base : ∀ u : Euc2, r_in ≤ ‖u‖ → ‖u‖ < 1 → discCoreMap4D C_rod.disc u ∉ T6₁.baseCarrier := by
    intro u hu1 hu2 hmem
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu2.le⟩
    rw [discCoreMap4D_eq_core C_rod.disc uD] at hmem
    rcases hmem with ⟨y, hyT | hyL, hyEq⟩ | hyC
    · by_cases hySt : y ∈ st.interiorSupport
      · rcases hySt with hyS | hyCap
        · exact disjoint_left.mp hCrod_outSt ⟨uD, ⟨hu1, hu2⟩, rfl⟩ ⟨y, s2p2_surf_int_sub_image st.surface hyS, hyEq⟩
        · rcases hyCap with ⟨_, q, hq, hyq⟩
          exact disjoint_left.mp (hCrod_caps q hq) ⟨uD, hu2, rfl⟩ ⟨y, s2p2_surf_int_sub_image (st.cap q) hyq, hyEq⟩
      · exact disjoint_left.mp hCrod_Zrod ⟨uD, hu2, rfl⟩ (Or.inl ⟨y, Or.inl ⟨hyT, hySt⟩, hyEq⟩)
    · exact disjoint_left.mp hCrod_Zrod ⟨uD, hu2, rfl⟩ (Or.inl ⟨y, Or.inr hyL, hyEq⟩)
    · exact disjoint_left.mp hCrod_Zrod ⟨uD, hu2, rfl⟩ (Or.inr hyC)
  have hgtw_sub_T1 : g_tw.support ⊆ T6₁.tower.support := by
    dsimp only [g_tw]; rw [ht'_bdy]; exact (hBdy_sub_stInt.trans st.nostrict).trans hst_sub_T
  have hCrod_bdy_mem : ∀ w : ClosedD2, ‖w.1‖ = 1 → ∃ y ∈ g_tw.support, C_rod.disc.core w = T6₁.Φ y := by
    intro w hw1
    let z : complexTwoSpace := (complexToEuc2CLE_A8.symm w.1, 0)
    have hz_att : z ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hw1, rfl⟩
    have hz_eq : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (w.1, 0)) = z := by
      apply Prod.ext <;> simp [z, complexTwoToEuc4CLE_A8]
    refine ⟨g_tw.chart z, ⟨z, hz_att, rfl⟩, ?_⟩
    rw [← discCoreMap4D_eq_core]; change C_rod.disc.extMap (euc2ProdToEuc4 (w.1, 0)) = _
    rw [hCrod_col w.1 (by linarith only [hw1, hdt_rin, hrin_lt1]) (by linarith only [hw1, h1Rt])]
    change T6_tw.Φ (g_tw.chart (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (w.1, 0)))) = _
    rw [hz_eq]; exact hEqΦ (Or.inl (hgtw_sub_T1 ⟨z, hz_att, rfl⟩))
  -- Step 2: Check `S.closedCarrier` disjointness on `S¹` and call `s2p2_restrict_and_transfer`!
  let S := P1.S_clean k i₁
  have hS_disj_other_base : Disjoint S.closedCarrier (T6₁.baseCarrier \ T6₁.Φ '' (dec.r₂ i₁).surface.image) := by
    rw [disjoint_left]; intro y hyS ⟨hyB, hyNR⟩
    rcases hyS with ((hΔ | hM) | hV) | hF
    · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inl hΔ) hyB
    · rcases hM with ⟨q, rfl⟩
      obtain ⟨u, _, huEq⟩ := S.M_base_loc q hyB
      rw [← huEq, (S.z_props u).2] at hyNR
      exact hyNR (mem_image_of_mem _ (mem_image_of_mem _
        (((dec.r₂ i₁).surface.sites.planeInclusion_mem_surface_iff
          (sub1BC05A_rem34_sub_chart (dec.r₂ i₁).surface.sites (S.z_props u).1.2)).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (S.z_props u).1.1).le))))
    · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inr hV) hyB
    · exact disjoint_left.mp S.F_disj_other_base hF ⟨hyB, hyNR⟩
  have hgtw_disj_r2 : Disjoint g_tw.support (dec.r₂ i₁).surface.image := by
    dsimp only [g_tw]; rw [ht'_bdy, disjoint_left]; intro x hx hxR
    obtain ⟨_, _, hst_i2, _⟩ := s2p2_stage6_int_chain dec T6₁.admissible i₁ i₂ i₃ i₄ i₅
    exact disjoint_left.mp (ha₂.interior_disjoint i₂) (hst_i2 (hBdy_sub_stInt hx)) (hr2_surf_eq ▸ hxR)
  have hCrod_S1_disj_S : Disjoint (discCoreMap4D C_rod.disc '' Metric.sphere (0 : Euc2) 1) S.closedCarrier := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hyS
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    obtain ⟨y, hyG, hyEq⟩ := hCrod_bdy_mem ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ hu1
    rw [discCoreMap4D_eq_core C_rod.disc ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, hyEq] at hyS
    refine disjoint_left.mp hS_disj_other_base hyS ⟨Or.inl ⟨y, Or.inl (hgtw_sub_T1 hyG), rfl⟩, ?_⟩
    rintro ⟨z, hzR, hzEq⟩
    have hzy := T6₁.injective (T6₁.base_sub (Or.inl (s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ (hr2_surf_eq ▸ hzR)))))
      (T6₁.base_sub (Or.inl (hgtw_sub_T1 hyG))) hzEq
    exact disjoint_left.mp hgtw_disj_r2 (hzy ▸ hyG) hzR
  obtain ⟨r_in', ρ_t, b_in, C_in, hrin_le_rin', hrin'_lt1, hdt_rin', hrin'_pos, hρt0, hρt1,
      hAout'_cpt, hAout'_disj_S, _, hCin_ext, hCin_sub_rod, hCin_open_disj_Aout', hb_in_disj_Kbdy,
      hCin_gen, hCin_bal, hGood_st_in⟩ :=
    s2p2_restrict_and_transfer P.orient C_rod hdt0 hdt_rin hrin_lt1 h1Rt
      hCrod_gen hCrod_bal hCrod_col hCrod_reg hRaw_inj hCrod_in_out
      S.isCompact_closedCarrier.isClosed T6₁.isCompact_baseCarrier.isClosed
      hCrod_S1_disj_S hCrod_outer_disj_base st.surface T6₁.Φ hCrod_outSt hCrod_finSt hCrod_goodSt
  have hCin_core_pt (u : ClosedD2) : ∃ hlt : ‖r_in' • u.1‖ < 1,
      C_in.disc.core u = C_rod.disc.core ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr hlt.le⟩ := by
    have hlt : ‖r_in' • u.1‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le]
      nlinarith only [hrin'_pos, hrin'_lt1, mem_closedBall_zero_iff.mp u.2, norm_nonneg u.1]
    refine ⟨hlt, ?_⟩
    rw [← discCoreMap4D_eq_core]
    change C_in.disc.extMap (euc2ProdToEuc4 (u.1, 0)) = _
    rw [hCin_ext]; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    exact discCoreMap4D_eq_core C_rod.disc ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr hlt.le⟩
  have hCin_disj_Zrod : Disjoint (range C_in.disc.core) Z_rod := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hz
    obtain ⟨hlt, hpt⟩ := hCin_core_pt u
    rw [hpt] at hz
    exact disjoint_left.mp hCrod_Zrod ⟨⟨r_in' • u.1, mem_closedBall_zero_iff.mpr hlt.le⟩, hlt, rfl⟩ hz
  -- Step 3: Build `O_bdy` around `b_in` avoiding `S.closedCarrier ∪ T6₁.baseCarrier`!
  obtain ⟨ε_ob, hεob_pos, hεob_sub⟩ :=
    (isCompact_range b_in.isEmbedding.continuous).exists_thickening_subset_open
      (S.isCompact_closedCarrier.isClosed.union T6₁.isCompact_baseCarrier.isClosed).isOpen_compl
      (disjoint_left.mp hb_in_disj_Kbdy)
  let O_bdy : Set M := Metric.thickening (ε_ob / 2) (range b_in.map)
  have hObdy_o : IsOpen O_bdy := Metric.isOpen_thickening
  have hObdy_sub : range b_in.map ⊆ O_bdy := Metric.self_subset_thickening (half_pos hεob_pos) _
  have hObdy_cl_disj : Disjoint (closure O_bdy) (S.closedCarrier ∪ T6₁.baseCarrier) := by
    rw [disjoint_left]; intro y hyCl hyK
    have hyTh : y ∈ Metric.thickening ε_ob (range b_in.map) :=
      (Metric.closure_thickening_subset_cthickening _ _).trans
        (Metric.cthickening_subset_thickening' hεob_pos (half_lt_self hεob_pos) _) hyCl
    exact hεob_sub hyTh hyK
  -- Step 4: Build subtower `T_sub` and verify all clearances via `cdxS2P2_subtower_build_and_goodHits`!
  obtain ⟨hTsub_adm, hTsub_supp_eq, hTsub_W, hTsub_sub_Ω, _, hKrestBase_sub_Zrod,
      hKkeep_cpt, hKkeep_sub_base, hZext_disj_act, hGood_Tsub, hKkeep_disj_R₂, hBase_cov⟩ :=
    cdxS2P2_subtower_build_and_goodHits P1 r_L k i₁ i₂ i₃ i₄ i₅ hisPlus2_false o ht'_bdy rfl
      C_rod C_in hrin_le_rin' hrin'_pos hrin'_lt1 hCin_core_pt hCrod_outer_disj_base hCrod_bdy_mem
      hCrod_caps hCin_disj_Zrod hGood_st_in (hObdy_cl_disj.mono_right subset_union_right)
  -- Step 5: Push down, paired-clear `r₂`, glue back, and build `SwarmLevel4OutletDisk`!
  exact cdxS2P2_pushdown_clear_glue_finalize P1 r_L k T6_tw hCol_eq hBase_eq i₁ i₂ i₃ i₄ i₅ o t' ht'_bdy
    hΩ_o hΩ_obs rfl hUcol_o hVcol_o hε_c0 hAnn_U hΨ_cd hΨ_bij hΨ_maps hΦinv_cd hΦ_left hΦ_right
    C_rod C_in hdc_dt hdt0 hrin_le_rin' hdt_rin' hrin'_pos hrin'_lt1 h1Rt hRt_Rc hρt0 hρt1
    hCrod_Ω hCrod_col hCrod_reg hCrod_det hθ_cd hθ_trig hRaw_inj hCrod_outer_disj_base hCrod_bdy_mem
    hgtw_disj_r2 hAout'_cpt hAout'_disj_S hCin_ext hCin_sub_rod hCin_open_disj_Aout' hb_in_disj_Kbdy
    hCin_gen hCin_bal hCin_disj_Zrod hObdy_o hObdy_sub hObdy_cl_disj
    (fun b₂ => if b₂ = i₂ then dec.h₂ i₁ i₂ else Tower.terminal ((dec.r₂ i₁).outletCircle b₂))
    (ite_eq_left rfl) _ rfl hTsub_adm hTsub_supp_eq hTsub_W hTsub_sub_Ω
    hKrestBase_sub_Zrod hKkeep_cpt hKkeep_sub_base hZext_disj_act hGood_Tsub hKkeep_disj_R₂ hBase_cov

/-- **UNCONDITIONAL CLOSURE (`k = 0`) OF BKKPR PROP. 18.1 STEP 2 (`P1BStep3Prop181_Step2_MinusFillsG7`)**! -/
theorem cdxS2P2_prop181_step2_uncond :
    P1BStep3Prop181_Step2_MinusFillsG7 :=
  p1bStep3_p181s3_step2_of_P2_only cdxS2P2_step2_P2_uncond


end S2P2Close
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS2P2_step2_P2_uncond
#print axioms Poincare4DModern.Core.cdxS2P2_prop181_step2_uncond
