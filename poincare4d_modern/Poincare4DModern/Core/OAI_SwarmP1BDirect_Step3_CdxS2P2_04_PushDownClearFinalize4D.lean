import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_01_GlueAndAngleTransfer4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P2_01_SubtowerAndSplice4D

/- Modularized from the parallel P181S3_S2P2_02 draft; independently checked in this lane. -/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
attribute [local instance] Classical.propDecidable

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
theorem cdxS2P2_pushdown_clear_glue_finalize
    (P1 : P1BStep3Prop181Step1Data D H5)
    (r_L : ∀ k s, GropeLeafCapIndex (P1.G7_pos k s).grope → ℝ)
    (k : OG.κ) (T6_tw : P1BDirectRerootedSixLevel D H5.U k)
    (hCol_eq : T6_tw.collar.collarMap = (P1.T6₁ k).collar.collarMap)
    (hBase_eq : T6_tw.baseCarrier = (P1.T6₁ k).baseCarrier)
    (i₁ : (P1.dec₁ k).r₁.Outlet) (i₂ : ((P1.dec₁ k).r₂ i₁).Outlet)
    (i₃ : ((P1.dec₁ k).r₃ i₁ i₂).Outlet) (i₄ : ((P1.dec₁ k).r₄ i₁ i₂ i₃).Outlet)
    (i₅ : ((P1.dec₁ k).r₅ i₁ i₂ i₃ i₄).Outlet)
    (o : ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).Outlet)
    (t' : T6_tw.tower.Terminal)
    (ht'_bdy : T6_tw.tower.terminalBoundary t' =
      ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).surface.outgoingBoundary (o.1.1, .second))
    {Ω_star : Set M} (hΩ_o : IsOpen Ω_star) (hΩ_obs : Disjoint Ω_star OG.obstacleWExt)
    (hΩ_eq : Ω_star = {x : M | P1BStep3MixedChain r ε 12 40 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)} \
      (OG.obstacleWExt ∪ (⋃ l : OG.κ, if l = k then ∅ else (P1.T6₁ l).baseCarrier) ∪
        ⋃ a : Σ l : OG.κ, {s : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal s = true},
          p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)))
    {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4} {d_c R_c ε_c : ℝ}
    (hUcol_o : IsOpen U_col) (hVcol_o : IsOpen V_col)
    (hε_c0 : 0 < ε_c)
    (hAnn_U : {q : Euc4 | d_c < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_c ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_c} ⊆ U_col)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) U_col)
    (hΨ_bij : ∀ q ∈ U_col, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
        (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm)) q))
    (hΨ_maps : MapsTo (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv ((T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q)
    (hΦ_right : ∀ y ∈ V_col, (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y)
    {b_rod b_in : FramedDiskBoundary M OG.obstacleWExt}
    (C_rod : SmoothCap4D b_rod) (C_in : SmoothCap4D b_in)
    {d_t r_in r_in' R_t ρ_t : ℝ} {θ : Euc2 → ℝ}
    (hdc_dt : d_c ≤ d_t) (hdt0 : 0 < d_t) (hrin_le_rin' : r_in ≤ r_in')
    (hdt_rin' : d_t < r_in') (hrin'_pos : 0 < r_in') (hrin'_lt1 : r_in' < 1)
    (h1Rt : 1 < R_t) (hRt_Rc : R_t ≤ R_c) (hρt0 : 0 < ρ_t) (hρt1 : ρ_t ≤ 1)
    (hCrod_Ω : range C_rod.disc.framing ⊆ Ω_star)
    (hCrod_col : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      C_rod.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    (hCrod_reg : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (C_rod.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
        C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0))))
    (hCrod_det : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap)
    (hθ_cd : ContDiffOn ℝ ∞ θ {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t})
    (hθ_trig : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0)))
      Real.cos (θ u) = A (euc2BasisFun 0) 0 / Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2) ∧
      Real.sin (θ u) = A (euc2BasisFun 0) 1 / Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2))
    (hRaw_inj : InjOn (fun u : Euc2 => (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm)
      (euc2ProdToEuc4 (u, 0))) {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t})
    (hCrod_outer_disj_base : ∀ u : Euc2, r_in ≤ ‖u‖ → ‖u‖ < 1 → discCoreMap4D C_rod.disc u ∉ (P1.T6₁ k).baseCarrier)
    (hCrod_bdy_mem : ∀ w : ClosedD2, ‖w.1‖ = 1 →
      ∃ y ∈ (T6_tw.tower.terminalBoundary t').support, C_rod.disc.core w = (P1.T6₁ k).Φ y)
    (hgtw_disj_r2 : Disjoint (T6_tw.tower.terminalBoundary t').support ((P1.dec₁ k).r₂ i₁).surface.image)
    (hAout'_cpt : IsCompact (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}))
    (hAout'_disj_S : Disjoint (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}) (P1.S_clean k i₁).closedCarrier)
    (hCin_ext : ∀ z : Euc4, C_in.disc.extMap z =
      C_rod.disc.extMap (euc2ProdToEuc4 (r_in' • (euc4ToEuc2Prod z).1, ρ_t • (euc4ToEuc2Prod z).2)))
    (hCin_sub_rod : range C_in.disc.framing ⊆ range C_rod.disc.framing)
    (hCin_open_disj_Aout' : Disjoint (C_in.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2})
      (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}))
    (hb_in_disj_Kbdy : Disjoint (range b_in.map) ((P1.S_clean k i₁).closedCarrier ∪ (P1.T6₁ k).baseCarrier))
    (hCin_gen : P1BStep2GenericCap P.orient C_in)
    (hCin_bal : discSelfInterSignSum P.orient C_in.disc = 0)
    (hCin_disj_Zrod : Disjoint (range C_in.disc.core)
      ((P1.T6₁ k).Φ '' (((P1.T6₁ k).tower.support \ ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport) ∪ (P1.T6₁ k).L) ∪
        range (P1.T6₁ k).collar.collarMap))
    {O_bdy : Set M} (hObdy_o : IsOpen O_bdy) (hObdy_sub : range b_in.map ⊆ O_bdy)
    (hObdy_cl_disj : Disjoint (closure O_bdy) ((P1.S_clean k i₁).closedCarrier ∪ (P1.T6₁ k).baseCarrier))
    (h_sub : ((P1.dec₁ k).r₂ i₁).Outlet → Tower)
    (hh_sub_i2 : h_sub i₂ = (P1.dec₁ k).h₂ i₁ i₂)
    (T_sub : Tower) (hTsub_eq : T_sub = Tower.attach ((P1.dec₁ k).r₂ i₁) h_sub)
    (hTsub_adm : T_sub.Admissible)
    (hTsub_supp_eq : T_sub.support = ((P1.dec₁ k).r₂ i₁).support ∪ ((P1.dec₁ k).h₂ i₁ i₂).support)
    (hTsub_W : T_sub.support ⊆ (P1.T6₁ k).W)
    (hTsub_sub_Ω : (P1.T6₁ k).Φ '' T_sub.support ⊆ Ω_star)
    {K_rest_base_sub : Set M}
    (hKrestBase_sub_Zrod : K_rest_base_sub ⊆
      (P1.T6₁ k).Φ '' (((P1.T6₁ k).tower.support \ ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport) ∪ (P1.T6₁ k).L) ∪
        range (P1.T6₁ k).collar.collarMap)
    (hKkeep_cpt : IsCompact (K_rest_base_sub ∪ (P1.T6₁ k).Φ '' ((P1.dec₁ k).h₂ i₁ i₂).support))
    (hKkeep_sub_base : K_rest_base_sub ∪ (P1.T6₁ k).Φ '' ((P1.dec₁ k).h₂ i₁ i₂).support ⊆ (P1.T6₁ k).baseCarrier)
    (hZext_disj_act : Disjoint (closure (O_bdy ∪ OG.obstacleWExt ∪ K_rest_base_sub ∪
        (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖})))
      ((P1.T6₁ k).Φ '' p1bStep2_towerActiveAboveRoot T_sub))
    (hGood_Tsub : P1BStep2GoodTowerHits P.orient C_in T_sub (P1.T6₁ k).Φ)
    (hKkeep_disj_R₂ : Disjoint (K_rest_base_sub ∪ (P1.T6₁ k).Φ '' ((P1.dec₁ k).h₂ i₁ i₂).support)
      ((P1.T6₁ k).Φ '' (((P1.dec₁ k).r₂ i₁).surface.parametrization '' ((P1.dec₁ k).r₂ i₁).surface.sites.regularInterior)))
    (hBase_cov : (P1.T6₁ k).baseCarrier ⊆
      (K_rest_base_sub ∪ (P1.T6₁ k).Φ '' ((P1.dec₁ k).h₂ i₁ i₂).support) ∪
      (P1.T6₁ k).Φ '' ((P1.dec₁ k).r₂ i₁).surface.image) :
    ∃ F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt (T6_tw.tower.terminalBoundary t')
        T6_tw.Φ (T6_tw.D_o t') (T6_tw.U_mod t'),
      {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ F.disc.disc.core q.1 = F.disc.disc.core q.2}.Finite ∧
      (∀ u : Euc2, ‖u‖ < 1 → F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6_tw.baseCarrier) ∧
      (∀ l, l ≠ k → Disjoint (range F.disc.disc.core) (P1.T6₁ l).baseCarrier) ∧
      Disjoint (range F.disc.disc.core) OG.obstacleWExt ∧
      (∀ l s, Disjoint (range F.disc.disc.core)
        (p1bStep3_height2Grope_guardSet (P1.G7_pos l s) (r_L l s))) ∧
      (∀ x ∈ range F.disc.disc.core,
        P1BStep3MixedChain r ε 12 40 x (T6_tw.collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  let T6₁ := P1.T6₁ k
  let dec := P1.dec₁ k
  let st := dec.r₆ i₁ i₂ i₃ i₄ i₅
  let S := P1.S_clean k i₁
  let A_out' : Set M := C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}
  let K_keep : Set M := K_rest_base_sub ∪ T6₁.Φ '' (dec.h₂ i₁ i₂).support
  let R₂_reg : Set M := T6₁.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6₁.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hr2_surf_eq : (dec.r₂ i₁).support = (dec.r₂ i₁).surface.image :=
    (dec.r₂ i₁).support_of_single_sheet (by simp)
  -- 1. Push down `C_in` along `T_sub` to `(dec.r₂ i₁)`!
  obtain ⟨Φ_pd, C_in_pd, _, new_pairs, _, _, hΦpd_Ω, hΦpd_Z, _, hFr_pd, _, hCo_pd, _, hGen_pd, hsi_pd,
      hGerm_pd, hDisj_above_pd, hGood_r2_pd, hPairs_nd, _, hPairs_eq_raw, hPairs_opp_raw⟩ :=
    p1bStep2_pushDown_tower_to_root P.orient T6₁.openW T6₁.smooth T6₁.injective T6₁.regular T_sub
      (dec.r₂ i₁) h_sub hTsub_eq hTsub_adm hTsub_W C_in hΩ_o hTsub_sub_Ω hObdy_o hObdy_sub
      (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      hZext_disj_act finite_empty ((by simp)) hCin_gen hGood_Tsub
  -- 2. Paired `r₂`-clearing in `U_room := Ω_star \ A_out'` via `sub1BC05A_clear_r2_pairs_in_openRoom`!
  let U_room : Set M := Ω_star \ A_out'
  have hUroom_o : IsOpen U_room := hΩ_o.sdiff hAout'_cpt.isClosed
  have hUroom_obs : Disjoint U_room OG.obstacleWExt := hΩ_obs.mono_left sdiff_subset
  have hCin_pd_open_U : C_in_pd.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ⊆ U_room := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨_, ⟨q₀, rfl⟩, hq₀⟩ := hFr_pd ▸ mem_range_self q
    refine ⟨?_, ?_⟩
    · by_contra hnotΩ
      have hEq := Φ_pd.injective (hq₀.trans (hΦpd_Ω _ hnotΩ).symm)
      exact hnotΩ (hEq ▸ hCrod_Ω (hCin_sub_rod (mem_range_self q₀)))
    · intro hA
      have hEq := Φ_pd.injective (hq₀.trans (hΦpd_Z _ (Or.inr hA)).symm)
      by_cases hqo : (q₀.1 : Euc2) ∈ OpenD2
      · exact disjoint_left.mp hCin_open_disj_Aout' ⟨q₀, hqo, rfl⟩ (hEq ▸ hA)
      · have hq1 : ‖(q₀.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp q₀.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
        exact disjoint_left.mp C_in_pd.open_disj_bdy ⟨q, hq, rfl⟩
          (hEq ▸ ⟨⟨q₀, mem_sphere_zero_iff_norm.mpr hq1⟩, (C_in.disc.agrees_boundary _).symm⟩)
  have hS_U : S.closedCarrier ⊆ U_room := by
    intro y hyS
    refine ⟨?_, disjoint_left.mp hAout'_disj_S.symm hyS⟩
    rw [hΩ_eq]; refine ⟨p1bStep3_mixedChain_mono (by omega) (by omega) (P1.S_clean_mixed k i₁ y hyS), ?_⟩
    rintro ((hObs | hFor) | hGrd)
    · rcases hyS with ((hΔ | hM) | hV) | hF
      · exact disjoint_left.mp S.Δ_obs hΔ hObs
      · exact H5.U_sub_ext k (T6₁.image_sub (S.M_clV_sub_W (Or.inl hM))) hObs
      · exact disjoint_left.mp S.V_seam_cl_obs hV hObs
      · exact H5.U_sub_ext k (T6₁.image_sub (S.F_range_sub hF)) hObs
    · rcases mem_iUnion.mp hFor with ⟨l, hl⟩
      split_ifs at hl with hlk
      · exact hl
      · exact disjoint_left.mp (P1.S_clean_foreign_base k i₁ l (Ne.symm hlk)) hyS hl
    · rcases mem_iUnion.mp hGrd with ⟨⟨l, s⟩, hgs⟩
      exact disjoint_left.mp (P1.S_clean_disj_G7_pos k i₁ l s) hyS
        (p1bStep3_height2Grope_guardSet_subset_carrier _ _ hgs)
  let Z_prot : Set M := O_bdy ∪ U_roomᶜ ∪ K_keep
  have hgtw_sub_T1 : (T6_tw.tower.terminalBoundary t').support ⊆ T6₁.tower.support := by
    rw [ht'_bdy]
    have h1 : (st.surface.outgoingBoundary (o.1.1, .second)).support ⊆ st.interiorSupport :=
      fun _ hx => Or.inl (st.surface.outgoingBoundary_subset_interior (o.1.1, .second) hx)
    have h2 : st.support ⊆ T6₁.tower.support :=
      ((((((s2p2_r6_sub_h5 dec i₁ i₂ i₃ i₄ i₅).trans (s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ i₅)).trans
        (s2p2_h4_sub_h3 dec i₁ i₂ i₃ i₄)).trans (s2p2_h3_sub_h2 dec i₁ i₂ i₃)).trans
        (s2p2_h2_sub_h1 dec i₁ i₂)).trans (s2p2_h1_sub dec i₁))
    exact (h1.trans st.nostrict).trans h2
  have hZprot_disj_R₂ : Disjoint (closure Z_prot) R₂_reg := by
    have hcl : closure Z_prot = closure O_bdy ∪ U_roomᶜ ∪ K_keep := by
      have hKcl : IsClosed K_keep := hKkeep_cpt.isClosed
      simp only [Z_prot, closure_union, hUroom_o.isClosed_compl.closure_eq, hKcl.closure_eq]
    rw [hcl, disjoint_left]; rintro y ((hO | hU) | hK) hR2
    · obtain ⟨_, ⟨x, hxReg, rfl⟩, rfl⟩ := hR2
      exact disjoint_left.mp hObdy_cl_disj hO
        (Or.inr (Or.inl ⟨_, Or.inl (s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)))), rfl⟩))
    · obtain ⟨_, ⟨x, hxReg, rfl⟩, rfl⟩ := hR2
      apply hU
      refine ⟨hTsub_sub_Ω ⟨_, hTsub_supp_eq.symm ▸ Or.inl ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)), rfl⟩, ?_⟩
      rintro ⟨w, hw, hwEq⟩
      have hw' : r_in' ≤ ‖w.1‖ := hw
      by_cases hwlt : ‖w.1‖ < 1
      · exact hCrod_outer_disj_base w.1 (hrin_le_rin'.trans hw') hwlt
          (by rw [discCoreMap4D_eq_core C_rod.disc w, hwEq]
              exact Or.inl ⟨_, Or.inl (s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)))), rfl⟩)
      · obtain ⟨z, hzG, hzEq⟩ := hCrod_bdy_mem w (le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt hwlt))
        have hzx := T6₁.injective (T6₁.base_sub (Or.inl (hgtw_sub_T1 hzG)))
          (T6₁.base_sub (Or.inl (s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1))))))
          (hzEq.symm.trans hwEq)
        exact disjoint_left.mp hgtw_disj_r2 (hzx ▸ hzG) (mem_image_of_mem _ hxReg.1.1)
    · exact disjoint_left.mp hKkeep_disj_R₂ hK hR2
  have hCin_pd_disj_Kkeep : Disjoint (range C_in_pd.disc.core) K_keep := by
    rw [disjoint_union_right]; refine ⟨?_, ?_⟩
    · rw [hCo_pd, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyKr
      have hfix : Φ_pd (Φ_pd y) = Φ_pd y := hΦpd_Z _ (Or.inl (Or.inr hyKr))
      have hyEq : y = Φ_pd y := Φ_pd.injective hfix.symm
      exact disjoint_left.mp hCin_disj_Zrod hyC (hKrestBase_sub_Zrod (hyEq.symm ▸ hyKr))
    · refine hDisj_above_pd.mono_right (image_mono ?_)
      rw [hTsub_eq, p1bStep2_towerAboveRoot]
      have h1 : (h_sub i₂).support = (dec.h₂ i₁ i₂).support := congrArg Tower.support hh_sub_i2
      rw [← h1]; exact (subset_iUnion (fun b₂ => (h_sub b₂).support) i₂).trans subset_union_left
  have hS_disj_Kkeep : Disjoint (range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ closure S.V_seam)
      (K_keep ∪ range b_in.map) := by
    rw [disjoint_left]; intro y hyS hyKb
    rcases hyKb with hyK | hyB
    · rcases hyS with (hΔ | hM) | hV
      · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inl hΔ) (hKkeep_sub_base hyK)
      · rcases hM with ⟨q, rfl⟩
        obtain ⟨u, _, huEq⟩ := S.M_base_loc q (hKkeep_sub_base hyK)
        have hreg : S.F_patch.core u ∈ R₂_reg := by
          rw [(S.z_props u).2]
          exact mem_image_of_mem _ (mem_image_of_mem _ (sub1BC05A_plane_mem_regInt _ (S.z_props u).1.1 (S.z_props u).1.2))
        exact disjoint_left.mp hKkeep_disj_R₂ hyK (huEq ▸ hreg)
      · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inr hV) (hKkeep_sub_base hyK)
    · exact disjoint_left.mp hb_in_disj_Kbdy hyB (Or.inl (Or.inl hyS))
  have hKkeep_disj_Fsub : Disjoint (K_keep ∪ range b_in.map)
      (R₂_reg ∪ (range S.F_patch.framing \ T6₁.Φ '' (dec.r₂ i₁).surface.image)) := by
    rw [disjoint_left]; rintro y (hyK | hyB) (hyR | ⟨hyF, hyNR⟩)
    · exact disjoint_left.mp hKkeep_disj_R₂ hyK hyR
    · exact disjoint_left.mp S.F_disj_other_base hyF ⟨hKkeep_sub_base hyK, hyNR⟩
    · obtain ⟨_, ⟨x, hxReg, rfl⟩, rfl⟩ := hyR
      exact disjoint_left.mp hb_in_disj_Kbdy hyB
        (Or.inr (Or.inl ⟨_, Or.inl (s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)))), rfl⟩))
    · exact disjoint_left.mp hb_in_disj_Kbdy hyB (Or.inl (Or.inr hyF))
  have hCin_r2_empty : {u : ClosedD2 | C_in.disc.core u ∈ T6₁.Φ '' (dec.r₂ i₁).surface.image} = ∅ := by
    ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hm; refine disjoint_left.mp hCin_disj_Zrod (mem_range_self u) ?_
    obtain ⟨y, hyR, hyEq⟩ := hm
    obtain ⟨_, _, hst_i2, _⟩ := s2p2_stage6_int_chain dec T6₁.admissible i₁ i₂ i₃ i₄ i₅
    have hyNSt : y ∉ st.interiorSupport := fun hyS =>
      disjoint_left.mp (ha₂.interior_disjoint i₂) (hst_i2 hyS) (hr2_surf_eq ▸ hyR)
    exact Or.inl ⟨y, Or.inl ⟨s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ (hr2_surf_eq ▸ hyR)), hyNSt⟩, hyEq⟩
  have hPairs_eq : {u : ClosedD2 | C_in_pd.disc.core u ∈ T6₁.Φ '' (dec.r₂ i₁).surface.image} =
      {u : ClosedD2 | u ∈ new_pairs.flatMap fun p => [p.1, p.2]} := by
    rw [hPairs_eq_raw, hCin_r2_empty, empty_union]
  have hPairs_opp : ∀ q ∈ new_pairs, ∃ x₁ x₂ : (dec.r₂ i₁).surface.sites.ambientSurface,
      x₁ ∈ (dec.r₂ i₁).surface.sites.regularInterior ∧
      x₂ ∈ (dec.r₂ i₁).surface.sites.regularInterior ∧
      C_in_pd.disc.core q.1 = T6₁.Φ ((dec.r₂ i₁).surface.parametrization x₁) ∧
      C_in_pd.disc.core q.2 = T6₁.Φ ((dec.r₂ i₁).surface.parametrization x₂) ∧
      p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6₁.Φ (discCoreMap4D C_in_pd.disc) q.2.1 x₂ =
        - p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6₁.Φ (discCoreMap4D C_in_pd.disc) q.1.1 x₁ := by
    intro q hq
    obtain ⟨_, _, _, _, _, _, hx₁, hx₂, h1, h2, hopp⟩ := hPairs_opp_raw q hq
    exact ⟨_, _, hx₁, hx₂, h1, h2, hopp⟩
  obtain ⟨D_out, hDout_open_U, hDout_germ, hDout_gen, hDout_si, hDout_disj_r2, hDout_disj_Kkeep⟩ :=
    sub1BC05A_clear_r2_pairs_in_openRoom T6₁ dec i₁ S C_in_pd hGen_pd hGood_r2_pd
      new_pairs hPairs_nd hPairs_eq hPairs_opp
      hUroom_o hUroom_obs hCin_pd_open_U (subset_union_right.trans subset_union_left) hS_U
      hObdy_o hObdy_sub (subset_union_left.trans subset_union_left)
      (hUroom_obs.symm.subset_compl_right.trans (subset_union_right.trans subset_union_left))
      hZprot_disj_R₂ hKkeep_cpt subset_union_right hCin_pd_disj_Kkeep
      (hb_in_disj_Kbdy.mono_right subset_union_left) hS_disj_Kkeep hKkeep_disj_Fsub
  have hDout_disj_base : Disjoint (range D_out.disc.core) T6₁.baseCarrier :=
    (Disjoint.union_right hDout_disj_Kkeep hDout_disj_r2).mono_right hBase_cov
  have hDout_open_nAout' : ∀ u : ClosedD2, ‖u.1‖ < 1 → D_out.disc.core u ∉ A_out' := fun u hu =>
    (hDout_open_U ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩).2
  have hDout_core_Ω : range D_out.disc.core ⊆ Ω_star := by
    rintro _ ⟨u, rfl⟩
    by_cases hu : ‖u.1‖ < 1
    · exact (hDout_open_U ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩).1
    · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hb_mem : D_out.disc.core u ∈ range b_in.map :=
        ⟨⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩,
          (D_out.disc.agrees_boundary _).symm⟩
      rcases hb_mem with ⟨q, hq⟩
      rw [← hq, ← C_in.disc.agrees_boundary q]
      exact hCrod_Ω (hCin_sub_rod (mem_range_self q.1))
  -- 3. Glue `D_out` into `C_rod` at `r_in'`, transfer angle lift `θ`, and build `SwarmLevel4OutletDisk`!
  have hDout_bal : discSelfInterSignSum P.orient D_out.disc = 0 := by
    rw [hDout_si, hsi_pd, hCin_bal]
  have hCrod_core_Ω : range C_rod.disc.core ⊆ Ω_star := by
    rintro _ ⟨u, rfl⟩
    exact hCrod_Ω ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  obtain ⟨_, C_gl, hCgl_gen, hCgl_bal, hCgl_core_Ω, hCgl_open_own, hCol_gl, hDet_gl, hθgl_cd, hθgl_trig⟩ :=
    cdxS2P2_glue_and_transfer P.orient C_rod C_in D_out hdc_dt hdt0 hdt_rin' hrin'_lt1
      h1Rt hRt_Rc hε_c0 hρt0 hρt1 hAnn_U hVcol_o hΨ_maps hΦinv_cd hCrod_col hCrod_reg hRaw_inj
      hCin_ext (hDout_germ.trans hGerm_pd) hDout_open_nAout' hDout_gen hDout_bal hDout_disj_base
      (fun u hu => hCrod_outer_disj_base u (hrin_le_rin'.trans hu)) hDout_core_Ω hCrod_core_Ω
      θ hCrod_det hθ_cd hθ_trig
  obtain ⟨F, hF_core, _⟩ :=
    l4Disk_outletDisk_of_balanced_angleLift P.orient C_gl (T6_tw.tower.terminalBoundary t')
      T6_tw.Φ (T6_tw.D_o t') (T6_tw.U_mod t')
      (T6_tw.D_diffeo t') (T6_tw.D_germ t') (T6_tw.model_open t') (T6_tw.model_disk t')
      hCgl_gen.dp_open hCgl_gen.transverse hCgl_gen.no_triple hCgl_bal
      hUcol_o hVcol_o hrin'_pos hrin'_lt1 h1Rt hε_c0
      (fun _ hq => hAnn_U ⟨hdc_dt.trans_lt (hdt_rin'.trans hq.1), hq.2.1.trans_le hRt_Rc, hq.2.2⟩)
      hΨ_cd hΨ_bij hΨ_maps hΦinv_cd hΦ_left hΦ_right hCol_gl θ
      hDet_gl hθgl_cd (fun u hlo hhi => (hθgl_trig u hlo hhi).1)
      (fun u hlo hhi => (hθgl_trig u hlo hhi).2)
      hΩ_o hΩ_obs hCgl_core_Ω
  have hF_core_pt (u : ClosedD2) : F.disc.disc.core u = C_gl.disc.core u := by
    rw [← discCoreMap4D_eq_core, hF_core u.1 u.2, discCoreMap4D_eq_core]
  have hF_range : range F.disc.disc.core = range C_gl.disc.core := by
    ext x; simp only [mem_range, hF_core_pt]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hCgl_gen.dp_fin.subset fun q ⟨hne, hEq⟩ => ⟨hne, ?_⟩
    rwa [← hF_core_pt q.1, ← hF_core_pt q.2]
  · intro u hu
    rw [hBase_eq]
    have hcm : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) = discCoreMap4D C_gl.disc u :=
      hF_core u (mem_closedBall_zero_iff.mpr hu.le)
    rw [hcm]; exact hCgl_open_own u hu
  · intro l hlk
    rw [hF_range, disjoint_left]; intro x hx hxFor
    have hxΩ := hCgl_core_Ω hx; rw [hΩ_eq] at hxΩ
    exact hxΩ.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, by simp [hlk, hxFor]⟩)))
  · rw [hF_range]; exact hΩ_obs.mono_left hCgl_core_Ω
  · intro l s
    rw [hF_range, disjoint_left]; intro x hx hxG
    have hxΩ := hCgl_core_Ω hx; rw [hΩ_eq] at hxΩ
    exact hxΩ.2 (Or.inr (mem_iUnion.mpr ⟨⟨l, s⟩, hxG⟩))
  · intro x hx
    rw [hCol_eq]; rw [hF_range] at hx
    have hxΩ := hCgl_core_Ω hx; rw [hΩ_eq] at hxΩ
    exact hxΩ.1


end S2P2Close
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS2P2_pushdown_clear_glue_finalize
