import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_BodyClearOwn4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section
variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-! ### 3. Main Theorem: Unconditional Closure of Named 2nd-Level Sublemma 2B.1 -/

set_option maxHeartbeats 3200000 in
/-- **UNCONDITIONAL CLOSURE OF NAMED 2ND-LEVEL SUBLEMMA 2B.1 (`p1bStep2_sub1_bodyClear_uncond`)**:
Builds a complete generic, balanced (`discSelfInterSignSum = 0`), body-clear, two-sided
collar-matching smooth Level-7 cap `P1BStep2BalancedBodyClearCap D H5 R6 k t` inside a 3-hop
`p1bEps1 ε`-controlled star room for every `(ε, P, OG, D, H5, R6, k, t)`! -/
theorem p1bStep2_sub1_bodyClear_uncond : P1BDirectV2Step2B_Sub1_BodyClear := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 R6 k t
  let E : ∀ j, P1BDirectRerootedSixLevelExtra D H5 j := fun j => (R6 j).extra
  let bc := (E k).T6.tower.terminalBoundary t
  let raw : Euc2 → M := fun u =>
    ((E k).T6.Φ ∘ bc.chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0))
  -- 1. Initial smooth two-sided relative cap `C₀` (with `p1bEtaFill ε` control diameter).
  obtain ⟨b₀, C₀, d₀, R₀, hd₀_pos, hd₀_lt1, hR₀_gt1, hC₀_match, hC₀_reg, hC₀_ctrl, hC₀_obs,
      hC₀_dpo, hC₀_tr, hC₀_dpf⟩ :=
    p1bStep2_initial_relative_smoothCap H5 (E k).T6 t
  -- 2. Local collar inverse chart (giving injectivity & immersion of `raw` near `S¹`).
  obtain ⟨U_col, _, Φ_inv, d_c, R_c, ε_c, hUcol_o, _, hd_c0, hd_c1, hR_c1, hε_c0, hAnn_U,
      hΦcol_cd, hΦcol_bij, _, _, hΦ_left, _⟩ :=
    p1bStep2_rerootedSixLevel_local_collar_chart (E k).T6 t
  let d_s : ℝ := max d₀ d_c
  let R_s : ℝ := min R₀ R_c
  have hds_pos : 0 < d_s := lt_of_lt_of_le hd₀_pos (le_max_left _ _)
  have hds_lt1 : d_s < 1 := max_lt hd₀_lt1 hd_c1
  have hRs_gt1 : 1 < R_s := lt_min hR₀_gt1 hR_c1
  have hRaw_cont_s : ContinuousOn raw {u : Euc2 | d_s < ‖u‖ ∧ ‖u‖ < R_s} :=
    (C₀.disc.contMDiff_extMap.continuous.comp
      (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).continuousOn.congr
      fun u hu => (hC₀_match u ((le_max_left _ _).trans_lt hu.1) (hu.2.trans_le (min_le_left _ _))).symm
  obtain ⟨d_u, R_u, hdu_gt, hdu_lt1, hRu_gt1, hRu_lt, hRaw_Uk, _⟩ :=
    p1bStep2_collar_raw_clean_near_circle (E k) t (H5.U_open k)
      (fun _ ⟨z, hz, hEq⟩ => hEq ▸ (E k).T6.image_sub
        ⟨z, (E k).T6.base_sub (Or.inl ((E k).T6.tower.outlet_subset t hz)), rfl⟩)
      hds_lt1 hRs_gt1 hRaw_cont_s
  have hRaw_inj : InjOn raw {u : Euc2 | d_u < ‖u‖ ∧ ‖u‖ < R_u} := by
    intro u hu v hv hEq
    have huU : euc2ProdToEuc4 (u, 0) ∈ U_col := hAnn_U ⟨by simpa using (by linarith [le_max_right d₀ d_c, hu.1] : d_c < ‖u‖),
      by simpa using (by linarith [min_le_right R₀ R_c, hu.2] : ‖u‖ < R_c), by simpa using hε_c0⟩
    have hvU : euc2ProdToEuc4 (v, 0) ∈ U_col := hAnn_U ⟨by simpa using (by linarith [le_max_right d₀ d_c, hv.1] : d_c < ‖v‖),
      by simpa using (by linarith [min_le_right R₀ R_c, hv.2] : ‖v‖ < R_c), by simpa using hε_c0⟩
    have h4 : euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (v, 0) := by
      rw [← hΦ_left _ huU, ← hΦ_left _ hvU]
      exact congrArg Φ_inv hEq
    simpa using congrArg (fun z => (euc4ToEuc2Prod z).1) h4
  have hRaw_imm : ∀ u : Euc2, d_u < ‖u‖ → ‖u‖ < R_u → IsManifoldImmersionAt 2 4 raw u := by
    intro u hu1 hu2
    have huU : euc2ProdToEuc4 (u, 0) ∈ U_col := hAnn_U ⟨by simpa using (by linarith [le_max_right d₀ d_c] : d_c < ‖u‖),
      by simpa using (by linarith [min_le_right R₀ R_c] : ‖u‖ < R_c), by simpa using hε_c0⟩
    have hdF : DifferentiableAt ℝ (chartAt Euc4 (raw u) ∘
        ((E k).T6.Φ ∘ bc.chart ∘ complexTwoToEuc4CLE_A8.symm)) (euc2ProdToEuc4 (u, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ (hΦcol_cd.contMDiffAt (hUcol_o.mem_nhds huU)))).differentiableAt (by simp)
    let incl : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ Euc2).prod 0)
    have hch : fderiv ℝ (chartAt Euc4 (raw u) ∘ raw) u =
        (fderiv ℝ (chartAt Euc4 (raw u) ∘ ((E k).T6.Φ ∘ bc.chart ∘ complexTwoToEuc4CLE_A8.symm))
          (euc2ProdToEuc4 (u, 0))).comp incl :=
      (hdF.hasFDerivAt.comp u incl.hasFDerivAt).fderiv
    unfold IsManifoldImmersionAt; rw [hch]
    exact (hΦcol_bij _ huU).1.comp fun a b hab => by
      have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hab
      simpa [incl, euc2ProdToEuc4CLM] using h1
  -- 3. Open 3-hop `p1bEps1 ε` star room `W_all` + finite hitting set `F_fin`.
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK0_cpt : IsCompact (range C₀.disc.framing) := isCompact_range C₀.disc.framing.continuous
  obtain ⟨W₀, hW₀_o, hK0_W₀, hW₀_ctrl⟩ :=
    p1bStep2_exists_open_hasControlDiameter_of_compact P.continuous_r hK0_cpt hC₀_ctrl
  obtain ⟨W_init, hWinit_o, hK0_Winit, hclW_sub, hclW_cpt⟩ :=
    p1bStep2_exists_open_compactClosure_of_compact hK0_cpt hW₀_o hK0_W₀
  have hF_fin_set : {l : OG.κ | ((H5.U l ∪ D.N₀ l) ∩ closure W_init).Nonempty}.Finite :=
    p1bStep2_finite_hits_of_compact D H5 hclW_cpt
  let F_fin : Finset OG.κ := hF_fin_set.toFinset
  have hk_mem_F : k ∈ F_fin := by
    rw [hF_fin_set.mem_toFinset]
    let z0 : BoundaryS1 := basePointS1
    have hz1 : ‖z0.1‖ = 1 := mem_sphere_zero_iff_norm.mp z0.2
    refine ⟨raw z0.1, Or.inl (hRaw_Uk z0.1 (by linarith) (by linarith)), subset_closure (hK0_Winit ?_)⟩
    have heq : C₀.disc.core (boundaryS1ToD2 z0) = raw z0.1 := by
      rw [← discCoreMap4D_eq_core]; exact hC₀_match z0.1 (by linarith) (by linarith)
    exact heq ▸ p1bStep2_core_sub_framing C₀ ⟨boundaryS1ToD2 z0, rfl⟩
  let W_all : Set M :=
    (W_init ∪ ⋃ l ∈ F_fin, (H5.U l ∪ interior (D.N₀ l))) \ OG.obstacleWExt
  have hWall_o : IsOpen W_all :=
    (hWinit_o.union (isOpen_biUnion fun l _ => (H5.U_open l).union isOpen_interior)).sdiff
      OG.isClosed_obstacleWExt
  have hWall_ctrl : HasControlDiameter r (p1bEps1 ε) W_all :=
    p1bStep2_three_hop_eps1_of_star D H5 E (A := closure W_init) (hW₀_ctrl.mono hclW_sub)
      (F := (F_fin : Set OG.κ)) (fun l hl => hF_fin_set.mem_toFinset.mp hl)
      (sdiff_subset.trans (union_subset_union subset_closure
        (iUnion₂_mono fun _ _ => union_subset_union Subset.rfl interior_subset)))
  have hWall_obs : Disjoint W_all OG.obstacleWExt := disjoint_sdiff_self_left
  have hU_Wall (l : OG.κ) (hl : l ∈ F_fin) : H5.U l ⊆ W_all := fun x hx =>
    ⟨Or.inr (mem_iUnion₂.mpr ⟨l, hl, Or.inl hx⟩), H5.U_sub_ext l hx⟩
  have hDual_Wall (l : OG.κ) (hl : l ∈ F_fin) : range (D.Q.dual l).framing ⊆ W_all := fun x hx =>
    ⟨Or.inr (mem_iUnion₂.mpr ⟨l, hl, Or.inr (D.Q.dual_sub l hx)⟩),
      fun ho => disjoint_left.mp (D.Q.dual l).disjoint_K hx ho⟩
  -- 4. Eliminate self-triple points of `C₀`.
  obtain ⟨b₁, C₁, d₁, hd₁_gt, hd₁_lt1, hC₁_sub, hC₁_match, hC₁_reg, hGen₁⟩ :=
    p1bStep2_eliminate_triples_rel_collar P.orient C₀ hdu_lt1 hRu_gt1
      (fun u hu1 hu2 => hC₀_match u (by linarith [le_max_left d₀ d_c]) (by linarith [min_le_left R₀ R_c]))
      (fun u hu1 hu2 => hC₀_reg u (by linarith [le_max_left d₀ d_c]) (by linarith [min_le_left R₀ R_c]))
      hC₀_dpo hC₀_tr hC₀_dpf
  have hC₁_Wall : range C₁.disc.framing ⊆ W_all := fun x hx =>
    ⟨Or.inl (hK0_Winit (hC₁_sub hx)), fun ho => disjoint_left.mp hC₀_obs (hC₁_sub hx) ho⟩
  have hC₁_offOut : ∀ m, m ∉ F_fin → Disjoint (range C₁.disc.framing) (E m).T6.baseCarrier := by
    intro m hm; rw [disjoint_left]; intro x hx hxm
    apply hm; rw [hF_fin_set.mem_toFinset]
    refine ⟨x, ?_, subset_closure (hK0_Winit (hC₁_sub hx))⟩
    rcases hxm with hΦ | hcol
    · exact Or.inl ((E m).T6.image_sub (image_mono (E m).T6.base_sub hΦ))
    · exact Or.inr (D.hGW_sub m (Or.inl (Or.inl ((E m).T6.collar_sub_stage1 hcol))))
  -- 5. Clear all foreign indices `l ∈ F_fin.erase k` by `Finset.induction_on`.
  have hClearFor : ∀ S : Finset OG.κ, S ⊆ F_fin.erase k →
      ∃ (bS : FramedDiskBoundary M OG.obstacleWExt) (CS : SmoothCap4D bS) (dS RS : ℝ),
        d₁ ≤ dS ∧ dS < 1 ∧ 1 < RS ∧ RS ≤ R_u ∧
        range CS.disc.framing ⊆ W_all ∧
        (∀ m, m ∈ (S : Set OG.κ) ∪ (F_fin : Set OG.κ)ᶜ →
          Disjoint (range CS.disc.framing) (E m).T6.baseCarrier) ∧
        (∀ u : Euc2, dS < ‖u‖ → ‖u‖ < RS → CS.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u) ∧
        (∀ u : Euc2, dS < ‖u‖ → ‖u‖ < RS →
          Function.Bijective (fderiv ℝ (chartAt Euc4 (CS.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
            CS.disc.extMap) (euc2ProdToEuc4 (u, 0)))) ∧
        P1BStep2GenericCap P.orient CS := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨b₁, C₁, d₁, R_u, le_rfl, hd₁_lt1, hRu_gt1, le_rfl, hC₁_Wall,
        fun m hm => hC₁_offOut m (hm.resolve_left (by simp)), hC₁_match, hC₁_reg, hGen₁⟩
    | @insert l S hlS ih =>
      intro hSub
      obtain ⟨bS, CS, dS, RS, hdS_ge, hdS_lt1, hRS_gt1, hRS_le, hCS_Wall, hCS_prev,
          hCS_match, hCS_reg, hGenS⟩ :=
        ih (fun x hx => hSub (Finset.mem_insert_of_mem hx))
      have hl_er := hSub (Finset.mem_insert_self l S)
      have hlk : l ≠ k := (Finset.mem_erase.mp hl_er).1
      have hlF : l ∈ F_fin := (Finset.mem_erase.mp hl_er).2
      have hl_not : l ∉ (S : Set OG.κ) ∪ (F_fin : Set OG.κ)ᶜ :=
        fun h => h.elim (fun hs => hlS hs) (fun hnf => hnf hlF)
      obtain ⟨b', C', d', R', hd'_gt, hd'_lt1, hR'_gt1, hR'_lt, hC'_Wall, hC'_l, hC'_prev,
          hC'_match, hC'_reg, hGen'⟩ :=
        p1bStep2_clear_single_foreign_base R6 k t hlk hWall_o hWall_ctrl hWall_obs
          (hU_Wall l hlF) (hDual_Wall l hlF) hl_not CS hCS_Wall hCS_prev
          (by linarith) hdS_lt1 hRS_gt1 hCS_match hCS_reg
          (fun u hu1 hu2 => hRaw_imm u (by linarith) (hu2.trans_le hRS_le))
          (hRaw_inj.mono (show {u : Euc2 | dS < ‖u‖ ∧ ‖u‖ < RS} ⊆ {u : Euc2 | d_u < ‖u‖ ∧ ‖u‖ < R_u} from
            fun _ hu => ⟨by linarith [hu.1], hu.2.trans_le hRS_le⟩))
          (fun u hu1 hu2 => hRaw_Uk u (by linarith) (hu2.trans_le hRS_le)) hGenS
      refine ⟨b', C', d', R', hdS_ge.trans hd'_gt.le, hd'_lt1, hR'_gt1, hR'_lt.le.trans hRS_le,
        hC'_Wall, fun m hm => ?_, hC'_match, hC'_reg, hGen'⟩
      rcases hm with hms | hmnf
      · rcases Finset.mem_insert.mp hms with rfl | hmS
        · exact hC'_l
        · exact hC'_prev m (Or.inl hmS)
      · exact hC'_prev m (Or.inr hmnf)
  obtain ⟨b_for, C_for, d_for, R_for, hdfor_ge, hdfor_lt1, hRfor_gt1, hRfor_le,
      hCfor_Wall, hCfor_prev, hCfor_match, hCfor_reg, hGen_for⟩ :=
    hClearFor (F_fin.erase k) Subset.rfl
  have hCfor_foreign : ∀ l, l ≠ k → Disjoint (range C_for.disc.framing) (E l).T6.baseCarrier := by
    intro l hlk
    by_cases hlF : l ∈ F_fin
    · exact hCfor_prev l (Or.inl (Finset.mem_erase.mpr ⟨hlk, hlF⟩))
    · exact hCfor_prev l (Or.inr hlF)
  -- 6. Shrink `W_all` to `Ω_star` removing all foreign `baseCarrier l` (`l ≠ k`), still open & containing `H5.U k ∪ dual k`.
  let K_for : Set M := ⋃ l : OG.κ, if l ≠ k then (E l).T6.baseCarrier else ∅
  have hKfor_cl : IsClosed K_for :=
    ((p1bStep2_baseCarrier_locallyFinite D H5 E).subset fun l => by split_ifs <;> simp).isClosed_iUnion
      fun l => by split_ifs; exact (E l).T6.isCompact_baseCarrier.isClosed; exact isClosed_empty
  let Ω_star : Set M := W_all \ K_for
  have hΩ_o : IsOpen Ω_star := hWall_o.sdiff hKfor_cl
  have hΩ_ctrl : HasControlDiameter r (p1bEps1 ε) Ω_star := hWall_ctrl.mono sdiff_subset
  have hΩ_obs : Disjoint Ω_star OG.obstacleWExt := hWall_obs.mono_left sdiff_subset
  have hΩ_for : ∀ l, l ≠ k → Disjoint Ω_star (E l).T6.baseCarrier := fun l hlk =>
    disjoint_left.mpr fun _ hΩ hl => hΩ.2 (mem_iUnion.mpr ⟨l, by simpa [hlk] using hl⟩)
  have hUk_Ω : H5.U k ⊆ Ω_star := fun x hx =>
    ⟨hU_Wall k hk_mem_F hx, fun hf => by
      obtain ⟨l, hl⟩ := mem_iUnion.mp hf; split_ifs at hl with hlk
      · exact disjoint_left.mp (p1bStep2_U_disj_foreign_baseCarrier R6 hlk.symm) hx hl
      · exact hl⟩
  have hDualk_Ω : range (D.Q.dual k).framing ⊆ Ω_star := fun x hx =>
    ⟨hDual_Wall k hk_mem_F hx, fun hf => by
      obtain ⟨l, hl⟩ := mem_iUnion.mp hf; split_ifs at hl with hlk
      · exact disjoint_left.mp ((E l).dual_foreign_clear k hlk.symm) hx hl
      · exact hl⟩
  have hCfor_Ω : range C_for.disc.framing ⊆ Ω_star := fun x hx =>
    ⟨hCfor_Wall hx, fun hf => by
      obtain ⟨l, hl⟩ := mem_iUnion.mp hf; split_ifs at hl with hlk
      · exact disjoint_left.mp (hCfor_foreign l hlk) hx hl
      · exact hl⟩
  -- 7. Clear OWN body `(E k).T6.baseCarrier` off `OpenD2`.
  obtain ⟨b_own, C_own, d_own, R_own, hdown_gt, hdown_lt1, hRown_gt1, hRown_lt,
      hCown_Ω, hCown_offOwn, hCown_match, hCown_reg, hGen_own⟩ :=
    p1bStep2_clear_own_base R6 k t hΩ_o hΩ_ctrl hΩ_obs hUk_Ω hDualk_Ω C_for hCfor_Ω
      (by linarith) hdfor_lt1 hRfor_gt1 hCfor_match hCfor_reg
      (fun u hu1 hu2 => hRaw_imm u (by linarith) (hu2.trans_le hRfor_le))
      (hRaw_inj.mono (show {u : Euc2 | d_for < ‖u‖ ∧ ‖u‖ < R_for} ⊆ {u : Euc2 | d_u < ‖u‖ ∧ ‖u‖ < R_u} from
        fun _ hu => ⟨by linarith [hu.1], hu.2.trans_le hRfor_le⟩)) hGen_for
  -- 8. Balance `discSelfInterSignSum` to `0` via local interior kinks strictly inside `ball 0 d_own`.
  have hFree : ∃ u : Euc2, ‖u‖ < d_own ∧ discCoreMap4D C_own.disc u ∉ (E k).T6.baseCarrier :=
    ⟨0, by rw [norm_zero]; linarith, hCown_offOwn 0 (by rw [norm_zero]; exact zero_lt_one)⟩
  obtain ⟨u₀, ρ, ε_w, b_bal, C_bal, hρ_pos, hu₀ρ_lt, hεw_pos, hOut, hIn, hCbal_Ω,
      hCbal_dpo, hCbal_tr, hCbal_nt, hCbal_bal, hTw⟩ :=
    l4Disk_balance_selfInter_by_kinks P.orient OG.isClosed_obstacleWExt C_own
      hGen_own.dp_open hGen_own.transverse hGen_own.no_triple
      hΩ_o hΩ_obs ((p1bStep2_core_sub_framing C_own).trans hCown_Ω)
      (E k).T6.isCompact_baseCarrier.isClosed (by linarith) hdown_lt1 hFree
  have hCbal_dpf : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_bal.disc.core p.1 = C_bal.disc.core p.2}.Finite := by
    have hfin := finite_orderedDPSet4D P.orient C_bal.disc.contMDiff_extMap
      (fun u hu => C_bal.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hCbal_tr
    have hinj : Injective (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) :=
      fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    refine hfin.preimage hinj.injOn |>.subset fun p ⟨hne, hEq⟩ =>
      ⟨p.1.2, p.2.2, fun h => hne (Subtype.ext h),
        by change discCoreMap4D C_bal.disc p.1.1 = discCoreMap4D C_bal.disc p.2.1
           rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq⟩
  have hCbal_match : ∀ u : Euc2, d_own < ‖u‖ → ‖u‖ < R_own →
      C_bal.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u := by
    intro u hu1 hu2
    have h1 := hTw (complexToEuc2CLE_A8.symm u) 0
      (by rw [complexToEuc2CLE_A8_symm_norm]; exact hu1.le) (by simpa using hεw_pos)
    simp only [mul_zero, complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8.apply_symm_apply, map_zero] at h1
    exact h1.trans (hCown_match u hu1 hu2)
  have hCbal_reg : ∀ u : Euc2, d_own < ‖u‖ → ‖u‖ < R_own →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C_bal.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_bal.disc.extMap)
          (euc2ProdToEuc4 (u, 0))) := by
    intro u hu1 hu2
    let N : ℤ := 2 * (frameOrientSign4D P.orient C_own.disc.extMap *
      (-discSelfInterSignSum P.orient C_own.disc))
    let z₀ : ℂ := complexToEuc2CLE_A8.symm u₀
    let zu : ℂ := complexToEuc2CLE_A8.symm u
    let rot : ℂ → ℂ := fun z => (OAIBridge.circlePow N (radialDirection (z - z₀))).val
    let Ψ_c : complexTwoSpace → complexTwoSpace := fun p => (p.1, rot p.1 * p.2)
    let Ψ : Euc4 → Euc4 := complexTwoToEuc4CLE_A8 ∘ Ψ_c ∘ complexTwoToEuc4CLE_A8.symm
    have hzu_ne : zu - z₀ ≠ 0 := by
      intro h0
      have h1 : ‖zu‖ = ‖z₀‖ := congrArg norm (sub_eq_zero.mp h0)
      rw [complexToEuc2CLE_A8_symm_norm, complexToEuc2CLE_A8_symm_norm] at h1
      linarith
    have hd_rot : DifferentiableAt ℝ rot zu := by
      let g : ℂ → ℂ := fun z => (‖z - z₀‖⁻¹ • (z - z₀)) ^ N
      have hev_g : rot =ᶠ[𝓝 zu] g := Filter.eventually_of_mem
        ((isOpen_ne (x := z₀)).mem_nhds (sub_ne_zero.mp hzu_ne)) fun z hz => by
          have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
          have hr : (radialDirection (z - z₀)).val = ‖z - z₀‖⁻¹ • (z - z₀) := by
            have hs := scale_radialDirection (z - z₀)
            have hn : ‖z - z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hne
            calc (radialDirection (z - z₀)).val
                = (‖z - z₀‖⁻¹ * ‖z - z₀‖) • (radialDirection (z - z₀)).val := by
                    rw [inv_mul_cancel₀ hn, one_smul]
              _ = ‖z - z₀‖⁻¹ • (z - z₀) := by rw [mul_smul, hs]
          change (radialDirection (z - z₀)).val ^ N = (‖z - z₀‖⁻¹ • (z - z₀)) ^ N
          rw [hr]
      have hsub_d : DifferentiableAt ℝ (fun z : ℂ => z - z₀) zu :=
        differentiableAt_id.sub (differentiableAt_const z₀)
      have hunit_d : DifferentiableAt ℝ (fun z : ℂ => ‖z - z₀‖⁻¹ • (z - z₀)) zu :=
        ((hsub_d.norm ℝ hzu_ne).inv (norm_ne_zero_iff.mpr hzu_ne)).smul hsub_d
      have hunit_ne : ‖zu - z₀‖⁻¹ • (zu - z₀) ≠ 0 :=
        smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hzu_ne)) hzu_ne
      have hg_d : ∀ M : ℤ, DifferentiableAt ℝ (fun z : ℂ => (‖z - z₀‖⁻¹ • (z - z₀)) ^ M) zu := by
        intro M; cases M with
        | ofNat n => exact hunit_d.pow n
        | negSucc n =>
          have h := (hunit_d.pow (n + 1)).inv (pow_ne_zero (n + 1) hunit_ne)
          exact h
      exact (hg_d N).congr_of_eventuallyEq hev_g
    have hΨc_d : HasFDerivAt Ψ_c
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
          ((rot zu • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) (zu, 0) := by
      have h1 : HasFDerivAt (fun p : complexTwoSpace => p.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) (zu, 0) :=
        (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
      have hrot_hd := hd_rot.hasFDerivAt.comp (zu, 0) (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
      have hmul := hrot_hd.mul (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
      refine h1.prodMk ?_
      have heqL : rot zu • ContinuousLinearMap.snd ℝ ℂ ℂ +
          (0 : ℂ) • ((fderiv ℝ rot zu).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) =
          (rot zu • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) :=
        ContinuousLinearMap.ext fun p => by simp
      exact heqL ▸ hmul
    have hrot_ne : rot zu ≠ 0 := by
      have hnorm : ‖rot zu‖ = 1 := unitSphere.unit _
      intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hL_bij : Function.Bijective
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
          ((rot zu • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) := by
      refine ⟨fun a b hab => Prod.ext (by simpa using congrArg Prod.fst hab)
        (mul_left_cancel₀ hrot_ne (by simpa using congrArg Prod.snd hab)),
        fun y => ⟨(y.1, (rot zu)⁻¹ * y.2), Prod.ext rfl (by simp [mul_inv_cancel_left₀ hrot_ne])⟩⟩
    have hO_tw : IsOpen {z : Euc4 | d_own < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < ε_w} :=
      (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
        (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
    have hev : C_bal.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] (C_own.disc.extMap ∘ Ψ) := by
      refine Filter.eventually_of_mem (hO_tw.mem_nhds ⟨by simpa using hu1, by simpa using hεw_pos⟩) fun q hq => ?_
      have hq_eq : q = complexTwoToEuc4CLE_A8 (complexTwoToEuc4CLE_A8.symm q) :=
        (complexTwoToEuc4CLE_A8.apply_symm_apply q).symm
      rw [hq_eq]
      exact hTw (complexTwoToEuc4CLE_A8.symm q).1 (complexTwoToEuc4CLE_A8.symm q).2
        (by simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hq.1.le)
        (by simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hq.2)
    have hΨ0 : Ψ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      simp [Ψ, Ψ_c, complexTwoToEuc4CLE_A8_symm_apply, complexTwoToEuc4CLE_A8_apply]
    have he' : chartAt Euc4 (C_bal.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_bal.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))]
        (chartAt Euc4 (C_own.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_own.disc.extMap) ∘ Ψ := by
      have h0 := hev.eq_of_nhds; dsimp [Function.comp] at h0; rw [hΨ0] at h0
      rw [h0]; exact hev.fun_comp _
    have hd_own : DifferentiableAt ℝ (chartAt Euc4 (C_own.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
        C_own.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ C_own.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hΨ_d : HasFDerivAt Ψ
        (complexTwoToEuc4CLE_A8.toContinuousLinearMap.comp
          (((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
            ((rot zu • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).comp
            complexTwoToEuc4CLE_A8.symm.toContinuousLinearMap))
        (euc2ProdToEuc4 (u, 0)) := by
      have hsymm : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) = (zu, 0) := by
        simp [zu, complexTwoToEuc4CLE_A8_symm_apply]
      exact complexTwoToEuc4CLE_A8.hasFDerivAt.comp _
        ((hsymm ▸ hΨc_d).comp _ complexTwoToEuc4CLE_A8.symm.hasFDerivAt)
    have hd_own' : HasFDerivAt (chartAt Euc4 (C_own.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
        C_own.disc.extMap)
        (fderiv ℝ (chartAt Euc4 (C_own.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_own.disc.extMap)
          (euc2ProdToEuc4 (u, 0))) (Ψ (euc2ProdToEuc4 (u, 0))) := by
      rw [hΨ0]; exact hd_own.hasFDerivAt
    have hcomp := hd_own'.comp (euc2ProdToEuc4 (u, 0)) hΨ_d
    rw [he'.fderiv_eq, hcomp.fderiv]
    exact (hCown_reg u hu1 hu2).comp
      (complexTwoToEuc4CLE_A8.bijective.comp (hL_bij.comp complexTwoToEuc4CLE_A8.symm.bijective))
  exact ⟨{
    b := b_bal
    C := C_bal
    Ω_star := Ω_star
    Ω_open := hΩ_o
    Ω_ctrl := hΩ_ctrl
    Ω_disj_obs := hΩ_obs
    Ω_disj_foreign := hΩ_for
    U_sub_Ω := hUk_Ω
    dual_sub_Ω := hDualk_Ω
    framing_sub_Ω := hCbal_Ω
    d := d_own
    R := R_own
    hd_pos := by linarith
    hd_lt1 := hdown_lt1
    hR_gt1 := hRown_gt1
    collar_match := hCbal_match
    collar_reg := hCbal_reg
    generic := ⟨hCbal_dpo, hCbal_tr, hCbal_nt, hCbal_dpf⟩
    balanced := hCbal_bal
    open_core_disj_own := fun u hu1 => by
      by_cases hlt : ‖u - u₀‖ < ρ
      · exact (hIn u (mem_closedBall_zero_iff.mpr hu1.le) hlt).2
      · rw [hOut u (mem_closedBall_zero_iff.mpr hu1.le) (le_of_not_gt hlt)]
        exact hCown_offOwn u hu1 }⟩

end

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_clear_single_foreign_base
#print axioms Poincare4DModern.Core.p1bStep2_clear_own_base
#print axioms Poincare4DModern.Core.p1bStep2_sub1_bodyClear_uncond

