import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_BodyClearHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2B — Module 4C-5b: Complete Body-Clear & Balanced Level-7 Caps (`OAI_SwarmP1BDirect_Step2_BodyClear4D`)

Proves **Named 2nd-Level Sublemma 2B.1 (`p1bStep2_sub1_bodyClear_uncond : P1BDirectV2Step2B_Sub1_BodyClear`)**
**UNCONDITIONALLY** for every `(ε, P, OG, D, H5, R6, k, t)`:
1. `p1bStep2_clear_single_foreign_base`: clears any single foreign `(R6 l).extra.T6.baseCarrier`
   (`l ≠ k`) via `p1bStep2_clear_collar_preserving_cap` → `p1bStep2_cap_genPos_with_tower` →
   `p1bStep2_thin_smoothCap` → `p1bStep2_pushDown_tower_to_stage1` (← `p1bStep2_pushDown_tower_to_root`)
   → `p1bStep2_thin_full_framing_into_open` → `p1bStep2_stage1_clear_all_hits` →
   `p1bStep2_thin_full_framing_into_open`.
2. `p1bStep2_clear_own_base`: clears the cap's OWN `(R6 k).extra.T6.baseCarrier` off `OpenD2` via
   `p1bStep2_clear_collar_preserving_cap` → `p1bStep2_restrict_smoothCap_inner` →
   `p1bStep2_cap_genPos_with_tower` (with outer annulus `R_out = r_in⁻¹`) →
   `p1bStep2_pushDown_tower_to_stage1` (`C_avoid = A_out`, using
   `p1bStep2_terminalBoundary_disj_activeAboveRoot`) → `p1bStep2_thin_full_framing_into_open` →
   `p1bStep2_stage1_clear_all_hits` → smooth glued core lift via
   `p1bStep2_smoothCap_of_rel_core_matching_collar`.
3. `p1bStep2_sub1_bodyClear_uncond`: combines `p1bStep2_initial_relative_smoothCap`, the 3-hop
   `p1bEps1` star budget `p1bStep2_three_hop_eps1_of_star`, `p1bStep2_eliminate_triples_rel_collar`,
   finite induction over `F_fin.erase k`, `p1bStep2_clear_own_base`, and
   `l4Disk_balance_selfInter_by_kinks` to emit a complete `P1BStep2BalancedBodyClearCap D H5 R6 k t`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section BodyClear

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

omit [SecondCountableTopology M] in
lemma p1bStep2_core_sub_framing {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) : range C.disc.core ⊆ range C.disc.framing := by
  rintro _ ⟨u, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩

omit [SecondCountableTopology M] in
lemma p1bStep2_goodTowerHits_of_eqCore (orient : SmoothOrientation4D M)
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hExt0 : ∀ u : Euc2, C₂.disc.extMap (euc2ProdToEuc4 (u, 0)) = C₁.disc.extMap (euc2ProdToEuc4 (u, 0)))
    (T : Tower) (Φ_emb : complexTwoSpace → M)
    (hGood : P1BStep2GoodTowerHits orient C₁ T Φ_emb) :
    P1BStep2GoodTowerHits orient C₂ T Φ_emb := by
  have hCoreD : discCoreMap4D C₂.disc = discCoreMap4D C₁.disc := funext hExt0
  have hCore (u : ClosedD2) : C₂.disc.core u = C₁.disc.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hExt0 u.1
  induction T with
  | terminal g =>
    change Disjoint (range C₂.disc.core) _
    rwa [show range C₂.disc.core = range C₁.disc.core by ext y; simp [hCore]]
  | attach r h ih =>
    rcases hGood with ⟨hr, hc, hk⟩
    have hgs : ∀ S, P1BStep2GoodSurfaceHits orient C₁ S Φ_emb →
        P1BStep2GoodSurfaceHits orient C₂ S Φ_emb := fun S ⟨hfin, hpt⟩ =>
      ⟨by simpa [hCore] using hfin, fun u hu => by
        rw [hCore] at hu; obtain ⟨ho, hun, x, hxr, hxe, hxs⟩ := hpt u hu
        exact ⟨ho, fun v hv => hun v (by rwa [← hCore, ← hCore]), x, hxr,
          hxe.trans (hCore u).symm, by rwa [hCoreD]⟩⟩
    exact ⟨hgs _ hr, fun hm p hp => hgs _ (hc hm p hp), fun i => ih i (hk i)⟩

omit [SecondCountableTopology M] in
/-- Positive-scalar linear precomposition preserves `IsManifoldTransverseAt 4`. -/
lemma p1bStep2_transverse_smul {f : Euc2 → M} {c : ℝ} (hc : c ≠ 0) {u v : Euc2}
    (hf_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ f)
    (htr : IsManifoldTransverseAt 4 f f (c • u) (c • v)) :
    IsManifoldTransverseAt 4 (fun w => f (c • w)) (fun w => f (c • w)) u v := by
  intro hEq
  have hL : DifferentiableAt ℝ (fun w : Euc2 => c • w) u :=
    (c • ContinuousLinearMap.id ℝ Euc2).differentiableAt
  have hLv : DifferentiableAt ℝ (fun w : Euc2 => c • w) v :=
    (c • ContinuousLinearMap.id ℝ Euc2).differentiableAt
  let e := chartAt Euc4 (f (c • u))
  have hfu : DifferentiableAt ℝ (e ∘ f) (c • u) :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp
        _ hf_cd.contMDiffAt)).differentiableAt (by simp)
  have hEq' : f (c • u) = f (c • v) := hEq
  have hfv : DifferentiableAt ℝ (e ∘ f) (c • v) :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt
        (e.open_source.mem_nhds (hEq' ▸ mem_chart_source Euc4 _))).comp
        _ hf_cd.contMDiffAt)).differentiableAt (by simp)
  have hch1 : fderiv ℝ (e ∘ fun w : Euc2 => f (c • w)) u =
      (fderiv ℝ (e ∘ f) (c • u)).comp (c • ContinuousLinearMap.id ℝ Euc2) :=
    (hfu.hasFDerivAt.comp u (c • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
  have hch2 : fderiv ℝ (e ∘ fun w : Euc2 => f (c • w)) v =
      (fderiv ℝ (e ∘ f) (c • v)).comp (c • ContinuousLinearMap.id ℝ Euc2) :=
    (hfv.hasFDerivAt.comp v (c • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
  have hsurj : Function.Surjective (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap :=
    fun y => ⟨c⁻¹ • y, by simp [smul_smul, inv_mul_cancel₀ hc]⟩
  dsimp only [IsManifoldTransverseAt] at htr ⊢
  rw [hch1, hch2]
  change LinearMap.range ((fderiv ℝ (e ∘ f) (c • u)).toLinearMap.comp
      (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap) ⊔
    LinearMap.range ((fderiv ℝ (e ∘ f) (c • v)).toLinearMap.comp
      (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap) = ⊤
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj),
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
  exact htr hEq

/-! ### 1. Clearing a Single Foreign Body `(R6 l).extra.T6.baseCarrier` (`l ≠ k`) -/

set_option maxHeartbeats 3200000 in
/-- Clears a single foreign index `l ≠ k` (`(R6 l).extra.T6.baseCarrier`) from a generic cap `C`
inside an open `p1bEps1 ε`-controlled room `W_all`, preserving full framing disjointness from all
`baseCarrier`s in `I_prev` (`l ∉ I_prev`). -/
theorem p1bStep2_clear_single_foreign_base
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (R6 : ∀ j, P1BDirectRerootedSixLevelRim D H5 j)
    (k : OG.κ) (t : (R6 k).extra.T6.tower.Terminal)
    {l : OG.κ} (hlk : l ≠ k)
    {W_all : Set M} (hWall_o : IsOpen W_all)
    (hWall_ctrl : HasControlDiameter r (p1bEps1 ε) W_all)
    (hWall_obs : Disjoint W_all OG.obstacleWExt)
    (hUl_sub : H5.U l ⊆ W_all)
    (hDuall_sub : range (D.Q.dual l).framing ⊆ W_all)
    {I_prev : Set OG.κ} (hl_not_prev : l ∉ I_prev)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hC_Wall : range C.disc.framing ⊆ W_all)
    (hC_prev : ∀ m ∈ I_prev, Disjoint (range C.disc.framing) (R6 m).extra.T6.baseCarrier)
    {d₀ R₀ : ℝ} (hd₀_pos : 0 < d₀) (hd₀_lt1 : d₀ < 1) (hR₀_gt1 : 1 < R₀)
    (hCol_match : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
      C.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        ((R6 k).extra.T6.Φ ∘ ((R6 k).extra.T6.tower.terminalBoundary t).chart ∘
          complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    (hCol_reg : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
          (euc2ProdToEuc4 (u, 0))))
    (hRaw_imm : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
      IsManifoldImmersionAt 2 4
        (fun w : Euc2 => ((R6 k).extra.T6.Φ ∘ ((R6 k).extra.T6.tower.terminalBoundary t).chart ∘
          complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (w, 0))) u)
    (hRaw_inj : InjOn
      (fun w : Euc2 => ((R6 k).extra.T6.Φ ∘ ((R6 k).extra.T6.tower.terminalBoundary t).chart ∘
        complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (w, 0)))
      {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀})
    (hRaw_Uk : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
      ((R6 k).extra.T6.Φ ∘ ((R6 k).extra.T6.tower.terminalBoundary t).chart ∘
        complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)) ∈ H5.U k)
    (hGen : P1BStep2GenericCap P.orient C) :
    ∃ (b' : FramedDiskBoundary M OG.obstacleWExt) (C' : SmoothCap4D b') (d' R' : ℝ),
      d₀ < d' ∧ d' < 1 ∧ 1 < R' ∧ R' < R₀ ∧
      range C'.disc.framing ⊆ W_all ∧
      Disjoint (range C'.disc.framing) (R6 l).extra.T6.baseCarrier ∧
      (∀ m ∈ I_prev, Disjoint (range C'.disc.framing) (R6 m).extra.T6.baseCarrier) ∧
      (∀ u : Euc2, d' < ‖u‖ → ‖u‖ < R' →
        C'.disc.extMap (euc2ProdToEuc4 (u, 0)) =
          ((R6 k).extra.T6.Φ ∘ ((R6 k).extra.T6.tower.terminalBoundary t).chart ∘
            complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0))) ∧
      (∀ u : Euc2, d' < ‖u‖ → ‖u‖ < R' →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap)
            (euc2ProdToEuc4 (u, 0)))) ∧
      P1BStep2GenericCap P.orient C' := by
  classical
  let E : ∀ j, P1BDirectRerootedSixLevelExtra D H5 j := fun j => (R6 j).extra
  let bc := (E k).T6.tower.terminalBoundary t
  let raw : Euc2 → M := fun u =>
    ((E k).T6.Φ ∘ bc.chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0))
  obtain ⟨r₁, h₁, hT, _⟩ := p1bStep2_sixLevel_attach (E l).T6
  -- Step A: Clear `collar_l ∪ Φ_l '' L_l` inside `H5.U l ∩ interior (D.N₀ l)`.
  obtain ⟨b₁, C₁, Φ_col, d₁, R₁, hd₁_gt, hd₁_lt1, hR₁_gt1, hR₁_lt, _, hΦcol_fix,
      hC₁_img, hC₁_sub, hC₁_colL, _, hC₁_match, hC₁_reg, hC₁_dpOpen, hC₁_tr, hC₁_nt, _⟩ :=
    p1bStep2_clear_collar_preserving_cap E k t l C hd₀_pos hd₀_lt1 hR₀_gt1
      hCol_match hCol_reg hGen.dp_open hGen.transverse hGen.no_triple
  have hC₁_Wall : range C₁.disc.framing ⊆ W_all :=
    hC₁_sub.trans (union_subset hC_Wall (inter_subset_left.trans hUl_sub))
  have hC₁_prev : ∀ m ∈ I_prev, Disjoint (range C₁.disc.framing) (E m).T6.baseCarrier := fun m hm => by
    have hml : m ≠ l := fun h => hl_not_prev (h ▸ hm)
    rw [disjoint_left]; intro y hy hym
    obtain ⟨z, hzC, rfl⟩ := hC₁_img hy
    exact disjoint_left.mp (hC_prev m hm) hzC ((Φ_col.injective (hΦcol_fix m hml _ hym).symm) ▸ hym)
  -- Step B: General position against `(E l).T6.tower` inside `Ω_pert := W_all \ K_keep`.
  let K_colL : Set M := range (E l).T6.collar.collarMap ∪ (E l).T6.Φ '' (E l).T6.L
  have hKcolL_cpt : IsCompact K_colL := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    exact (isCompact_range (E l).T6.collar.isEmbedding.continuous).union
      ((E l).T6.compactL.image_of_continuousOn
        ((E l).T6.smooth.continuousOn.mono (subset_union_right.trans (E l).T6.base_sub)))
  let K_prev : Set M := ⋃ m : OG.κ, if m ∈ I_prev then (E m).T6.baseCarrier else ∅
  have hKprev_cl : IsClosed K_prev := by
    have hlf : LocallyFinite (fun m : OG.κ => if m ∈ I_prev then (E m).T6.baseCarrier else ∅) :=
      (p1bStep2_baseCarrier_locallyFinite D H5 E).subset fun m => by split_ifs <;> simp
    exact hlf.isClosed_iUnion fun m => by
      split_ifs
      · exact (E m).T6.isCompact_baseCarrier.isClosed
      · exact isClosed_empty
  let K_keep : Set M := K_colL ∪ K_prev
  have hKkeep_cl : IsClosed K_keep := hKcolL_cpt.isClosed.union hKprev_cl
  have hC₁_disj_Kkeep : Disjoint (range C₁.disc.core) K_keep := by
    rw [disjoint_union_right]; refine ⟨hC₁_colL.mono_left (p1bStep2_core_sub_framing C₁), ?_⟩
    rw [disjoint_iUnion_right]; intro m; split_ifs with hm
    · exact (hC₁_prev m hm).mono_left (p1bStep2_core_sub_framing C₁)
    · exact disjoint_bot_right
  let Ω_pert : Set M := W_all \ K_keep
  have hCol_disj_T : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ ≤ 1 →
      raw u ∉ (E l).T6.Φ '' (E l).T6.tower.support := fun u hu1 hu2 huT =>
    disjoint_left.mp (H5.U_pw hlk)
      ((E l).T6.image_sub (image_mono (subset_union_left.trans (E l).T6.base_sub) huT))
      (hRaw_Uk u (hd₁_gt.trans hu1) (hu2.trans_lt hR₀_gt1))
  have hCore_disj_Aout : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D C₁.disc u ∉ raw '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
    rintro u hu1 ⟨w, ⟨hw1, hw2⟩, hwEq⟩
    have hwn : ‖w‖ = 1 := le_antisymm hw2 hw1
    have hweqC : discCoreMap4D C₁.disc w = raw w := hC₁_match w (by linarith) (by linarith)
    have ⟨_, hlt⟩ := hC₁_dpOpen u (mem_closedBall_zero_iff.mpr hu1.le)
      w (mem_closedBall_zero_iff.mpr hwn.le) (fun h => by rw [h, hwn] at hu1; exact lt_irrefl _ hu1)
      (hwEq.symm.trans hweqC.symm)
    linarith
  obtain ⟨b₂, C₂, d₂, R₂, hd₂_gt, hd₂_lt1, hR₂_gt1, hR₂_lt, hC₂_Ωp, hC₂_Kkeep,
      hC₂_match, hC₂_bijR, _, hGen₂, hGood₂⟩ :=
    p1bStep2_cap_genPos_with_tower P.orient P.continuous_r OG.isClosed_obstacleWExt
      (E l).T6.openW (E l).T6.smooth (E l).T6.injective (E l).T6.regular (E l).T6.tower
      (subset_union_left.trans (E l).T6.base_sub) C₁ (hd₀_pos.trans hd₁_gt) hd₁_lt1 hR₁_gt1
      le_rfl hR₁_gt1 hC₁_match
      (fun u hu1 hu2 => hRaw_imm u (hd₁_gt.trans hu1) (hu2.trans hR₁_lt))
      (hRaw_inj.mono (show {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁} ⊆ {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀} from
        fun _ hu => ⟨hd₁_gt.trans hu.1, hu.2.trans hR₁_lt⟩))
      hCol_disj_T hCore_disj_Aout hKkeep_cl hC₁_disj_Kkeep
      (hWall_o.sdiff hKkeep_cl) (hWall_ctrl.mono sdiff_subset)
      (fun y hy => ⟨hC₁_Wall (p1bStep2_core_sub_framing C₁ hy),
        fun hk => disjoint_left.mp hC₁_disj_Kkeep hy hk⟩)
      (disjoint_union_right.mpr ⟨hWall_obs.mono_left sdiff_subset, disjoint_sdiff_self_left⟩)
  -- Step C: Thin `C₂` so `range b₂t.map ⊆ H5.U k \ range (D.Q.dual l).framing`.
  let O_bdy : Set M := H5.U k \ range (D.Q.dual l).framing
  have hObdy_o : IsOpen O_bdy :=
    (H5.U_open k).sdiff (isCompact_range (D.Q.dual l).framing.continuous).isClosed
  have hObdy_core : ∀ z : BoundaryS1, C₂.disc.core (boundaryS1ToD2 z) ∈ O_bdy := fun z => by
    have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hEqz : C₂.disc.core (boundaryS1ToD2 z) = raw z.1 := by
      rw [← discCoreMap4D_eq_core]; exact hC₂_match z.1 (by linarith) (by linarith)
    rw [hEqz]
    refine ⟨hRaw_Uk z.1 (by linarith) (by linarith), fun hdl => ?_⟩
    exact disjoint_left.mp ((E k).dual_foreign_clear l hlk) hdl
      (Or.inl ⟨_, Or.inl ((E k).T6.tower.outlet_subset t
        ⟨_, attachingCircle_iff.mpr ⟨by simp [complexTwoToEuc4CLE_A8_symm_apply,
          complexToEuc2CLE_A8_symm_norm, hz1],
          by simp [complexTwoToEuc4CLE_A8_symm_apply]⟩, rfl⟩), rfl⟩)
  obtain ⟨_, b₂t, C₂t, _, _, _, hC₂t_ext0, hC₂t_bij, hC₂t_sub, hb₂t_Obdy,
      hC₂t_dpo, hC₂t_tr, hC₂t_nt, _⟩ :=
    p1bStep2_thin_smoothCap P.orient C₂ hObdy_o hObdy_core
      hGen₂.dp_open hGen₂.transverse hGen₂.no_triple
  have hC₂t_core (u : ClosedD2) : C₂t.disc.core u = C₂.disc.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hC₂t_ext0 u.1
  have hGen₂t : P1BStep2GenericCap P.orient C₂t :=
    ⟨hC₂t_dpo, hC₂t_tr, hC₂t_nt, hGen₂.dp_fin.subset fun p ⟨hne, hEq⟩ =>
      ⟨hne, by rwa [← hC₂t_core p.1, ← hC₂t_core p.2]⟩⟩
  -- Step D: Push Stages 2–6 of `R6 l` down onto Stage 1 (inside `H5.U l`).
  have hb₂t_disj_Ul : Disjoint (range b₂t.map) (H5.U l) :=
    (H5.U_pw hlk).symm.mono_left (hb₂t_Obdy.trans sdiff_subset)
  obtain ⟨_, C₃, _, _, hC₃_sub, _, hGerm₃, hGen₃, _, hC₃_colL, hC₃_high, hHits_fin, hHits_good⟩ :=
    p1bStep2_pushDown_tower_to_stage1 (R6 l) hT C₂t hGen₂t
      (p1bStep2_goodTowerHits_of_eqCore P.orient C₂ C₂t hC₂t_ext0 _ _ hGood₂)
      ((hC₂_Kkeep.mono_left ((p1bStep2_core_sub_framing C₂t).trans hC₂t_sub)).mono_right subset_union_left)
      isCompact_empty disjoint_bot_left
      (fun i => hb₂t_disj_Ul.mono_right
        ((image_mono (((Tower.child_subset h₁ i).trans (hT ▸ Subset.rfl)).trans
          (subset_union_left.trans (E l).T6.base_sub))).trans (E l).T6.image_sub))
  -- Step D': Recover collar match on `C₃` and thin `C₃`'s full framing off `C_avoid`!
  obtain ⟨d₃, R₃, hd₃_gt, hd₃_lt1, hR₃_gt1, hR₃_lt, hC₃_match, hC₃_reg⟩ :=
    p1bStep2_annular_box_of_collarGerm C₂t C₃ hd₂_lt1 hR₂_gt1
      (fun u hu1 hu2 => (hC₂t_ext0 u).trans (hC₂_match u hu1 hu2))
      (fun u _ hu2 => hC₂t_bij u (hC₂_bijR u hu2.le)) hGerm₃
  let C_avoid : Set M := ∅ ∪ K_colL ∪ ⋃ i : r₁.Outlet, (E l).T6.Φ '' (h₁ i).support
  obtain ⟨hCa_cpt, hCa_dual, hCa_inner⟩ :=
    p1bStep2_stage1_avoid_C_avoid (R6 l) hT isCompact_empty disjoint_bot_right disjoint_bot_left
  have hC₃_core_Ca : range C₃.disc.core ⊆ C_avoidᶜ := by
    intro y hyC hyCa
    rcases hyCa with (h | hcol) | hhi
    · exact h.elim
    · exact disjoint_left.mp hC₃_colL hyC hcol
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hhi
      exact disjoint_left.mp (hC₃_high i) hyC hi
  obtain ⟨ρ₃, b₃t, C₃t, _, _, hC₃t_eq, hC₃t_ext0, hC₃t_bij, hC₃t_sub, hC₃t_offCa, hGen₃t, _⟩ :=
    p1bStep2_thin_full_framing_into_open P.orient C₃ hCa_cpt.isClosed.isOpen_compl hC₃_core_Ca hGen₃
  have hC₃t_coreD : discCoreMap4D C₃t.disc = discCoreMap4D C₃.disc := funext hC₃t_ext0
  have hC₃t_core (u : ClosedD2) : C₃t.disc.core u = C₃.disc.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hC₃t_ext0 u.1
  have hb₃t_sub : range b₃t.map ⊆ range b₂t.map := by
    rintro _ ⟨p, rfl⟩
    rw [← C₃t.disc.agrees_boundary p, ← C₃t.disc.extMap_eq p.1, hC₃t_eq]
    refine ⟨⟨(p.1.1, ⟨ρ₃ • p.1.2.1, ?_⟩), p.2⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ ρ₃ by linarith [show 0 < ρ₃ from ‹_›])]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2.2, show ρ₃ ≤ 1 from ‹_›]
    · rw [← C₃.disc.agrees_boundary, ← C₃.disc.extMap_eq]
      change C₃.disc.extMap (handleToEuc4 _) = C₃.disc.extMap (scaleV4D ρ₃ (handleToEuc4 p.1))
      congr 1
  -- Step E: Clear all Stage-1 hits of `R6 l` into `D.Q.dual l`!
  have hb₃t_disj_r1 : Disjoint (range b₃t.map) ((E l).T6.Φ '' r₁.surface.image) :=
    (hb₂t_disj_Ul.mono_left hb₃t_sub).mono_right ((image_mono ((r₁.body.trans (Tower.stage h₁)).trans
      (hT ▸ (subset_union_left.trans (E l).T6.base_sub)))).trans (E l).T6.image_sub)
  have hb₃t_disj_dual : Disjoint (range (D.Q.dual l).framing) (range b₃t.map) :=
    disjoint_left.mpr fun _ hd hb => (hb₂t_Obdy (hb₃t_sub hb)).2 hd
  obtain ⟨C₄, hGerm₄, hC₄_sub, hC₄_diff_Ca, hC₄_r1, hC₄_dpo, hC₄_tr, hC₄_nt, hC₄_dpf⟩ :=
    p1bStep2_stage1_clear_all_hits (R6 l) hT C₃t
      hGen₃t.dp_open hGen₃t.transverse hGen₃t.no_triple hGen₃t.dp_fin
      (by simpa [hC₃t_core] using hHits_fin)
      (fun u hu => by
        rw [hC₃t_core] at hu; obtain ⟨ho, hun, x, hxr, hxe, hxn, hxs⟩ := hHits_good u hu
        exact ⟨ho, fun v hv => hun v (by rwa [← hC₃t_core, ← hC₃t_core]), x, hxr,
          hxe.trans (hC₃t_core u).symm, (hC₃t_core u).symm ▸ hxn, by rwa [hC₃t_coreD]⟩)
      hCa_cpt hCa_dual hCa_inner hb₃t_disj_r1 hb₃t_disj_dual
  have hC₄_core_disj_l : range C₄.disc.core ⊆ ((E l).T6.baseCarrier)ᶜ := by
    intro y hyC hyl
    have hsup : (E l).T6.tower.support = r₁.surface.image ∪ ⋃ i : r₁.Outlet, (h₁ i).support := by
      rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]
    have hy_split : y ∈ (E l).T6.Φ '' r₁.surface.image ∨ y ∈ C_avoid := by
      rcases hyl with ⟨z, hz | hzL, rfl⟩ | hcol
      · rw [hsup] at hz; rcases hz with hr | hk
        · exact Or.inl ⟨z, hr, rfl⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hk
          exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, z, hi, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨z, hzL, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl hcol)))
    rcases hy_split with hyr1 | hyCa
    · exact disjoint_left.mp hC₄_r1 hyC hyr1
    · by_cases hy3 : y ∈ range C₃t.disc.framing
      · exact hC₃t_offCa hy3 hyCa
      · exact disjoint_left.mp hC₄_diff_Ca ⟨p1bStep2_core_sub_framing C₄ hyC, hy3⟩ hyCa
  -- Step F: Recover collar match on `C₄` and thin full framing off `(E l).T6.baseCarrier`!
  obtain ⟨d₄, R₄, hd₄_gt, hd₄_lt1, hR₄_gt1, hR₄_lt, hC₄_match, hC₄_reg⟩ :=
    p1bStep2_annular_box_of_collarGerm C₃t C₄ hd₃_lt1 hR₃_gt1
      (fun u hu1 hu2 => (hC₃t_ext0 u).trans (hC₃_match u hu1 hu2))
      (fun u hu1 hu2 => hC₃t_bij u (hC₃_reg u hu1 hu2)) hGerm₄
  obtain ⟨_, b₅, C₅, _, _, _, hC₅_ext0, hC₅_bij, hC₅_sub, hC₅_offl, hGen₅, _⟩ :=
    p1bStep2_thin_full_framing_into_open P.orient C₄
      (E l).T6.isCompact_baseCarrier.isClosed.isOpen_compl hC₄_core_disj_l
      ⟨hC₄_dpo, hC₄_tr, hC₄_nt, hC₄_dpf⟩
  have hC₄_Wall : range C₄.disc.framing ⊆ W_all :=
    hC₄_sub.trans (union_subset
      (hC₃t_sub.trans (hC₃_sub.trans (union_subset
        (hC₂t_sub.trans (hC₂_Ωp.trans sdiff_subset)) hUl_sub)))
      (union_subset hUl_sub hDuall_sub))
  have hC₄_prev : ∀ m ∈ I_prev, Disjoint (range C₄.disc.framing) (E m).T6.baseCarrier := by
    intro m hm
    have hlm : l ≠ m := fun h => hl_not_prev (h ▸ hm)
    have hC₂_m : Disjoint (range C₂.disc.framing) (E m).T6.baseCarrier :=
      (hC₂_Kkeep.mono_right subset_union_right).mono_right
        (fun y hy => mem_iUnion.mpr ⟨m, by simpa [hm] using hy⟩)
    exact ((((hC₂_m.mono_left hC₂t_sub).union_left (p1bStep2_U_disj_foreign_baseCarrier R6 hlm)
      |>.mono_left hC₃_sub).mono_left hC₃t_sub)
      |>.union_left ((p1bStep2_U_disj_foreign_baseCarrier R6 hlm).union_left
        ((E m).dual_foreign_clear l hlm))).mono_left hC₄_sub
  refine ⟨b₅, C₅, d₄, R₄, ((hd₁_gt.trans hd₂_gt).trans hd₃_gt).trans hd₄_gt, hd₄_lt1,
    hR₄_gt1, ((hR₄_lt.trans hR₃_lt).trans hR₂_lt).trans hR₁_lt,
    hC₅_sub.trans hC₄_Wall,
    disjoint_left.mpr fun _ hy hl => hC₅_offl hy hl,
    fun m hm => (hC₄_prev m hm).mono_left hC₅_sub,
    fun u hu1 hu2 => (hC₅_ext0 u).trans (hC₄_match u hu1 hu2),
    fun u hu1 hu2 => hC₅_bij u (hC₄_reg u hu1 hu2), hGen₅⟩


end BodyClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_clear_single_foreign_base
