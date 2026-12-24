import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_BodyClearForeign4D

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

/-! ### 2. Clearing the Cap's Own Body `(R6 k).extra.T6.baseCarrier` off `OpenD2` -/

set_option maxHeartbeats 4000000 in
/-- Clears the cap's OWN `(R6 k).extra.T6.baseCarrier` from `OpenD2` inside an open
`p1bEps1 ε`-controlled room `Ω_star` (already disjoint from `OG.obstacleWExt` and all foreign
`baseCarrier`s, containing `H5.U k ∪ range (D.Q.dual k).framing`). -/
theorem p1bStep2_clear_own_base
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (R6 : ∀ j, P1BDirectRerootedSixLevelRim D H5 j)
    (k : OG.κ) (t : (R6 k).extra.T6.tower.Terminal)
    {Ω_star : Set M} (hΩ_o : IsOpen Ω_star)
    (hΩ_ctrl : HasControlDiameter r (p1bEps1 ε) Ω_star)
    (hΩ_obs : Disjoint Ω_star OG.obstacleWExt)
    (hUk_sub : H5.U k ⊆ Ω_star)
    (hDualk_sub : range (D.Q.dual k).framing ⊆ Ω_star)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hC_Ω : range C.disc.framing ⊆ Ω_star)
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
    (hGen : P1BStep2GenericCap P.orient C) :
    ∃ (b' : FramedDiskBoundary M OG.obstacleWExt) (C' : SmoothCap4D b') (d' R' : ℝ),
      d₀ < d' ∧ d' < 1 ∧ 1 < R' ∧ R' < R₀ ∧
      range C'.disc.framing ⊆ Ω_star ∧
      (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C'.disc u ∉ (R6 k).extra.T6.baseCarrier) ∧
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
  obtain ⟨r₁, h₁, hT, hkids⟩ := p1bStep2_sixLevel_attach (E k).T6
  -- Step A: Clear `collar_k ∪ Φ_k '' L_k` from `C`.
  obtain ⟨b₁, C₁, _, d₁, R₁, hd₁_gt, hd₁_lt1, hR₁_gt1, hR₁_lt, _, _,
      _, hC₁_sub, hC₁_colL, _, hC₁_match, hC₁_reg, hC₁_dpo, hC₁_tr, hC₁_nt, _⟩ :=
    p1bStep2_clear_collar_preserving_cap E k t k C hd₀_pos hd₀_lt1 hR₀_gt1
      hCol_match hCol_reg hGen.dp_open hGen.transverse hGen.no_triple
  have hC₁_Ω : range C₁.disc.framing ⊆ Ω_star :=
    hC₁_sub.trans (union_subset hC_Ω (inter_subset_left.trans hUk_sub))
  have hC₁_dpFin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C₁.disc.core p.1 = C₁.disc.core p.2}.Finite := by
    have hfin := finite_orderedDPSet4D P.orient C₁.disc.contMDiff_extMap
      (fun u hu => C₁.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hC₁_tr
    have hinj : Injective (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) :=
      fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    refine hfin.preimage (hinj.injOn) |>.subset ?_
    rintro ⟨u, v⟩ ⟨hne, hEq⟩
    exact ⟨u.2, v.2, fun h => hne (Subtype.ext h),
      (discCoreMap4D_eq_core C₁.disc u).trans (hEq.trans (discCoreMap4D_eq_core C₁.disc v).symm)⟩
  -- Step B: Shrink `(d₁, R₁)` so `raw` avoids `baseCarrier k` on `{d₁' < ‖u‖ < 1}`, avoids `r₁` and
  -- `dual k` on `{d₁' < ‖u‖ < R₁'}`, stays in `H5.U k`, and lies past ALL self-DPs of `C₁`!
  obtain ⟨_, hbc_disj_r1, hbc_disj_dual⟩ :=
    p1bStep2_sixLevel_terminal_disj_stage1_dual (E k) hT hkids t
  have hr1_cpt : IsCompact ((E k).T6.Φ '' r₁.surface.image) :=
    r₁.surface.isCompact_image.image_of_continuousOn
      ((E k).T6.smooth.continuousOn.mono ((r₁.body.trans (Tower.stage h₁)).trans
        (hT ▸ (subset_union_left.trans (E k).T6.base_sub))))
  have hdualk_cpt : IsCompact (range (D.Q.dual k).framing) :=
    isCompact_range (D.Q.dual k).framing.continuous
  let O_near : Set M := H5.U k \ ((E k).T6.Φ '' r₁.surface.image ∪ range (D.Q.dual k).framing)
  have hOnear_o : IsOpen O_near := (H5.U_open k).sdiff (hr1_cpt.union hdualk_cpt).isClosed
  have hOnear_bc : (E k).T6.Φ '' bc.support ⊆ O_near := by
    rintro y ⟨z, hz, rfl⟩
    refine ⟨(E k).T6.image_sub ⟨z, (E k).T6.base_sub (Or.inl ((E k).T6.tower.outlet_subset t hz)), rfl⟩,
      fun h => h.elim (disjoint_left.mp hbc_disj_r1 ⟨z, hz, rfl⟩)
        (disjoint_left.mp hbc_disj_dual ⟨z, hz, rfl⟩)⟩
  have hRaw_cont1 : ContinuousOn raw {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁} :=
    (C₁.disc.contMDiff_extMap.continuous.comp
      (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).continuousOn.congr
      fun u hu => (hC₁_match u hu.1 hu.2).symm
  obtain ⟨d₁a, R₁a, hd₁a_gt, hd₁a_lt1, hR₁a_gt1, hR₁a_lt, hRaw_Onear, hRaw_offBase⟩ :=
    p1bStep2_collar_raw_clean_near_circle (E k) t hOnear_o hOnear_bc hd₁_lt1 hR₁_gt1 hRaw_cont1
  -- Push `d₁b ∈ (d₁a, 1)` strictly past every self-DP radius of `C₁`:
  let S_dp : Finset ℝ := insert d₁a (hC₁_dpFin.toFinset.image (fun p => ‖p.1.1‖))
  have hSdp_ne : S_dp.Nonempty := Finset.insert_nonempty _ _
  let d₁b : ℝ := (S_dp.max' hSdp_ne + 1) / 2
  have hmax_ge : d₁a ≤ S_dp.max' hSdp_ne := Finset.le_max' S_dp d₁a (Finset.mem_insert_self _ _)
  have hmax_lt1 : S_dp.max' hSdp_ne < 1 := by
    rw [Finset.max'_lt_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | himg
    · exact hd₁a_lt1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp himg
      obtain ⟨hne, hEq⟩ := hC₁_dpFin.mem_toFinset.mp hp
      exact (hC₁_dpo p.1.1 p.1.2 p.2.1 p.2.2 (fun h => hne (Subtype.ext h))
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq)).1
  have hd₁b_gt : d₁a < d₁b := by dsimp [d₁b]; linarith
  have hd₁b_lt1 : d₁b < 1 := by dsimp [d₁b]; linarith
  have hd₁b_pos : 0 < d₁b := by linarith
  have hNoDP_past : ∀ u v : ClosedD2, u ≠ v → C₁.disc.core u = C₁.disc.core v → ‖u.1‖ < d₁b := by
    intro u v hne hEq
    have hmem : ‖u.1‖ ∈ S_dp := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(u, v), hC₁_dpFin.mem_toFinset.mpr ⟨hne, hEq⟩, rfl⟩)
    have hle : ‖u.1‖ ≤ S_dp.max' hSdp_ne := Finset.le_max' S_dp _ hmem
    dsimp [d₁b]; linarith
  -- Step C: Restrict `C₁` to `r_in := (d₁b + 1) / 2` via `p1bStep2_restrict_smoothCap_inner`.
  let r_in : ℝ := (d₁b + 1) / 2
  have hrin_gt : d₁b < r_in := by dsimp [r_in]; linarith
  have hrin_lt1 : r_in < 1 := by dsimp [r_in]; linarith
  have hrin_pos : 0 < r_in := by linarith
  let A_out : Set M := raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  have hCore_disj_outer : ∀ u : Euc2, ‖u‖ ≤ d₁b → discCoreMap4D C₁.disc u ∉ A_out := by
    rintro u hu ⟨w, ⟨hw1, hw2⟩, hwEq⟩
    let uc : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hu.trans hd₁b_lt1.le)⟩
    let wc : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr hw2⟩
    have hne : wc ≠ uc := fun h => by
      have := congrArg (fun x : ClosedD2 => ‖x.1‖) h; change ‖w‖ = ‖u‖ at this; linarith
    have hEqC : C₁.disc.core wc = C₁.disc.core uc := by
      rw [← discCoreMap4D_eq_core C₁.disc wc, ← discCoreMap4D_eq_core C₁.disc uc]
      change C₁.disc.extMap (euc2ProdToEuc4 (w, 0)) = discCoreMap4D C₁.disc u
      rw [hC₁_match w (by linarith) (by linarith)]
      exact hwEq
    have := hNoDP_past wc uc hne hEqC; change ‖w‖ < d₁b at this; linarith
  obtain ⟨b_in, C_in, _, _, _, _, hCin_sub, hCin_match, hCin_disj_Aout⟩ :=
    p1bStep2_restrict_smoothCap_inner C₁ hd₁b_pos hrin_gt hrin_lt1 hR₁a_gt1
      (fun u hu1 hu2 => hC₁_match u (by linarith) (by linarith))
      (hRaw_inj.mono (show {u : Euc2 | d₁b < ‖u‖ ∧ ‖u‖ < R₁a} ⊆ {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀} from
        fun _ hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩))
      hCore_disj_outer
  -- Step D: General position of `C_in` against `(E k).T6.tower` with `R_out := r_in⁻¹`.
  let raw_in : Euc2 → M := fun u => raw (r_in • u)
  have hAout_eq : raw_in '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ r_in⁻¹} = A_out := by
    ext y; constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨r_in • w, ⟨?_, ?_⟩, rfl⟩
      · rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith
      · rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]
        have := mul_le_mul_of_nonneg_left hw2 hrin_pos.le
        rwa [mul_inv_cancel₀ hrin_pos.ne'] at this
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨r_in⁻¹ • w, ⟨?_, ?_⟩, by simp [raw_in, smul_smul, mul_inv_cancel₀ hrin_pos.ne']⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        exact (one_le_inv_mul₀ hrin_pos).mpr hw1
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        nlinarith [inv_pos.mpr hrin_pos]
  let K_colL : Set M := range (E k).T6.collar.collarMap ∪ (E k).T6.Φ '' (E k).T6.L
  have hKcolL_cpt : IsCompact K_colL := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    exact (isCompact_range (E k).T6.collar.isEmbedding.continuous).union
      ((E k).T6.compactL.image_of_continuousOn
        ((E k).T6.smooth.continuousOn.mono (subset_union_right.trans (E k).T6.base_sub)))
  have hRawIn_imm : ∀ u : Euc2, d₁b / r_in < ‖u‖ → ‖u‖ < R₁a / r_in →
      IsManifoldImmersionAt 2 4 raw_in u := by
    intro u hu1 hu2
    have hru1 : d₁b < ‖r_in • u‖ := by
      rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]
      have h := (div_lt_iff₀ hrin_pos).mp hu1; linarith
    have hru2 : ‖r_in • u‖ < R₁a := by
      rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]
      have h := (lt_div_iff₀ hrin_pos).mp hu2; linarith
    have hev : raw =ᶠ[𝓝 (r_in • u)] discCoreMap4D C₁.disc := Filter.eventually_of_mem
      (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds
        ⟨lt_trans (lt_trans hd₁a_gt hd₁b_gt) hru1, lt_trans hru2 hR₁a_lt⟩)
      fun v hv => (hC₁_match v hv.1 hv.2).symm
    have hraw_d : DifferentiableAt ℝ (chartAt Euc4 (raw (r_in • u)) ∘ raw) (r_in • u) := by
      have he' : chartAt Euc4 (raw (r_in • u)) ∘ raw =ᶠ[𝓝 (r_in • u)]
          chartAt Euc4 (discCoreMap4D C₁.disc (r_in • u)) ∘ discCoreMap4D C₁.disc := by
        rw [hev.eq_of_nhds]; exact hev.fun_comp _
      exact ((contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _
          (C₁.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp
            (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt)).differentiableAt
        (by simp)).congr_of_eventuallyEq he'
    unfold IsManifoldImmersionAt
    have hch : fderiv ℝ (chartAt Euc4 (raw_in u) ∘ raw_in) u =
        (fderiv ℝ (chartAt Euc4 (raw (r_in • u)) ∘ raw) (r_in • u)).comp
          (r_in • ContinuousLinearMap.id ℝ Euc2) :=
      (hraw_d.hasFDerivAt.comp u (r_in • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
    rw [hch]
    exact (hRaw_imm (r_in • u) (by linarith) (by linarith)).comp
      (smul_right_injective Euc2 hrin_pos.ne')
  have hRawIn_inj : InjOn raw_in {u : Euc2 | d₁b / r_in < ‖u‖ ∧ ‖u‖ < R₁a / r_in} := by
    intro u hu v hv hEq
    have h1 := hRaw_inj
      ⟨by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; linarith [(div_lt_iff₀ hrin_pos).mp hu.1],
       by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; linarith [(lt_div_iff₀ hrin_pos).mp hu.2]⟩
      ⟨by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; linarith [(div_lt_iff₀ hrin_pos).mp hv.1],
       by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; linarith [(lt_div_iff₀ hrin_pos).mp hv.2]⟩ hEq
    exact smul_right_injective Euc2 hrin_pos.ne' h1
  have hColIn_disj_T : ∀ u : Euc2, d₁b / r_in < ‖u‖ → ‖u‖ ≤ 1 →
      raw_in u ∉ (E k).T6.Φ '' (E k).T6.tower.support := fun u hu1 hu2 huT =>
    hRaw_offBase (r_in • u)
      (by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; linarith [(div_lt_iff₀ hrin_pos).mp hu1])
      (by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith)
      (Or.inl (image_mono subset_union_left huT))
  have hCin_disj_colL : Disjoint (range C_in.disc.core) K_colL :=
    hC₁_colL.mono_left ((p1bStep2_core_sub_framing C_in).trans hCin_sub)
  obtain ⟨b_in2, C_in2, d₂, R₂, hd₂_gt, hd₂_lt1, hR₂_gt1, hR₂_lt, hCin2_Ω, hCin2_colL,
      hCin2_match, hCin2_bijR, hCin2_Aout_raw, hGen_in2, hGood_in2⟩ :=
    p1bStep2_cap_genPos_with_tower P.orient P.continuous_r OG.isClosed_obstacleWExt
      (E k).T6.openW (E k).T6.smooth (E k).T6.injective (E k).T6.regular (E k).T6.tower
      (subset_union_left.trans (E k).T6.base_sub) C_in
      (div_pos hd₁b_pos hrin_pos) ((div_lt_one hrin_pos).mpr hrin_gt)
      ((one_lt_div hrin_pos).mpr (hrin_lt1.trans hR₁a_gt1))
      ((one_le_inv₀ hrin_pos).mpr hrin_lt1.le)
      (by rw [← one_div]; exact (div_lt_div_iff_of_pos_right hrin_pos).mpr hR₁a_gt1)
      hCin_match hRawIn_imm hRawIn_inj hColIn_disj_T
      (by rw [hAout_eq]; exact hCin_disj_Aout)
      hKcolL_cpt.isClosed hCin_disj_colL
      (hΩ_o.sdiff hKcolL_cpt.isClosed) (hΩ_ctrl.mono sdiff_subset)
      (fun y hy => ⟨hC₁_Ω (hCin_sub (p1bStep2_core_sub_framing C_in hy)),
        fun hc => disjoint_left.mp hCin_disj_colL hy hc⟩)
      (disjoint_union_right.mpr ⟨hΩ_obs.mono_left sdiff_subset, disjoint_sdiff_self_left⟩)
  have hCin2_Aout : range C_in2.disc.framing ∩ A_out ⊆ range b_in2.map :=
    hAout_eq ▸ hCin2_Aout_raw
  -- Step E: Thin `C_in2` so `range b_in2t.map` avoids `baseCarrier k ∪ range (D.Q.dual k).framing`.
  let O_bdy : Set M := ((E k).T6.baseCarrier ∪ range (D.Q.dual k).framing)ᶜ
  have hObdy_o : IsOpen O_bdy :=
    ((E k).T6.isCompact_baseCarrier.union hdualk_cpt).isClosed.isOpen_compl
  have hObdy_core : ∀ z : BoundaryS1, C_in2.disc.core (boundaryS1ToD2 z) ∈ O_bdy := fun z => by
    have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hEqz : C_in2.disc.core (boundaryS1ToD2 z) = raw (r_in • z.1) := by
      rw [← discCoreMap4D_eq_core]; exact hCin2_match z.1 (by linarith) (by linarith)
    rw [hEqz]
    have hnorm : ‖r_in • z.1‖ = r_in := by
      rw [norm_smul, Real.norm_of_nonneg hrin_pos.le, hz1, mul_one]
    rintro (hb | hd)
    · exact hRaw_offBase (r_in • z.1) (by linarith) (by linarith) hb
    · exact (hRaw_Onear (r_in • z.1) (by linarith) (by linarith)).2 (Or.inr hd)
  obtain ⟨ρ₂, b_in2t, C_in2t, hρ₂_pos, hρ₂_le1, hCin2t_eq, hCin2t_ext0, hCin2t_bij, hCin2t_sub,
      hb2t_Obdy, hCin2t_dpo, hCin2t_tr, hCin2t_nt, _⟩ :=
    p1bStep2_thin_smoothCap P.orient C_in2 hObdy_o hObdy_core
      hGen_in2.dp_open hGen_in2.transverse hGen_in2.no_triple
  have hCin2t_core (u : ClosedD2) : C_in2t.disc.core u = C_in2.disc.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hCin2t_ext0 u.1
  have hGen_in2t : P1BStep2GenericCap P.orient C_in2t :=
    ⟨hCin2t_dpo, hCin2t_tr, hCin2t_nt, hGen_in2.dp_fin.subset fun p ⟨hne, hEq⟩ =>
      ⟨hne, by rwa [← hCin2t_core p.1, ← hCin2t_core p.2]⟩⟩
  have hCin2t_Aout : range C_in2t.disc.framing ∩ A_out ⊆ range b_in2t.map := by
    rintro _ ⟨⟨p, rfl⟩, hpA⟩
    have hp_b2 : C_in2t.disc.framing p ∈ range b_in2.map := hCin2_Aout ⟨hCin2t_sub ⟨p, rfl⟩, hpA⟩
    have hp1 : ‖p.1.1‖ = 1 := by
      by_contra hne
      have hlt : ‖p.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hne
      let ps : StandardHandle := (p.1, ⟨ρ₂ • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρ₂_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
      have heq_ps : C_in2.disc.framing ps = C_in2t.disc.framing p := by
        rw [← C_in2t.disc.extMap_eq, hCin2t_eq, ← C_in2.disc.extMap_eq]
        congr 1
      exact disjoint_left.mp C_in2.open_disj_bdy ⟨ps, mem_ball_zero_iff.mpr hlt, heq_ps⟩ hp_b2
    exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (C_in2t.disc.agrees_boundary _).symm⟩
  -- Step F: Push Stages 2–6 of `R6 k` down onto Stage 1 keeping `C_avoid = A_out` fixed!
  have hAout_cpt : IsCompact A_out :=
    ((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hw => mem_closedBall_zero_iff.mpr hw.2)).image_of_continuousOn
      (hRaw_cont1.mono fun _ hw =>
        ⟨lt_of_lt_of_le (lt_trans (lt_trans hd₁a_gt hd₁b_gt) hrin_gt) hw.1,
         lt_of_le_of_lt hw.2 (lt_trans hR₁a_gt1 hR₁a_lt)⟩)
  have hAout_disj_act : Disjoint A_out ((E k).T6.Φ '' p1bStep2_towerActiveAboveRoot (E k).T6.tower) := by
    rw [disjoint_left]; rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ ⟨z, hzAct, hEqz⟩
    by_cases hwlt : ‖w‖ < 1
    · have hzSupp : z ∈ (E k).T6.tower.support :=
        ((p1bStep2_towerActiveAboveRoot_sub_aboveRoot (E k).T6.admissible).trans
          ((p1bStep2_towerAboveRoot_sub_interior (E k).T6.admissible).trans sdiff_subset)) hzAct
      exact hRaw_offBase w (by linarith) hwlt (Or.inl ⟨z, Or.inl hzSupp, hEqz⟩)
    · have hw_eq1 : ‖w‖ = 1 := le_antisymm hw2 (not_lt.mp hwlt)
      let zw : complexTwoSpace := bc.chart (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (w, 0)))
      have hzw_bc : zw ∈ bc.support :=
        ⟨_, attachingCircle_iff.mpr ⟨by simp [complexTwoToEuc4CLE_A8_symm_apply,
          complexToEuc2CLE_A8_symm_norm, hw_eq1],
          by simp [complexTwoToEuc4CLE_A8_symm_apply]⟩, rfl⟩
      have hzSupp : z ∈ (E k).T6.tower.support :=
        ((p1bStep2_towerActiveAboveRoot_sub_aboveRoot (E k).T6.admissible).trans
          ((p1bStep2_towerAboveRoot_sub_interior (E k).T6.admissible).trans sdiff_subset)) hzAct
      have hzEq : z = zw := (E k).T6.injective
        ((E k).T6.base_sub (Or.inl hzSupp))
        ((E k).T6.base_sub (Or.inl ((E k).T6.tower.outlet_subset t hzw_bc))) hEqz
      exact disjoint_left.mp (p1bStep2_terminalBoundary_disj_activeAboveRoot (E k).T6.admissible t)
        (hzEq ▸ hzw_bc) hzAct
  obtain ⟨_, C_in3, _, _, hCin3_sub, hCin3_diff_Aout, hGerm_in3, hGen_in3, _,
      hCin3_colL, hCin3_high, hHits_fin, hHits_good⟩ :=
    p1bStep2_pushDown_tower_to_stage1 (R6 k) hT C_in2t hGen_in2t
      (p1bStep2_goodTowerHits_of_eqCore P.orient C_in2 C_in2t hCin2t_ext0 _ _ hGood_in2)
      (hCin2_colL.mono_left ((p1bStep2_core_sub_framing C_in2t).trans hCin2t_sub))
      hAout_cpt hAout_disj_act
      (fun i => disjoint_left.mpr fun _ hb hi => (hb2t_Obdy hb)
        (Or.inl (Or.inl (image_mono (((Tower.child_subset h₁ i).trans (hT ▸ Subset.rfl)).trans
          subset_union_left) hi))))
  have hCin3_Aout : range C_in3.disc.framing ∩ A_out ⊆ range b_in2t.map := by
    intro y ⟨hy3, hyA⟩
    by_cases hy2 : y ∈ range C_in2t.disc.framing
    · exact hCin2t_Aout ⟨hy2, hyA⟩
    · exact (disjoint_left.mp hCin3_diff_Aout ⟨hy3, hy2⟩ (Or.inl hyA)).elim
  -- Step F': Thin `C_in3` off `K_colL ∪ ⋃ i, Φ '' (h₁ i).support` (preserving `hCin3_Aout`!).
  obtain ⟨d₃, R₃, _, hd₃_lt1, hR₃_gt1, _, hCin3_match, hCin3_reg⟩ :=
    p1bStep2_annular_box_of_collarGerm C_in2t C_in3 hd₂_lt1 hR₂_gt1
      (fun u hu1 hu2 => (hCin2t_ext0 u).trans (hCin2_match u hu1 hu2))
      (fun u _ hu2 => hCin2t_bij u (hCin2_bijR u hu2.le)) hGerm_in3
  let K_hi : Set M := K_colL ∪ ⋃ i : r₁.Outlet, (E k).T6.Φ '' (h₁ i).support
  have hKhi_cpt : IsCompact K_hi := hKcolL_cpt.union
    (isCompact_iUnion fun i => (h₁ i).compact_support.image_of_continuousOn
      ((E k).T6.smooth.continuousOn.mono
        (((Tower.child_subset h₁ i).trans (hT ▸ Subset.rfl)).trans
          (subset_union_left.trans (E k).T6.base_sub))))
  have hCin3_offKhi : range C_in3.disc.core ⊆ K_hiᶜ := by
    intro y hyC hyK; rcases hyK with hcol | hhi
    · exact disjoint_left.mp hCin3_colL hyC hcol
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hhi; exact disjoint_left.mp (hCin3_high i) hyC hi
  obtain ⟨ρ₃, b_in3t, C_in3t, hρ₃_pos, hρ₃_le1, hCin3t_eq, hCin3t_ext0, hCin3t_bij, hCin3t_sub,
      hCin3t_offKhi, hGen_in3t, _⟩ :=
    p1bStep2_thin_full_framing_into_open P.orient C_in3 hKhi_cpt.isClosed.isOpen_compl hCin3_offKhi hGen_in3
  have hCin3t_coreD : discCoreMap4D C_in3t.disc = discCoreMap4D C_in3.disc := funext hCin3t_ext0
  have hCin3t_core (u : ClosedD2) : C_in3t.disc.core u = C_in3.disc.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hCin3t_ext0 u.1
  have hb3t_sub : range b_in3t.map ⊆ range b_in2t.map := by
    rintro _ ⟨p, rfl⟩
    rw [← C_in3t.disc.agrees_boundary p, ← C_in3t.disc.extMap_eq p.1, hCin3t_eq]
    refine ⟨⟨(p.1.1, ⟨ρ₃ • p.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ₃_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.1.2.2])⟩), p.2⟩, ?_⟩
    rw [← C_in3.disc.agrees_boundary, ← C_in3.disc.extMap_eq]
    congr 1
  have hCin3t_Aout : range C_in3t.disc.framing ∩ A_out ⊆ range b_in3t.map := by
    rintro _ ⟨⟨p, rfl⟩, hpA⟩
    have hp_b2 : C_in3t.disc.framing p ∈ range b_in2t.map := hCin3_Aout ⟨hCin3t_sub ⟨p, rfl⟩, hpA⟩
    have hp1 : ‖p.1.1‖ = 1 := by
      by_contra hne
      have hlt : ‖p.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hne
      let ps : StandardHandle := (p.1, ⟨ρ₃ • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρ₃_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
      have heq_ps : C_in3.disc.framing ps = C_in3t.disc.framing p := by
        rw [← C_in3t.disc.extMap_eq, hCin3t_eq, ← C_in3.disc.extMap_eq]
        congr 1
      exact disjoint_left.mp C_in3.open_disj_bdy ⟨ps, mem_ball_zero_iff.mpr hlt, heq_ps⟩ hp_b2
    exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (C_in3t.disc.agrees_boundary _).symm⟩
  -- Step G: Clear all Stage-1 hits of `R6 k` preserving `A_out ∪ K_colL ∪ higher`!
  have hAout_disj_dual : Disjoint (range (D.Q.dual k).framing) A_out := by
    rw [disjoint_left]; rintro _ hd ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact (hRaw_Onear w (by linarith) (by linarith)).2 (Or.inr hd)
  have hAout_disj_r1 : Disjoint A_out ((E k).T6.Φ '' r₁.surface.image) := by
    rw [disjoint_left]; rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ hr1
    exact (hRaw_Onear w (by linarith) (by linarith)).2 (Or.inl hr1)
  obtain ⟨hCa_cpt, hCa_dual, hCa_inner⟩ :=
    p1bStep2_stage1_avoid_C_avoid (R6 k) hT hAout_cpt hAout_disj_dual hAout_disj_r1
  obtain ⟨C_in4, hGerm_in4, hCin4_sub, hCin4_diff_Ca, hCin4_r1,
      hCin4_dpo, hCin4_tr, hCin4_nt, hCin4_dpf⟩ :=
    p1bStep2_stage1_clear_all_hits (R6 k) hT C_in3t
      hGen_in3t.dp_open hGen_in3t.transverse hGen_in3t.no_triple hGen_in3t.dp_fin
      (by simpa [hCin3t_core] using hHits_fin)
      (fun u hu => by
        rw [hCin3t_core] at hu; obtain ⟨ho, hun, x, hxr, hxe, hxn, hxs⟩ := hHits_good u hu
        exact ⟨ho, fun v hv => hun v (by rwa [← hCin3t_core, ← hCin3t_core]), x, hxr,
          hxe.trans (hCin3t_core u).symm, (hCin3t_core u).symm ▸ hxn, by rwa [hCin3t_coreD]⟩)
      hCa_cpt hCa_dual hCa_inner
      (disjoint_left.mpr fun _ hb hr => (hb2t_Obdy (hb3t_sub hb))
        (Or.inl (Or.inl (image_mono ((r₁.body.trans (Tower.stage h₁)).trans
          (hT ▸ subset_union_left)) hr))))
      (disjoint_left.mpr fun _ hd hb => (hb2t_Obdy (hb3t_sub hb)) (Or.inr hd))
  have hCin4_Ω : range C_in4.disc.framing ⊆ Ω_star :=
    hCin4_sub.trans (union_subset
      (hCin3t_sub.trans (hCin3_sub.trans (union_subset
        (hCin2t_sub.trans (hCin2_Ω.trans sdiff_subset)) hUk_sub)))
      (union_subset hUk_sub hDualk_sub))
  have hCin4_offBase : ∀ u : ClosedD2, C_in4.disc.core u ∉ (E k).T6.baseCarrier := by
    intro u hmem
    have hsup : (E k).T6.tower.support = r₁.surface.image ∪ ⋃ i : r₁.Outlet, (h₁ i).support := by
      rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]
    rcases hmem with ⟨z, hz | hzL, hEqz⟩ | hcol
    · rw [hsup] at hz; rcases hz with hr | hk
      · exact disjoint_left.mp hCin4_r1 ⟨u, rfl⟩ ⟨z, hr, hEqz⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hk
        by_cases h3 : C_in4.disc.core u ∈ range C_in3t.disc.framing
        · exact hCin3t_offKhi h3 (Or.inr (mem_iUnion.mpr ⟨i, z, hi, hEqz⟩))
        · exact disjoint_left.mp hCin4_diff_Ca ⟨p1bStep2_core_sub_framing C_in4 ⟨u, rfl⟩, h3⟩
            (Or.inr (mem_iUnion.mpr ⟨i, z, hi, hEqz⟩))
    · by_cases h3 : C_in4.disc.core u ∈ range C_in3t.disc.framing
      · exact hCin3t_offKhi h3 (Or.inl (Or.inr ⟨z, hzL, hEqz⟩))
      · exact disjoint_left.mp hCin4_diff_Ca ⟨p1bStep2_core_sub_framing C_in4 ⟨u, rfl⟩, h3⟩
          (Or.inl (Or.inr (Or.inr ⟨z, hzL, hEqz⟩)))
    · by_cases h3 : C_in4.disc.core u ∈ range C_in3t.disc.framing
      · exact hCin3t_offKhi h3 (Or.inl (Or.inl hcol))
      · exact disjoint_left.mp hCin4_diff_Ca ⟨p1bStep2_core_sub_framing C_in4 ⟨u, rfl⟩, h3⟩
          (Or.inl (Or.inr (Or.inl hcol)))
  have hCin4_open_offAout : ∀ u : ClosedD2, ‖u.1‖ < 1 → C_in4.disc.core u ∉ A_out := by
    intro u hu1 huA
    by_cases h3 : C_in4.disc.core u ∈ range C_in3t.disc.framing
    · have hmb := hCin3t_Aout ⟨h3, huA⟩
      exact disjoint_left.mp C_in4.open_disj_bdy
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu1, rfl⟩ hmb
    · exact disjoint_left.mp hCin4_diff_Ca ⟨p1bStep2_core_sub_framing C_in4 ⟨u, rfl⟩, h3⟩
        (Or.inl (Or.inl huA))
  -- Step H: Glue `C_in4.core (r_in⁻¹ • u)` on `‖u‖ ≤ r_in` with `raw u` on `r_in ≤ ‖u‖ < R₁a`,
  -- and lift via `p1bStep2_smoothCap_of_rel_core_matching_collar`!
  obtain ⟨d₄, R₄, _, hd₄_lt1, hR₄_gt1, _, hCin4_match, _⟩ :=
    p1bStep2_annular_box_of_collarGerm C_in3t C_in4 hd₃_lt1 hR₃_gt1
      (fun u hu1 hu2 => (hCin3t_ext0 u).trans (hCin3_match u hu1 hu2))
      (fun u hu1 hu2 => hCin3t_bij u (hCin3_reg u hu1 hu2)) hGerm_in4
  let g_full : Euc2 → M := fun u =>
    if ‖u‖ ≤ r_in then discCoreMap4D C_in4.disc (r_in⁻¹ • u) else raw u
  let R_ov : ℝ := min (r_in * R₄) R₁a
  have hRov_gt : r_in < R_ov := lt_min (by nlinarith) (hrin_lt1.trans hR₁a_gt1)
  have hg_inner : ∀ u : Euc2, ‖u‖ < R_ov → g_full u = discCoreMap4D C_in4.disc (r_in⁻¹ • u) := by
    intro u hu; dsimp only [g_full]; split_ifs with hle
    · rfl
    · push Not at hle
      have h1 : d₄ < ‖r_in⁻¹ • u‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        have : 1 < r_in⁻¹ * ‖u‖ := (one_lt_inv_mul₀ hrin_pos).mpr hle; linarith
      have h2 : ‖r_in⁻¹ • u‖ < R₄ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        have hlt : ‖u‖ < r_in * R₄ := hu.trans_le (min_le_left _ _)
        exact (inv_mul_lt_iff₀ hrin_pos).mpr hlt
      exact ((hCin4_match (r_in⁻¹ • u) h1 h2).trans (by
        change raw (r_in • (r_in⁻¹ • u)) = raw u
        rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul])).symm
  have hg_outer : ∀ u : Euc2, r_in ≤ ‖u‖ → ‖u‖ < R₁a → g_full u = raw u := by
    intro u hu1 _; dsimp only [g_full]; split_ifs with hle
    · have heq : ‖u‖ = r_in := le_antisymm hle hu1
      have hn : ‖r_in⁻¹ • u‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le, heq, inv_mul_cancel₀ hrin_pos.ne']
      exact (hCin4_match (r_in⁻¹ • u) (by linarith) (by linarith)).trans (by
        change raw (r_in • (r_in⁻¹ • u)) = raw u
        rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul])
    · rfl
  have hCin4_core_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C_in4.disc) :=
    C_in4.disc.contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hC₁_core_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₁.disc) :=
    C₁.disc.contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hg_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g_full (Metric.ball (0 : Euc2) R₁a) := by
    intro u hu
    by_cases hlt : ‖u‖ < R_ov
    · refine ((hCin4_core_cd.comp (contDiff_const_smul r_in⁻¹).contMDiff).contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))
          fun v hv => hg_inner v (mem_ball_zero_iff.mp hv))).contMDiffWithinAt
    · have hgt : r_in < ‖u‖ := lt_of_lt_of_le hRov_gt (not_lt.mp hlt)
      have huR : ‖u‖ < R₁a := mem_ball_zero_iff.mp hu
      refine (hC₁_core_cd.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem
          (((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hgt, huR⟩)
          fun v hv => (hg_outer v (le_of_lt hv.1) hv.2).trans (hC₁_match v
            (lt_trans (lt_trans (lt_trans hd₁a_gt hd₁b_gt) hrin_gt) hv.1)
            (lt_trans hv.2 hR₁a_lt)).symm)).contMDiffWithinAt
  have hg_dp_inner : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g_full u = g_full v →
      ‖u‖ < r_in ∧ ‖v‖ < r_in := by
    intro u hu v hv hne hEq
    by_cases hu_lt : ‖u‖ < r_in <;> by_cases hv_lt : ‖v‖ < r_in
    · exact ⟨hu_lt, hv_lt⟩
    · exfalso; push Not at hv_lt
      rw [hg_inner u (hu_lt.trans hRov_gt), hg_outer v hv_lt ((mem_closedBall_zero_iff.mp hv).trans_lt hR₁a_gt1)] at hEq
      have hru : ‖r_in⁻¹ • u‖ < 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_lt_iff₀ hrin_pos).mpr (by linarith)
      let uc : ClosedD2 := ⟨r_in⁻¹ • u, mem_closedBall_zero_iff.mpr hru.le⟩
      exact hCin4_open_offAout uc hru
        ⟨v, ⟨hv_lt, mem_closedBall_zero_iff.mp hv⟩, hEq.symm.trans (discCoreMap4D_eq_core C_in4.disc uc)⟩
    · exfalso; push Not at hu_lt
      rw [hg_outer u hu_lt ((mem_closedBall_zero_iff.mp hu).trans_lt hR₁a_gt1), hg_inner v (hv_lt.trans hRov_gt)] at hEq
      have hrv : ‖r_in⁻¹ • v‖ < 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_lt_iff₀ hrin_pos).mpr (by linarith)
      let vc : ClosedD2 := ⟨r_in⁻¹ • v, mem_closedBall_zero_iff.mpr hrv.le⟩
      exact hCin4_open_offAout vc hrv
        ⟨u, ⟨hu_lt, mem_closedBall_zero_iff.mp hu⟩, hEq.trans (discCoreMap4D_eq_core C_in4.disc vc)⟩
    · exfalso; push Not at hu_lt hv_lt
      rw [hg_outer u hu_lt ((mem_closedBall_zero_iff.mp hu).trans_lt hR₁a_gt1),
          hg_outer v hv_lt ((mem_closedBall_zero_iff.mp hv).trans_lt hR₁a_gt1)] at hEq
      exact hne (hRaw_inj ⟨by linarith, (mem_closedBall_zero_iff.mp hu).trans_lt (hR₁a_gt1.trans (hR₁a_lt.trans hR₁_lt))⟩
        ⟨by linarith, (mem_closedBall_zero_iff.mp hv).trans_lt (hR₁a_gt1.trans (hR₁a_lt.trans hR₁_lt))⟩ hEq)
  let R_r : ℝ := (1 + R₁a) / 2
  have hRr_gt1 : 1 < R_r := by dsimp [R_r]; linarith
  have hRr_lt : R_r < R₁a := by dsimp [R_r]; linarith
  have hg_sub_Ω : g_full '' ClosedD2 ⊆ Ω_star := by
    rintro _ ⟨u, hu, rfl⟩
    by_cases hle : ‖u‖ ≤ r_in
    · rw [hg_inner u (hle.trans_lt hRov_gt)]
      have hru : ‖r_in⁻¹ • u‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith)
      rw [discCoreMap4D_eq_core C_in4.disc ⟨r_in⁻¹ • u, mem_closedBall_zero_iff.mpr hru⟩]
      exact hCin4_Ω (p1bStep2_core_sub_framing C_in4 ⟨_, rfl⟩)
    · push Not at hle
      rw [hg_outer u hle.le ((mem_closedBall_zero_iff.mp hu).trans_lt hR₁a_gt1)]
      exact hUk_sub (hRaw_Onear u (by linarith) ((mem_closedBall_zero_iff.mp hu).trans_lt hR₁a_gt1)).1
  have hg_imm : ∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g_full u := by
    intro u hu
    by_cases hle : ‖u‖ ≤ r_in
    · have hev : g_full =ᶠ[𝓝 u] (fun w => discCoreMap4D C_in4.disc (r_in⁻¹ • w)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hle.trans_lt hRov_gt)))
          fun w hw => hg_inner w (mem_ball_zero_iff.mp hw)
      have he' : chartAt Euc4 (g_full u) ∘ g_full =ᶠ[𝓝 u]
          chartAt Euc4 (discCoreMap4D C_in4.disc (r_in⁻¹ • u)) ∘
            (fun w => discCoreMap4D C_in4.disc (r_in⁻¹ • w)) := by
        rw [hev.eq_of_nhds]; exact hev.fun_comp _
      have hru : r_in⁻¹ • u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
        exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
      have hbij := C_in4.bij_fderiv (⟨r_in⁻¹ • u, hru⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hdE : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C_in4.disc (r_in⁻¹ • u)) ∘
          C_in4.disc.extMap) (euc2ProdToEuc4 (r_in⁻¹ • u, 0)) :=
        (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
            (mem_chart_source Euc4 _))).comp _ C_in4.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      let incl : Euc2 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLM.comp ((r_in⁻¹ • ContinuousLinearMap.id ℝ Euc2).prod 0)
      have hincl_inj : Injective incl := fun a b hab => by
        have h1 : r_in⁻¹ • a = r_in⁻¹ • b := by
          simpa [incl, euc2ProdToEuc4CLM] using congrArg (fun z => (euc4ToEuc2Prod z).1) hab
        exact smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne') h1
      have hch : fderiv ℝ (chartAt Euc4 (discCoreMap4D C_in4.disc (r_in⁻¹ • u)) ∘
          fun w => discCoreMap4D C_in4.disc (r_in⁻¹ • w)) u =
          (fderiv ℝ (chartAt Euc4 (discCoreMap4D C_in4.disc (r_in⁻¹ • u)) ∘ C_in4.disc.extMap)
            (euc2ProdToEuc4 (r_in⁻¹ • u, 0))).comp incl :=
        (hdE.hasFDerivAt.comp u incl.hasFDerivAt).fderiv
      unfold IsManifoldImmersionAt; rw [he'.fderiv_eq, hch]
      exact hbij.1.comp hincl_inj
    · push Not at hle
      have huR : ‖u‖ < R₁a := (mem_closedBall_zero_iff.mp hu).trans_lt hR₁a_gt1
      have hev : g_full =ᶠ[𝓝 u] raw := Filter.eventually_of_mem
        (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hle, huR⟩)
        fun w hw => hg_outer w hw.1.le hw.2
      have he' : chartAt Euc4 (g_full u) ∘ g_full =ᶠ[𝓝 u] chartAt Euc4 (raw u) ∘ raw := by
        rw [hev.eq_of_nhds]; exact hev.fun_comp _
      unfold IsManifoldImmersionAt; rw [he'.fderiv_eq]
      exact hRaw_imm u (by linarith) (huR.trans (hR₁a_lt.trans hR₁_lt))
  have hg_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g_full g_full u v := by
    intro u hu v hv hne hEq
    obtain ⟨hu_lt, hv_lt⟩ := hg_dp_inner u hu v hv hne hEq
    have hevu : g_full =ᶠ[𝓝 u] (fun w => discCoreMap4D C_in4.disc (r_in⁻¹ • w)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hu_lt.trans hRov_gt)))
        fun w hw => hg_inner w (mem_ball_zero_iff.mp hw)
    have hevv : g_full =ᶠ[𝓝 v] (fun w => discCoreMap4D C_in4.disc (r_in⁻¹ • w)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hv_lt.trans hRov_gt)))
        fun w hw => hg_inner w (mem_ball_zero_iff.mp hw)
    have hru : r_in⁻¹ • u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
      exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
    have hrv : r_in⁻¹ • v ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]
      exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
    have hEq' : discCoreMap4D C_in4.disc (r_in⁻¹ • u) = discCoreMap4D C_in4.disc (r_in⁻¹ • v) := by
      rw [← hevu.eq_of_nhds, ← hevv.eq_of_nhds]; exact hEq
    have hbase := p1bStep2_transverse_smul (inv_ne_zero hrin_pos.ne') hCin4_core_cd
      (hCin4_tr _ hru _ hrv (fun h => hne (smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne') h)) hEq') hEq'
    dsimp only [IsManifoldTransverseAt]
    have hgu : chartAt Euc4 (g_full u) ∘ g_full =ᶠ[𝓝 u]
        chartAt Euc4 (discCoreMap4D C_in4.disc (r_in⁻¹ • u)) ∘
          (fun w => discCoreMap4D C_in4.disc (r_in⁻¹ • w)) := by
      rw [hevu.eq_of_nhds]; exact hevu.fun_comp _
    have hgv : chartAt Euc4 (g_full u) ∘ g_full =ᶠ[𝓝 v]
        chartAt Euc4 (discCoreMap4D C_in4.disc (r_in⁻¹ • u)) ∘
          (fun w => discCoreMap4D C_in4.disc (r_in⁻¹ • w)) := by
      rw [hevu.eq_of_nhds]; exact hevv.fun_comp _
    rw [hgu.fderiv_eq, hgv.fderiv_eq]; exact hbase
  have hg_fin : {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧ g_full p.1 = g_full p.2}.Finite := by
    let φ : ClosedD2 × ClosedD2 → Euc2 × Euc2 := fun p => (r_in • p.1.1, r_in • p.2.1)
    refine (hCin4_dpf.image φ).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, hne, hEq⟩
    obtain ⟨hu_lt, hv_lt⟩ := hg_dp_inner u hu v hv hne hEq
    let uc : ClosedD2 := ⟨r_in⁻¹ • u, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))⟩
    let vc : ClosedD2 := ⟨r_in⁻¹ • v, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))⟩
    refine ⟨(uc, vc), ⟨fun h => hne (smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne')
        (congrArg Subtype.val h)), ?_⟩,
      Prod.ext (show r_in • (r_in⁻¹ • u) = u by rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul])
        (show r_in • (r_in⁻¹ • v) = v by rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul])⟩
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
    change discCoreMap4D C_in4.disc (r_in⁻¹ • u) = discCoreMap4D C_in4.disc (r_in⁻¹ • v)
    rw [← hg_inner u (hu_lt.trans hRov_gt), ← hg_inner v (hv_lt.trans hRov_gt)]; exact hEq
  obtain ⟨b_fin, C_fin, R_fin, hRfin_gt1, hRfin_lt, hCfin_Ω, hCfin_ext0, hCfin_bijR,
      hCfin_dpo, hCfin_tr, hCfin_dpf⟩ :=
    p1bStep2_smoothCap_of_rel_core_matching_collar P.continuous_r OG.isClosed_obstacleWExt
      hΩ_o hΩ_ctrl Metric.isOpen_ball
      (fun u hu => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt hR₁a_gt1))
      hrin_pos hrin_lt1 hRr_gt1 hg_cd
      (fun u hu1 hu2 => hg_outer u hu1 (hu2.trans_lt hRr_lt))
      (fun u hu1 hu2 => hRaw_imm u (by linarith) (hu2.trans (hRr_lt.trans (hR₁a_lt.trans hR₁_lt))))
      (hRaw_inj.mono (show {u : Euc2 | r_in ≤ ‖u‖ ∧ ‖u‖ ≤ R_r} ⊆ {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀} from
        fun _ hu => ⟨by linarith [hu.1], hu.2.trans_lt (hRr_lt.trans (hR₁a_lt.trans hR₁_lt))⟩))
      hg_sub_Ω (hΩ_obs.mono_left hg_sub_Ω) hg_imm hg_tr hg_fin
      (fun u hu v hv hne hEq => let ⟨a, b⟩ := hg_dp_inner u hu v hv hne hEq; ⟨a.trans hrin_lt1, b.trans hrin_lt1⟩)
  have hCfin_nt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C_fin.disc u = discCoreMap4D C_fin.disc v →
      discCoreMap4D C_fin.disc u = discCoreMap4D C_fin.disc w → u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw h12 h13
    by_contra hnot; push Not at hnot
    have hg12 : g_full u = g_full v := by
      rw [← hCfin_ext0 u ((mem_closedBall_zero_iff.mp hu).trans hRfin_gt1.le),
          ← hCfin_ext0 v ((mem_closedBall_zero_iff.mp hv).trans hRfin_gt1.le)]; exact h12
    have hg13 : g_full u = g_full w := by
      rw [← hCfin_ext0 u ((mem_closedBall_zero_iff.mp hu).trans hRfin_gt1.le),
          ← hCfin_ext0 w ((mem_closedBall_zero_iff.mp hw).trans hRfin_gt1.le)]; exact h13
    obtain ⟨hu_lt, hv_lt⟩ := hg_dp_inner u hu v hv hnot.1 hg12
    obtain ⟨_, hw_lt⟩ := hg_dp_inner u hu w hw hnot.2.1 hg13
    have hru : r_in⁻¹ • u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
    have hrv : r_in⁻¹ • v ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
    have hrw : r_in⁻¹ • w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
    rw [hg_inner u (hu_lt.trans hRov_gt), hg_inner v (hv_lt.trans hRov_gt)] at hg12
    rw [hg_inner u (hu_lt.trans hRov_gt), hg_inner w (hw_lt.trans hRov_gt)] at hg13
    rcases hCin4_nt _ hru _ hrv _ hrw hg12 hg13 with he | he | he
    · exact hnot.1 (smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne') he)
    · exact hnot.2.1 (smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne') he)
    · exact hnot.2.2 (smul_right_injective Euc2 (inv_ne_zero hrin_pos.ne') he)
  refine ⟨b_fin, C_fin, r_in, R_fin, by linarith, hrin_lt1, hRfin_gt1,
    hRfin_lt.trans (hRr_lt.trans (hR₁a_lt.trans hR₁_lt)), hCfin_Ω, ?_,
    fun u hu1 hu2 => (hCfin_ext0 u hu2.le).trans (hg_outer u hu1.le (hu2.trans (hRfin_lt.trans hRr_lt))),
    fun u _ hu2 => hCfin_bijR u hu2.le,
    ⟨hCfin_dpo, hCfin_tr, hCfin_nt, hCfin_dpf⟩⟩
  intro u hu1
  change C_fin.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ _
  rw [hCfin_ext0 u (hu1.le.trans hRfin_gt1.le)]
  by_cases hle : ‖u‖ ≤ r_in
  · rw [hg_inner u (hle.trans_lt hRov_gt)]
    have hru : r_in⁻¹ • u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith))
    rw [discCoreMap4D_eq_core C_in4.disc ⟨r_in⁻¹ • u, hru⟩]
    exact hCin4_offBase _
  · push Not at hle
    rw [hg_outer u hle.le (hu1.trans hR₁a_gt1)]
    exact hRaw_offBase u (by linarith) hu1


end

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_clear_own_base
