import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_04A1_GuardBallSlideClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_04A2a_PushOneCap7AxisOnly4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Guard-Ball Per-Handle Batch `cap7_pos` Clearing (`FillTwist_04A2b`)
(`OAI_SwarmP1BDirect_Step3_FillTwist_04A2b_ClearHandleGuardBall4D`)

Upgrades `Close3A_04A2.close3A_clear_cap_off_handle_cap7Pos` to:
1. Allow `K_keep` to intersect `(dec.r₃ i₁ i₂).surface` inside one planar guard ball
   `ball z_guard r_guard ⊆ ball 0 1 ∩ r₃.sites.remainingPlane (closedDisk 2)` (protecting
   the entire `P₂` slot `closure W_h ⊇ S₁.closedCarrier`),
2. Allow `closure U_A2` to intersect `T6.Φ '' r₃_reg` (avoiding `T6.baseCarrier \ T6.Φ '' r₃_reg`
   and `closedBall z_guard r_guard`),
3. Accept the obstruction-free Stage-3 dual-sphere factory `hDS_r3` inside `U_A2` directly from
   `P1BStep3UniDualHandleSlot.split`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private ft02c2_rem34_sub_chart ft02c2_rem2_sub_rem34 from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C2_SurfaceClear4D
open private close3A_goodHits_of_disjoint close3A_exists_open_closure_disjoint
  close3A_thinNormal_into_open_with_collar close3A_cap_gp_preserved_by_diffeo from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A2_ClearOneCap7Pos4D

section ClearHandleGuardBall

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 3200000 in
/-- **Guard-Ball Per-Handle Batch Balanced Clearing (`p1bStep3_fillTwist_clear_cap_off_handle_cap7Pos_guardBall`)**. -/
theorem p1bStep3_fillTwist_clear_cap_off_handle_cap7Pos_guardBall
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (hCol_l : ∀ i₁' : dec.r₁.Outlet,
      Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁').support))
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {m : ℕ} (s : Fin m → T6.tower.Terminal)
    (hs_inj : Function.Injective s)
    (hs_handle : ∀ j : Fin m, (⟨(dec.terminalToSigma (s j)).1.1, (dec.terminalToSigma (s j)).1.2.1⟩ :
      Σ a₁ : dec.r₁.Outlet, (dec.r₂ a₁).Outlet) = ⟨i₁, i₂⟩)
    (G : ∀ j : Fin m, SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary (s j)) T6.Φ (T6.D_o (s j)) (T6.U_mod (s j)))
    (hG_fin : ∀ j₁ j₂ : Fin m,
      {p : ClosedD2 × ClosedD2 | (j₁, p.1) ≠ (j₂, p.2) ∧
        (G j₁).disc.disc.core p.1 = (G j₂).disc.disc.core p.2}.Finite)
    (hG_open_own : ∀ j : Fin m, ∀ u : Euc2, ‖u‖ < 1 →
      (G j).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.baseCarrier)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap P.orient C)
    (hC_disj_base : Disjoint (range C.disc.core) T6.baseCarrier)
    (hb_disj_base : Disjoint (range b.map) T6.baseCarrier)
    (hb_disj_G : ∀ j : Fin m, Disjoint (range b.map) (range (G j).disc.disc.core))
    {z_guard : ℂ} {r_guard : ℝ} (hrg_pos : 0 < r_guard)
    (hBg_rem2 : closedBall z_guard r_guard ⊆
      ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2))
    {K_keep Ω_sub1E Ω_W U_A2 Ω_all : Set M}
    (hKkeep_cpt : IsCompact K_keep)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hb_disj_Kkeep : Disjoint (range b.map) K_keep)
    (hKkeep_G_fin : ∀ j : Fin m, {u : ClosedD2 | (G j).disc.disc.core u ∈ K_keep}.Finite)
    (hKkeep_disj_h2_sdiff : Disjoint K_keep
      (T6.Φ '' (dec.h₂ i₁ i₂).support \
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
          ((dec.r₃ i₁ i₂).surface.sites.planeInclusion '' ball z_guard r_guard))))
    (hΩs_open : IsOpen Ω_sub1E)
    (hG_Ωs : ∀ j : Fin m, range (G j).disc.disc.core ⊆ Ω_sub1E)
    (hΩW_open : IsOpen Ω_W)
    (hΩW_h2 : T6.Φ '' (dec.h₂ i₁ i₂).support ⊆ Ω_W)
    (_hUA2_open : IsOpen U_A2)
    (hUA2_cl_disj_base_sdiff : Disjoint (closure U_A2)
      (T6.baseCarrier \
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.regularInterior)))
    (hUA2_disj_Bg : Disjoint U_A2
      (T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
        ((dec.r₃ i₁ i₂).surface.sites.planeInclusion '' closedBall z_guard r_guard))))
    (hUA2_cl_disj_G : ∀ j : Fin m, Disjoint (closure U_A2) (range (G j).disc.disc.core))
    (hUA2_cl_disj_C : Disjoint (closure U_A2) (range C.disc.core))
    (hUA2_cl_disj_b : Disjoint (closure U_A2) (range b.map))
    (hUA2_disj_Kkeep : Disjoint U_A2 K_keep)
    (hΩall_open : IsOpen Ω_all)
    (hC_open_Ωall : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all)
    (hΩs_sub_Ωall : Ω_sub1E ⊆ Ω_all)
    (hΩW_sub_Ωall : Ω_W ⊆ Ω_all)
    (hUA2_sub_Ωall : U_A2 ⊆ Ω_all)
    (hDS_r3 : ∀ (K_avoid : Set M),
      IsClosed K_avoid →
      Disjoint K_avoid U_A2 →
      ∀ N : ℕ,
        Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt
          (dec.r₃ i₁ i₂).surface T6.Φ U_A2 K_avoid N)) :
    ∃ C_out : SmoothCap4D b,
      C_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all ∧
      range C_out.disc.core ⊆ range C.disc.framing ∪ Ω_sub1E ∪ Ω_W ∪ U_A2 ∧
      P1BStep2GenericCap P.orient C_out ∧
      discSelfInterSignSum P.orient C_out.disc = discSelfInterSignSum P.orient C.disc ∧
      ((C_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ j : Fin m, Disjoint (range C_out.disc.core) (range (G j).disc.disc.core)) ∧
      Disjoint (range C_out.disc.core) T6.baseCarrier ∧
      Disjoint (range C_out.disc.core) K_keep := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  let r₁ := dec.r₁
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  have hT_sub_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
  have ha₁ : (Tower.attach r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have hsub_h1 : (dec.h₁ i₁).support ⊆ T6.tower.support := congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
  have hsub_h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support := congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂
  have hR3_sub_h2 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support := congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ r₃.body.trans (Tower.stage _)
  have hR3_T : r₃.surface.image ⊆ T6.tower.support := (hR3_sub_h2.trans hsub_h2).trans hsub_h1
  have hR3_W : r₃.surface.image ⊆ T6.W := hR3_T.trans hT_sub_W
  have hR3_ΩW : T6.Φ '' r₃.surface.image ⊆ Ω_W := (image_mono hR3_sub_h2).trans hΩW_h2
  have hBase_cpt : IsCompact T6.baseCarrier := p1bStep3_t6_baseCarrier_isCompact T6
  have hGall_cpt : IsCompact (⋃ j : Fin m, range (G j).disc.disc.core) :=
    isCompact_iUnion fun j => isCompact_range (G j).disc.disc.core.continuous
  -- Guard ball `K_guard ⊆ T6.Φ '' r₃_reg`:
  have hBg_src : closedBall z_guard r_guard ⊆ r₃.surface.sites.planeChartSource := fun z hz =>
    ft02c2_rem34_sub_chart r₃.surface.sites (ft02c2_rem2_sub_rem34 r₃.surface.sites (hBg_rem2 hz).2)
  have hBg_reg : r₃.surface.sites.planeInclusion '' closedBall z_guard r_guard ⊆ r₃.surface.sites.regularInterior := by
    rintro _ ⟨z, hz, rfl⟩
    have hsrc := hBg_src hz
    exact ⟨(r₃.surface.sites.planeInclusion_mem_interior_iff hsrc).mpr (mem_ball_zero_iff.mp (hBg_rem2 hz).1),
      r₃.surface.sites.planeInclusion_not_mem_axisCircles hsrc⟩
  let K_guard : Set M := T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' closedBall z_guard r_guard))
  have hKguard_cpt : IsCompact K_guard :=
    (((isCompact_closedBall z_guard r_guard).image_of_continuousOn
      (r₃.surface.sites.diffeoOn_planeInclusion.cont.mono hBg_src)).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono (hBg_reg.trans fun _ hx => hx.1.1))).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono (hBg_reg.trans fun _ hx => hx.1.1)).trans hR3_W))
  have hKguard_sub_r3Reg : K_guard ⊆ T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) :=
    image_mono (image_mono hBg_reg)
  have hKguard_sub_base : K_guard ⊆ T6.baseCarrier := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact Or.inl ⟨_, Or.inl (hR3_T (mem_image_of_mem _ (hBg_reg hx).1.1)), rfl⟩
  -- Helper: any subset of `T6.tower.support` disjoint from `r₃_reg` has `T6.Φ`-image disjoint from `r₃_reg`, `ball z_guard`, `K_guard`:
  have hDisj_of_r3Reg : ∀ {S_t : Set complexTwoSpace}, S_t ⊆ T6.tower.support →
      Disjoint S_t (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) →
      Disjoint (T6.Φ '' S_t) (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
    intro S_t hSt hD; rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, hEq⟩
    have hzx := T6.injective (hT_sub_W (hSt hz)) (hR3_W (mem_image_of_mem _ hx.1.1)) hEq.symm
    exact disjoint_left.mp hD hz (hzx ▸ ⟨x, hx, rfl⟩)
  -- Open neighborhood `O_bdy ⊇ range b.map` with `closure O_bdy` disjoint from `T6.baseCarrier ∪ ⋃ j, range (G j).core`!
  obtain ⟨O_bdy, hObdy_o, hObdy_bdy, hObdy_disj⟩ :=
    close3A_exists_open_closure_disjoint (isCompact_range b.isEmbedding.continuous)
      (hBase_cpt.isClosed.union hGall_cpt.isClosed)
      (Disjoint.union_right hb_disj_base (disjoint_iUnion_right.mpr hb_disj_G))
  -- Step 1: Thin `C` into `(K_keep ∪ T6.baseCarrier ∪ closure U_A2)ᶜ`, then put in simultaneous GP with `G 0..m-1`!
  let K_pre : Set M := K_keep ∪ T6.baseCarrier ∪ closure U_A2
  have hKpre_cl : IsClosed K_pre := (hKkeep_cpt.isClosed.union hBase_cpt.isClosed).union isClosed_closure
  have hC_disj_Kpre : Disjoint (range C.disc.core) K_pre :=
    (hC_disj_Kkeep.union_right hC_disj_base).union_right hUA2_cl_disj_C.symm
  have hb_disj_Kpre : Disjoint (range b.map) K_pre :=
    (hb_disj_Kkeep.union_right hb_disj_base).union_right hUA2_cl_disj_b.symm
  obtain ⟨C₀, hC₀_V, hC₀_sub, hC₀_open_sub, hC₀_core, hC₀_cm, hC₀_col⟩ :=
    close3A_thinNormal_into_open_with_collar C hKpre_cl.isOpen_compl
      hC_disj_Kpre.subset_compl_right hb_disj_Kpre.subset_compl_right
  have hEq_cm : discCoreMap4D C₀.disc = discCoreMap4D C.disc := funext hC₀_cm
  have hC₀_gen : P1BStep2GenericCap P.orient C₀ :=
    ⟨by simpa only [hC₀_cm] using hGen.dp_open,
     hEq_cm.symm ▸ hGen.transverse,
     by simpa only [hC₀_cm] using hGen.no_triple,
     by simpa only [hC₀_core] using hGen.dp_fin⟩
  have hC₀_si : discSelfInterSignSum P.orient C₀.disc = discSelfInterSignSum P.orient C.disc :=
    (fab2_selfInterSignSum_eq_of_engine_equiv P.orient hGen.dp_fin hC₀_gen.dp_fin
      (Equiv.subtypeEquivRight fun p => by
        change (p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2) ↔
          (p.1 ≠ p.2 ∧ C₀.disc.core p.1 = C₀.disc.core p.2)
        simp only [hC₀_core])
      (fun p => by simp only [hEq_cm]; rfl)).symm
  have hC₀_disj_Gbdy : ∀ j : Fin m,
      Disjoint (range C₀.disc.core) ((G j).disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1}) := fun j => by
    rw [p1bStep3_outletDisk_core_bdy_eq (G j)]
    have hcore_eq : range C₀.disc.core = range C.disc.core := by ext y; simp [hC₀_core]
    rw [hcore_eq]
    exact hC_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (T6.tower.outlet_subset (s j) hz), rfl⟩)
  have hC₀bdy_disj_G : ∀ j : Fin m,
      Disjoint (C₀.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1}) (range (G j).disc.disc.core) := fun j =>
    (hb_disj_G j).mono_left (by
      rintro _ ⟨u, hu1, rfl⟩
      let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact ⟨pa, (C₀.disc.agrees_boundary pa).symm⟩)
  obtain ⟨C₁, hC₁_sub, hC₁_open_sub, hC₁_gen, hC₁_si, hC₁_col, hC₁G_fin, hC₁G_tr, hC₁G_sC, hC₁G_sG, hC₁G_no3⟩ :=
    close3A_cap_genPos_against_fin_caps P.orient C₀ hC₀_gen (fun j => (G j).disc) hG_fin
      hC₀_disj_Gbdy hC₀bdy_disj_G
  have hC₁_disj_Kpre : Disjoint (range C₁.disc.core) K_pre :=
    Set.disjoint_left.mpr fun _ hx hK =>
      hC₀_V (hC₁_sub (C₁.disc.range_core_subset hx)) hK
  have hC₁_open_Ωall : C₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all :=
    (hC₁_open_sub.trans hC₀_open_sub).trans hC_open_Ωall
  have hC₁_core_sub : range C₁.disc.core ⊆ range C.disc.framing :=
    C₁.disc.range_core_subset.trans (hC₁_sub.trans hC₀_sub)
  have hTerm_in_stage6 : ∀ u : T6.tower.Terminal,
      let σ := dec.terminalToSigma u
      (T6.tower.terminalBoundary u).support = ((dec.stage6 σ.1).outletCircle σ.2).support := by
    intro u; dsimp only
    have hu_eq : u = dec.terminalToSigma.symm (dec.terminalToSigma u) := (dec.terminalToSigma.symm_apply_apply u).symm
    conv_lhs => rw [hu_eq, dec.terminalBoundary_symm]
    rcases dec.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    have ha2' : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
    have ha3' : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha2'.sub a₂
    have ha4' : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
    have ha5' : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
    have ha6' : (Tower.attach (dec.r₆ a₁ a₂ a₃ a₄ a₅) (dec.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha5'.sub a₅
    exact (ha6'.entry ao).framedCircle_image_eq
  have hTerm_sub_h2 : ∀ j : Fin m, (T6.tower.terminalBoundary (s j)).support ⊆ (dec.h₂ i₁ i₂).support := by
    intro j; rw [hTerm_in_stage6 (s j)]
    have hh := hs_handle j
    rcases hσ : dec.terminalToSigma (s j) with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    rw [hσ] at hh; dsimp only at hh; cases hh
    dsimp only [SixLevelTowerDecomp.stage6]
    have h65 : (dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.image ⊆ (dec.h₅ i₁ i₂ a₃ a₄ a₅).support :=
      congrArg Tower.support (dec.eq₆ i₁ i₂ a₃ a₄ a₅) ▸ (dec.r₆ i₁ i₂ a₃ a₄ a₅).body.trans (Tower.stage _)
    have h54 : (dec.h₅ i₁ i₂ a₃ a₄ a₅).support ⊆ (dec.h₄ i₁ i₂ a₃ a₄).support :=
      congrArg Tower.support (dec.eq₅ i₁ i₂ a₃ a₄) ▸ Tower.child_subset _ a₅
    have h43 : (dec.h₄ i₁ i₂ a₃ a₄).support ⊆ (dec.h₃ i₁ i₂ a₃).support :=
      congrArg Tower.support (dec.eq₄ i₁ i₂ a₃) ▸ Tower.child_subset _ a₄
    have h32 : (dec.h₃ i₁ i₂ a₃).support ⊆ (dec.h₂ i₁ i₂).support :=
      congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ a₃
    exact (((((dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans sdiff_subset).trans h65).trans h54).trans (h43.trans h32)
  have hTerm_disj_target : ∀ j j₀ : Fin m,
      let σ₀ := dec.terminalToSigma (s j₀)
      let r6₀ := dec.r₆ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1 σ₀.1.2.2.2.2
      let r5₀ := dec.r₅ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1
      let r4₀ := dec.r₄ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1
      Disjoint (T6.tower.terminalBoundary (s j)).support
        (r6₀.surface.parametrization '' r6₀.surface.sites.regularInterior) ∧
      Disjoint (T6.tower.terminalBoundary (s j)).support
        (r5₀.surface.image ∪ r4₀.surface.image ∪ r₃.surface.image) := by
    intro j j₀; dsimp only
    rw [hTerm_in_stage6 (s j)]
    have hh := hs_handle j; have hh0 := hs_handle j₀
    rcases hσ : dec.terminalToSigma (s j) with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    rcases hσ0 : dec.terminalToSigma (s j₀) with ⟨⟨b₁, b₂, b₃, b₄, b₅⟩, bo⟩
    rw [hσ] at hh; rw [hσ0] at hh0; dsimp only at hh hh0; cases hh; cases hh0
    dsimp only [SixLevelTowerDecomp.stage6]
    have ha4a : (Tower.attach (dec.r₄ i₁ i₂ a₃) (dec.h₄ i₁ i₂ a₃)).Admissible := dec.eq₄ i₁ i₂ a₃ ▸ ha₃.sub a₃
    have ha5a : (Tower.attach (dec.r₅ i₁ i₂ a₃ a₄) (dec.h₅ i₁ i₂ a₃ a₄)).Admissible := dec.eq₅ i₁ i₂ a₃ a₄ ▸ ha4a.sub a₄
    have h_int5 : ((dec.r₆ i₁ i₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (dec.h₅ i₁ i₂ a₃ a₄ a₅).interiorSupport :=
      ((dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
        (subset_union_left.trans (congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
    have h_int4 : (dec.h₅ i₁ i₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₄ i₁ i₂ a₃ a₄).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ a₃ a₄) ▸ ((dec.h₅ i₁ i₂ a₃ a₄ a₅).nostrict.trans (ha5a.inside a₅))
    have h_int3 : (dec.h₄ i₁ i₂ a₃ a₄).interiorSupport ⊆ (dec.h₃ i₁ i₂ a₃).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ a₃) ▸ ((dec.h₄ i₁ i₂ a₃ a₄).nostrict.trans (ha4a.inside a₄))
    have hR4b_h3 : (dec.r₄ i₁ i₂ b₃).surface.image ⊆ (dec.h₃ i₁ i₂ b₃).support :=
      congrArg Tower.support (dec.eq₄ i₁ i₂ b₃) ▸ (dec.r₄ i₁ i₂ b₃).body.trans (Tower.stage _)
    have hR5b_h4 : (dec.r₅ i₁ i₂ b₃ b₄).surface.image ⊆ (dec.h₄ i₁ i₂ b₃ b₄).support :=
      congrArg Tower.support (dec.eq₅ i₁ i₂ b₃ b₄) ▸ (dec.r₅ i₁ i₂ b₃ b₄).body.trans (Tower.stage _)
    have hR6b_h5 : (dec.r₆ i₁ i₂ b₃ b₄ b₅).surface.image ⊆ (dec.h₅ i₁ i₂ b₃ b₄ b₅).support :=
      congrArg Tower.support (dec.eq₆ i₁ i₂ b₃ b₄ b₅) ▸ (dec.r₆ i₁ i₂ b₃ b₄ b₅).body.trans (Tower.stage _)
    have hh5b_h4 : (dec.h₅ i₁ i₂ b₃ b₄ b₅).support ⊆ (dec.h₄ i₁ i₂ b₃ b₄).support :=
      congrArg Tower.support (dec.eq₅ i₁ i₂ b₃ b₄) ▸ Tower.child_subset _ b₅
    have hh4b_h3 : (dec.h₄ i₁ i₂ b₃ b₄).support ⊆ (dec.h₃ i₁ i₂ b₃).support :=
      congrArg Tower.support (dec.eq₄ i₁ i₂ b₃) ▸ Tower.child_subset _ b₄
    have hReg_sub : (dec.r₆ i₁ i₂ b₃ b₄ b₅).surface.parametrization '' (dec.r₆ i₁ i₂ b₃ b₄ b₅).surface.sites.regularInterior ⊆
        (dec.r₆ i₁ i₂ b₃ b₄ b₅).surface.image := image_mono (by exact fun _ hx => hx.1.1)
    refine ⟨?_, ?_⟩
    · by_cases h3 : a₃ = b₃
      · subst h3
        by_cases h4 : a₄ = b₄
        · subst h4
          by_cases h5 : a₅ = b₅
          · subst h5
            rw [disjoint_left]; rintro _ hmem ⟨x, hx_reg, rfl⟩
            rw [TowerStage.outletCircle, ((dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.outgoingBoundary ao.1).image_eq_range_circle] at hmem
            obtain ⟨v, hv⟩ := hmem
            rw [(dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.circle_outgoingBoundary ao.1] at hv
            have hxx := (dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.embeddingOn_parametrization.injOn hx_reg.1.1
              ((dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.sites.axisCircles_subset_interior
                ((dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.sites.generatingCircle_axisCircles ao.1.1.2 ao.1.2 v)).1 hv.symm
            exact hx_reg.2 (hxx ▸ (dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.sites.generatingCircle_axisCircles ao.1.1.2 ao.1.2 v)
          · exact (ha5a.sibling_interior_disjoint h5).mono h_int5 (hReg_sub.trans hR6b_h5)
        · exact (ha4a.sibling_interior_disjoint h4).mono (h_int5.trans h_int4) (hReg_sub.trans (hR6b_h5.trans hh5b_h4))
      · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3)
          (hReg_sub.trans ((hR6b_h5.trans hh5b_h4).trans hh4b_h3))
    · refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ((ha₃.interior_disjoint a₃).mono ((h_int5.trans h_int4).trans h_int3) r₃.body)
      · by_cases h3 : a₃ = b₃
        · subst h3
          by_cases h4 : a₄ = b₄
          · subst h4; exact (ha5a.interior_disjoint a₅).mono h_int5 (dec.r₅ i₁ i₂ a₃ a₄).body
          · exact (ha4a.sibling_interior_disjoint h4).mono (h_int5.trans h_int4) hR5b_h4
        · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) (hR5b_h4.trans hh4b_h3)
      · by_cases h3 : a₃ = b₃
        · subst h3; exact (ha4a.interior_disjoint a₄).mono (h_int5.trans h_int4) (dec.r₄ i₁ i₂ a₃).body
        · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) hR4b_h3
  -- Every child `dec.h₃ i₁ i₂ i₃` and `r₃.axisCircles` is disjoint from `r₃_reg`!
  have hKids3_disj_r3Reg : Disjoint (⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support)
      (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro z hz ⟨x, hx_reg, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    have hct : r₃.surface.parametrization x ∈ (dec.h₃ i₁ i₂ j).attachingBoundary.support :=
      ha₃.contact j ▸ ⟨r₃.body (mem_image_of_mem _ hx_reg.1.1), hj⟩
    rw [(ha₃.entry j).framedCircle_image_eq, (r₃.outletCircle j).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₃.surface.parametrization x =
        r₃.surface.parametrization (r₃.surface.sites.generatingCircle j.1.1.1 j.1.2 v) := by
      rw [← hv, TowerStage.outletCircle, r₃.surface.circle_outgoingBoundary j.1]; rfl
    have hxx := r₃.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₃.surface.sites.axisCircles_subset_interior (r₃.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)).1 hax
    exact hx_reg.2 (hxx ▸ r₃.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)
  have hR3ax_disj_r3Reg : Disjoint (r₃.surface.parametrization '' r₃.surface.sites.axisCircles)
      (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨x, hx_reg, hEq⟩
    have hax := r₃.surface.embeddingOn_parametrization.injOn
      (r₃.surface.sites.axisCircles_subset_interior ha).1 hx_reg.1.1 hEq.symm
    exact hx_reg.2 (hax ▸ ha)
  have hR3ax_sub_h2 : r₃.surface.parametrization '' r₃.surface.sites.axisCircles ⊆ (dec.h₂ i₁ i₂).support :=
    (image_mono fun _ h => (r₃.surface.sites.axisCircles_subset_interior h).1).trans hR3_sub_h2
  have hGall_disj_r3Reg : Disjoint (⋃ j : Fin m, range (G j).disc.disc.core)
      (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
    refine disjoint_iUnion_left.mpr fun j => Set.disjoint_left.mpr ?_
    rintro _ ⟨u, rfl⟩ ⟨_, ⟨x, hx_reg, rfl⟩, hEq⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hcore : (G j).disc.disc.core u = (G j).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        ((G j).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own j u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨_, Or.inl (hR3_T (mem_image_of_mem _ hx_reg.1.1)), rfl⟩)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : T6.Φ (r₃.surface.parametrization x) ∈ T6.Φ '' (T6.tower.terminalBoundary (s j)).support := by
        rw [← p1bStep3_outletDisk_core_bdy_eq (G j)]; exact hEq ▸ ⟨u, hu1, rfl⟩
      obtain ⟨w, hw, hwEq⟩ := hmem
      have hwx := T6.injective (hT_sub_W (T6.tower.outlet_subset (s j) hw))
        (hR3_W (mem_image_of_mem _ hx_reg.1.1)) hwEq
      exact disjoint_left.mp (hTerm_disj_target j j).2 hw (Or.inr (hwx ▸ mem_image_of_mem _ hx_reg.1.1))
  -- Step 2: Push `G 0, ..., G (m - 1)` down to `r₃` one by one without touching `closure U_A2` or `K_guard`!
  have hLoop : ∀ k : ℕ, k ≤ m →
      ∃ C_k : SmoothCap4D b,
        C_k.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all ∧
        range C_k.disc.core ⊆ range C.disc.framing ∪ Ω_sub1E ∪ Ω_W ∧
        P1BStep2GenericCap P.orient C_k ∧
        discSelfInterSignSum P.orient C_k.disc = discSelfInterSignSum P.orient C.disc ∧
        ((C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_k.disc.core) K_keep ∧
        Disjoint (range C_k.disc.core) (closure U_A2) ∧
        Disjoint (range C_k.disc.core) K_guard ∧
        Disjoint (range C_k.disc.core) (T6.baseCarrier \ T6.Φ '' r₃.surface.image) ∧
        P1BStep2GoodSurfaceHits P.orient C_k r₃.surface T6.Φ ∧
        (∀ j : Fin m, j.1 < k → Disjoint (range C_k.disc.core) (range (G j).disc.disc.core)) ∧
        (∀ j : Fin m, k ≤ j.1 →
          {p : ClosedD2 × ClosedD2 | C_k.disc.core p.1 = (G j).disc.disc.core p.2}.Finite ∧
          (∀ x y : ClosedD2, C_k.disc.core x = (G j).disc.disc.core y →
            ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
            manifoldTransverseSign4D P.orient (discCoreMap4D C_k.disc) (discCoreMap4D (G j).disc.disc) x.1 y.1 ≠ 0) ∧
          (∀ x y : ClosedD2, C_k.disc.core x = (G j).disc.disc.core y →
            ∀ v : ClosedD2, C_k.disc.core v = C_k.disc.core x → v = x) ∧
          (∀ x y : ClosedD2, C_k.disc.core x = (G j).disc.disc.core y →
            ∀ w : ClosedD2, (G j).disc.disc.core w = (G j).disc.disc.core y → w = y) ∧
          (∀ j' : Fin m, j' ≠ j →
            Disjoint (range C_k.disc.core ∩ range (G j).disc.disc.core) (range (G j').disc.disc.core))) := by
    intro k; induction k with
    | zero =>
      intro _
      have hC₁_disj_base : Disjoint (range C₁.disc.core) T6.baseCarrier :=
        hC₁_disj_Kpre.mono_right (subset_union_right.trans subset_union_left)
      refine ⟨C₁, hC₁_open_Ωall, hC₁_core_sub.trans (subset_union_left.trans subset_union_left),
        hC₁_gen, hC₁_si.trans hC₀_si, hC₁_col.trans hC₀_col,
        hC₁_disj_Kpre.mono_right (subset_union_left.trans subset_union_left),
        hC₁_disj_Kpre.mono_right subset_union_right,
        hC₁_disj_base.mono_right hKguard_sub_base,
        hC₁_disj_base.mono_right sdiff_subset,
        close3A_goodHits_of_disjoint C₁ r₃.surface T6.Φ
          (hC₁_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR3_T hz), rfl⟩)),
        fun _ h => (Nat.not_lt_zero _ h).elim,
        fun j _ => ⟨hC₁G_fin j, hC₁G_tr j, hC₁G_sC j, hC₁G_sG j, fun j' hne => hC₁G_no3 j j' hne.symm⟩⟩
    | succ k ih =>
      intro hkle
      obtain ⟨C_k, hCk_fr, hCk_co, hCk_gen, hCk_si, hCk_col, hCk_Kkeep, hCk_UA2, hCk_guard, hCk_base, hCk_r3,
          hCk_done, hCk_rem⟩ := ih (Nat.le_of_succ_le hkle)
      let j₀ : Fin m := ⟨k, hkle⟩
      obtain ⟨hCG0_fin, hCG0_tr, hCG0_sC, hCG0_sG, hCG0_no3⟩ := hCk_rem j₀ le_rfl
      let K_other_G : Set M := ⋃ (j : Fin m) (_ : j ≠ j₀), range (G j).disc.disc.core
      have hKoth_cl : IsClosed K_other_G :=
        (isCompact_iUnion fun j => isCompact_iUnion fun _ => isCompact_range (G j).disc.disc.core.continuous).isClosed
      let K_prot : Set M := K_keep ∪ closure U_A2 ∪ K_guard ∪ K_other_G
      have hKprot_cl : IsClosed K_prot :=
        ((hKkeep_cpt.isClosed.union isClosed_closure).union hKguard_cpt.isClosed).union hKoth_cl
      have hG0_disj_Kguard : Disjoint (range (G j₀).disc.disc.core) K_guard :=
        hGall_disj_r3Reg.mono (subset_iUnion (fun j => range (G j).disc.disc.core) j₀) hKguard_sub_r3Reg
      have hKprot_G_fin : {u : ClosedD2 | (G j₀).disc.disc.core u ∈ K_prot}.Finite := by
        have hsub : {u : ClosedD2 | (G j₀).disc.disc.core u ∈ K_prot} ⊆
            {u : ClosedD2 | (G j₀).disc.disc.core u ∈ K_keep} ∪
              ⋃ (j : Fin m) (_ : j ≠ j₀), Prod.fst '' {p : ClosedD2 × ClosedD2 |
                (j₀, p.1) ≠ (j, p.2) ∧ (G j₀).disc.disc.core p.1 = (G j).disc.disc.core p.2} := by
          intro u hu
          rcases hu with ((hK | hU) | hBg) | hO
          · exact Or.inl hK
          · exact (disjoint_left.mp (hUA2_cl_disj_G j₀) hU ⟨u, rfl⟩).elim
          · exact (disjoint_left.mp hG0_disj_Kguard ⟨u, rfl⟩ hBg).elim
          · obtain ⟨j, hne, ⟨w, hw⟩⟩ := mem_iUnion₂.mp hO
            exact Or.inr (mem_iUnion₂.mpr ⟨j, hne, ⟨(u, w), ⟨fun h => hne (congrArg Prod.fst h).symm, hw.symm⟩, rfl⟩⟩)
        exact ((hKkeep_G_fin j₀).union (finite_iUnion fun j => finite_iUnion fun _ => (hG_fin j₀ j).image Prod.fst)).subset hsub
      have hCG0_disj_Kprot : Disjoint (range C_k.disc.core ∩ range (G j₀).disc.disc.core) K_prot := by
        rw [disjoint_union_right, disjoint_union_right, disjoint_union_right]
        exact ⟨⟨⟨hCk_Kkeep.mono_left inter_subset_left, hCk_UA2.mono_left inter_subset_left⟩,
          hCk_guard.mono_left inter_subset_left⟩,
          disjoint_iUnion₂_right.mpr fun j hne => hCG0_no3 j hne⟩
      have hG_disj_sBdy_other : ∀ j : Fin m, j ≠ j₀ →
          Disjoint (range (G j).disc.disc.core) (T6.Φ '' (T6.tower.terminalBoundary (s j₀)).support) := by
        intro j hne; rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
        by_cases hu : ‖(u : Euc2)‖ < 1
        · have hcore : (G j).disc.disc.core u = (G j).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
            ((G j).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          exact hG_open_own j u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (T6.tower.outlet_subset (s j₀) hz), rfl⟩)
        · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
          have hmem : T6.Φ z ∈ T6.Φ '' (T6.tower.terminalBoundary (s j)).support := by
            rw [← p1bStep3_outletDisk_core_bdy_eq (G j)]; exact hEq ▸ ⟨u, hu1, rfl⟩
          obtain ⟨w, hw, hwEq⟩ := hmem
          have hwz := T6.injective (hT_sub_W (T6.tower.outlet_subset (s j) hw))
            (hT_sub_W (T6.tower.outlet_subset (s j₀) hz)) hwEq
          exact disjoint_left.mp (p1bStep3_terminalBoundary_pw T6.admissible T6.levels T6.uncapped_nonempty
            (fun h => hne (hs_inj h))) (hwz ▸ hw) hz
      -- Every `sBdy j₀`, `r₆(s j₀)_reg`, `r₅(s j₀)`, `r₄(s j₀)` lives inside `⋃ j, (dec.h₃ i₁ i₂ j).support`, hence disjoint from `r₃_reg`!
      have hSub_kids3 :
          let σ₀ := dec.terminalToSigma (s j₀)
          let r6₀ := dec.r₆ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1 σ₀.1.2.2.2.2
          let r5₀ := dec.r₅ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1
          let r4₀ := dec.r₄ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1
          (T6.tower.terminalBoundary (s j₀)).support ⊆ (⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support) ∧
          (r6₀.surface.parametrization '' r6₀.surface.sites.regularInterior) ⊆ (⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support) ∧
          (r5₀.surface.image ∪ r4₀.surface.image) ⊆ (⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support) := by
        dsimp only
        rw [hTerm_in_stage6 (s j₀)]
        have hh0 := hs_handle j₀
        rcases hσ0 : dec.terminalToSigma (s j₀) with ⟨⟨b₁, b₂, b₃, b₄, b₅⟩, bo⟩
        rw [hσ0] at hh0; dsimp only at hh0; cases hh0
        dsimp only [SixLevelTowerDecomp.stage6]
        have h65 : (dec.r₆ i₁ i₂ b₃ b₄ b₅).surface.image ⊆ (dec.h₅ i₁ i₂ b₃ b₄ b₅).support :=
          congrArg Tower.support (dec.eq₆ i₁ i₂ b₃ b₄ b₅) ▸ (dec.r₆ i₁ i₂ b₃ b₄ b₅).body.trans (Tower.stage _)
        have h54 : (dec.h₅ i₁ i₂ b₃ b₄ b₅).support ⊆ (dec.h₄ i₁ i₂ b₃ b₄).support :=
          congrArg Tower.support (dec.eq₅ i₁ i₂ b₃ b₄) ▸ Tower.child_subset _ b₅
        have h43 : (dec.h₄ i₁ i₂ b₃ b₄).support ⊆ (dec.h₃ i₁ i₂ b₃).support :=
          congrArg Tower.support (dec.eq₄ i₁ i₂ b₃) ▸ Tower.child_subset _ b₄
        have hR5 : (dec.r₅ i₁ i₂ b₃ b₄).surface.image ⊆ (dec.h₄ i₁ i₂ b₃ b₄).support :=
          congrArg Tower.support (dec.eq₅ i₁ i₂ b₃ b₄) ▸ (dec.r₅ i₁ i₂ b₃ b₄).body.trans (Tower.stage _)
        have hR4 : (dec.r₄ i₁ i₂ b₃).surface.image ⊆ (dec.h₃ i₁ i₂ b₃).support :=
          congrArg Tower.support (dec.eq₄ i₁ i₂ b₃) ▸ (dec.r₄ i₁ i₂ b₃).body.trans (Tower.stage _)
        have h3u : (dec.h₃ i₁ i₂ b₃).support ⊆ ⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support :=
          subset_iUnion (fun j => (dec.h₃ i₁ i₂ j).support) b₃
        exact ⟨((((dec.r₆ i₁ i₂ b₃ b₄ b₅).surface.outgoingBoundary_subset_interior bo.1).trans sdiff_subset).trans
            ((h65.trans h54).trans h43)).trans h3u,
          ((image_mono (by exact fun _ hx => hx.1.1)).trans ((h65.trans h54).trans h43)).trans h3u,
          (union_subset (hR5.trans h43) hR4).trans h3u⟩
      have hKids3_sub_h2 : (⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support) ⊆ (dec.h₂ i₁ i₂).support :=
        iUnion_subset fun j => congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ j
      have hKids3_sub_T : (⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support) ⊆ T6.tower.support :=
        (hKids3_sub_h2.trans hsub_h2).trans hsub_h1
      have hKids3_disj_r3Reg_M : Disjoint (T6.Φ '' (⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support))
          (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) :=
        hDisj_of_r3Reg hKids3_sub_T hKids3_disj_r3Reg
      have hR3ax_disj_r3Reg_M : Disjoint (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.axisCircles))
          (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) :=
        hDisj_of_r3Reg ((hR3ax_sub_h2.trans hsub_h2).trans hsub_h1) hR3ax_disj_r3Reg
      have hBall_sub_r3Reg_M :
          T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' ball z_guard r_guard)) ⊆
            T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) :=
        (image_mono (image_mono (image_mono ball_subset_closedBall))).trans hKguard_sub_r3Reg
      have hKids3_disj_Kkeep : Disjoint K_keep (T6.Φ '' (⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support)) :=
        hKkeep_disj_h2_sdiff.mono_right
          (show T6.Φ '' (⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support) ⊆
              T6.Φ '' (dec.h₂ i₁ i₂).support \
                T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' ball z_guard r_guard)) from
            fun y hy => ⟨image_mono hKids3_sub_h2 hy, fun hB => disjoint_left.mp hKids3_disj_r3Reg_M hy (hBall_sub_r3Reg_M hB)⟩)
      have hKids3_disj_UA2 : Disjoint (closure U_A2) (T6.Φ '' (⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support)) :=
        hUA2_cl_disj_base_sdiff.mono_right
          (show T6.Φ '' (⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support) ⊆
              T6.baseCarrier \ T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) from
            fun y hy => ⟨by rcases hy with ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hKids3_sub_T hz), rfl⟩,
              fun hR => disjoint_left.mp hKids3_disj_r3Reg_M hy hR⟩)
      have hKprot_disj_sBdy : Disjoint K_prot (T6.Φ '' (T6.tower.terminalBoundary (s j₀)).support) := by
        rw [disjoint_union_left, disjoint_union_left, disjoint_union_left]
        refine ⟨⟨⟨hKids3_disj_Kkeep.mono_right (image_mono hSub_kids3.1),
          hKids3_disj_UA2.mono_right (image_mono hSub_kids3.1)⟩,
          hKids3_disj_r3Reg_M.symm.mono hKguard_sub_r3Reg (image_mono hSub_kids3.1)⟩,
          disjoint_iUnion₂_left.mpr hG_disj_sBdy_other⟩
      have hG_disj_r6_r345 : ∀ j : Fin m,
          let σ₀ := dec.terminalToSigma (s j₀)
          let r6₀ := dec.r₆ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1 σ₀.1.2.2.2.2
          let r5₀ := dec.r₅ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1
          let r4₀ := dec.r₄ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1
          Disjoint (range (G j).disc.disc.core) (T6.Φ '' (r6₀.surface.parametrization '' r6₀.surface.sites.regularInterior)) ∧
          Disjoint (range (G j).disc.disc.core) (T6.Φ '' (r5₀.surface.image ∪ r4₀.surface.image ∪
            (r₃.surface.parametrization '' r₃.surface.sites.axisCircles))) := by
        intro j; dsimp only
        obtain ⟨hd6, hd345⟩ := hTerm_disj_target j j₀
        have hlift : ∀ {S_t : Set complexTwoSpace}, S_t ⊆ (dec.h₂ i₁ i₂).support →
            Disjoint (T6.tower.terminalBoundary (s j)).support S_t →
            Disjoint (range (G j).disc.disc.core) (T6.Φ '' S_t) := by
          intro S_t hSt hD; rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
          have hzT : z ∈ T6.tower.support := hsub_h1 (hsub_h2 (hSt hz))
          by_cases hu : ‖(u : Euc2)‖ < 1
          · have hcore : (G j).disc.disc.core u = (G j).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
              ((G j).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
            exact hG_open_own j u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl hzT, rfl⟩)
          · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
            have hmem : T6.Φ z ∈ T6.Φ '' (T6.tower.terminalBoundary (s j)).support := by
              rw [← p1bStep3_outletDisk_core_bdy_eq (G j)]; exact hEq ▸ ⟨u, hu1, rfl⟩
            obtain ⟨w, hw, hwEq⟩ := hmem
            have hwz := T6.injective (hT_sub_W (T6.tower.outlet_subset (s j) hw)) (hT_sub_W hzT) hwEq
            exact disjoint_left.mp hD (hwz ▸ hw) hz
        exact ⟨hlift (hSub_kids3.2.1.trans hKids3_sub_h2) hd6,
          hlift (union_subset (hSub_kids3.2.2.trans hKids3_sub_h2) hR3ax_sub_h2)
            (hd345.mono_right (union_subset_union_right _ (image_mono fun _ h => (r₃.surface.sites.axisCircles_subset_interior h).1)))⟩
      have hKprot_disj_r6Reg : Disjoint K_prot
          (T6.Φ '' ((dec.r₆ (dec.terminalToSigma (s j₀)).1.1 (dec.terminalToSigma (s j₀)).1.2.1
            (dec.terminalToSigma (s j₀)).1.2.2.1 (dec.terminalToSigma (s j₀)).1.2.2.2.1
            (dec.terminalToSigma (s j₀)).1.2.2.2.2).surface.parametrization ''
            (dec.r₆ (dec.terminalToSigma (s j₀)).1.1 (dec.terminalToSigma (s j₀)).1.2.1
            (dec.terminalToSigma (s j₀)).1.2.2.1 (dec.terminalToSigma (s j₀)).1.2.2.2.1
            (dec.terminalToSigma (s j₀)).1.2.2.2.2).surface.sites.regularInterior)) := by
        rw [disjoint_union_left, disjoint_union_left, disjoint_union_left]
        refine ⟨⟨⟨hKids3_disj_Kkeep.mono_right (image_mono hSub_kids3.2.1),
          hKids3_disj_UA2.mono_right (image_mono hSub_kids3.2.1)⟩,
          hKids3_disj_r3Reg_M.symm.mono hKguard_sub_r3Reg (image_mono hSub_kids3.2.1)⟩,
          disjoint_iUnion₂_left.mpr fun j _ => (hG_disj_r6_r345 j).1⟩
      have hKprot_disj_r345 : Disjoint K_prot
          (T6.Φ '' ((dec.r₅ (dec.terminalToSigma (s j₀)).1.1 (dec.terminalToSigma (s j₀)).1.2.1
              (dec.terminalToSigma (s j₀)).1.2.2.1 (dec.terminalToSigma (s j₀)).1.2.2.2.1).surface.image ∪
            (dec.r₄ (dec.terminalToSigma (s j₀)).1.1 (dec.terminalToSigma (s j₀)).1.2.1
              (dec.terminalToSigma (s j₀)).1.2.2.1).surface.image ∪
            (r₃.surface.parametrization '' r₃.surface.sites.axisCircles))) := by
        rw [image_union, disjoint_union_left, disjoint_union_left, disjoint_union_left]
        refine ⟨⟨⟨Disjoint.union_right (hKids3_disj_Kkeep.mono_right (image_mono hSub_kids3.2.2))
              (hKkeep_disj_h2_sdiff.mono_right
                (show T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.axisCircles) ⊆
                    T6.Φ '' (dec.h₂ i₁ i₂).support \
                      T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' ball z_guard r_guard)) from
                  fun y hy => ⟨image_mono hR3ax_sub_h2 hy, fun hB => disjoint_left.mp hR3ax_disj_r3Reg_M hy (hBall_sub_r3Reg_M hB)⟩)),
            Disjoint.union_right (hKids3_disj_UA2.mono_right (image_mono hSub_kids3.2.2))
              (hUA2_cl_disj_base_sdiff.mono_right
                (show T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.axisCircles) ⊆
                    T6.baseCarrier \ T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) from
                  fun y hy => ⟨by rcases hy with ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hsub_h1 (hsub_h2 (hR3ax_sub_h2 hz))), rfl⟩,
                    fun hR => disjoint_left.mp hR3ax_disj_r3Reg_M hy hR⟩))⟩,
          Disjoint.union_right (hKids3_disj_r3Reg_M.symm.mono hKguard_sub_r3Reg (image_mono hSub_kids3.2.2))
            (hR3ax_disj_r3Reg_M.symm.mono_left hKguard_sub_r3Reg)⟩,
          disjoint_iUnion₂_left.mpr fun j _ => image_union T6.Φ _ _ ▸ (hG_disj_r6_r345 j).2⟩
      let X_keep : Set M := ⋃ (j : Fin m) (_ : k + 1 ≤ j.1), (range C_k.disc.core ∩ range (G j).disc.disc.core)
      have hX_fin : X_keep.Finite :=
        finite_iUnion fun j => finite_iUnion fun hge =>
          ((hCk_rem j (Nat.le_of_succ_le hge)).1.image (fun p => C_k.disc.core p.1)).subset
            (by rintro _ ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩; exact ⟨(u, w), hw.symm, rfl⟩)
      have hX_disj_G0 : Disjoint X_keep (range (G j₀).disc.disc.core) :=
        disjoint_iUnion₂_left.mpr fun j hge =>
          (hCk_rem j (Nat.le_of_succ_le hge)).2.2.2.2 j₀ (fun h => by have hv := congrArg Fin.val h; dsimp only [j₀] at hv; omega)
      have hX_disj_base : Disjoint X_keep T6.baseCarrier :=
        disjoint_iUnion₂_left.mpr fun j hge => Set.disjoint_left.mpr (by
          rintro _ ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩ hB
          have hw_lt : ‖w.1‖ < 1 := ((hCk_rem j (Nat.le_of_succ_le hge)).2.1 u w hw.symm).2.1
          have hcore : (G j).disc.disc.core w = (G j).disc.disc.extMap (euc2ProdToEuc4 (w.1, 0)) :=
            ((G j).disc.disc.extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          exact hG_open_own j w.1 hw_lt (hcore ▸ hw ▸ hB))
      obtain ⟨Φ, C_next, O_X, hOX_o, hX_OX, hΦ_out, hΦ_fix, hΦ_OX, _, _, hFr_open_sub, hCo_eq, hCo_pt,
          hNext_gen, hNext_si, hNext_col, hNext_disj_G0, hNext_base, hNext_r3⟩ :=
        p1bStep3_fillTwist_push_one_cap7_to_r3_axisOnly T6 dec hCol_l i₁ i₂ (s j₀) (hs_handle j₀) (G j₀)
          (by simpa [ne_eq, Prod.mk.injEq, true_and] using hG_fin j₀ j₀) (hG_open_own j₀)
          C_k hCk_gen hCk_r3 hCk_base hCG0_fin hCG0_tr hCG0_sC hCG0_sG
          hΩs_open (hG_Ωs j₀) hΩW_open hΩW_h2 hObdy_o hObdy_bdy
          (hObdy_disj.mono_right (union_subset subset_union_left (subset_iUnion (fun j => range (G j).disc.disc.core) j₀ |>.trans subset_union_right)))
          hKprot_cl hKprot_G_fin hCG0_disj_Kprot hKprot_disj_sBdy hKprot_disj_r6Reg hKprot_disj_r345
          hX_fin hX_disj_G0 hX_disj_base
      have hNext_co : range C_next.disc.core ⊆ range C.disc.framing ∪ Ω_sub1E ∪ Ω_W := by
        rw [hCo_eq]; rintro _ ⟨y, hyCk, rfl⟩
        by_cases hm : y ∈ Ω_sub1E ∪ Ω_W
        · have hΦm : Φ y ∈ Ω_sub1E ∪ Ω_W := by
            by_contra hnot
            exact hnot ((Φ.injective (hΦ_out (Φ y) hnot)).symm ▸ hm)
          rcases hΦm with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
        · rw [hΦ_out y hm]; exact hCk_co hyCk
      have hNext_Kkeep : Disjoint (range C_next.disc.core) K_keep := by
        rw [hCo_eq, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hK
        have hfix := hΦ_fix _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK)))))
        exact disjoint_left.mp hCk_Kkeep hy (Φ.injective hfix.symm ▸ hK)
      have hNext_UA2 : Disjoint (range C_next.disc.core) (closure U_A2) := by
        rw [hCo_eq, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hU
        have hfix := hΦ_fix _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hU)))))
        exact disjoint_left.mp hCk_UA2 hy (Φ.injective hfix.symm ▸ hU)
      have hNext_guard : Disjoint (range C_next.disc.core) K_guard := by
        rw [hCo_eq, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hBg
        have hfix := hΦ_fix _ (Or.inl (Or.inl (Or.inl (Or.inr hBg))))
        exact disjoint_left.mp hCk_guard hy (Φ.injective hfix.symm ▸ hBg)
      have hNext_done : ∀ j : Fin m, j.1 < k + 1 → Disjoint (range C_next.disc.core) (range (G j).disc.disc.core) := by
        intro j hlt
        by_cases hjk : j.1 = k
        · have hj0 : j = j₀ := Fin.ext hjk; rw [hj0]; exact hNext_disj_G0
        · have hj_lt : j.1 < k := by omega
          have hj_ne : j ≠ j₀ := fun h => hjk (congrArg Fin.val h)
          rw [hCo_eq, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hGj
          have hfix := hΦ_fix _ (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, hj_ne, hGj⟩))))
          exact disjoint_left.mp (hCk_done j hj_lt) hy (Φ.injective hfix.symm ▸ hGj)
      have hNext_rem : ∀ j : Fin m, k + 1 ≤ j.1 →
          {p : ClosedD2 × ClosedD2 | C_next.disc.core p.1 = (G j).disc.disc.core p.2}.Finite ∧
          (∀ x y : ClosedD2, C_next.disc.core x = (G j).disc.disc.core y →
            ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
            manifoldTransverseSign4D P.orient (discCoreMap4D C_next.disc) (discCoreMap4D (G j).disc.disc) x.1 y.1 ≠ 0) ∧
          (∀ x y : ClosedD2, C_next.disc.core x = (G j).disc.disc.core y →
            ∀ v : ClosedD2, C_next.disc.core v = C_next.disc.core x → v = x) ∧
          (∀ x y : ClosedD2, C_next.disc.core x = (G j).disc.disc.core y →
            ∀ w : ClosedD2, (G j).disc.disc.core w = (G j).disc.disc.core y → w = y) ∧
          (∀ j' : Fin m, j' ≠ j →
            Disjoint (range C_next.disc.core ∩ range (G j).disc.disc.core) (range (G j').disc.disc.core)) := by
        intro j hge
        have hj_ne : j ≠ j₀ := fun h => by have hv := congrArg Fin.val h; dsimp only [j₀] at hv; omega
        obtain ⟨hF, hT, hSC, hSG, hNo3⟩ := hCk_rem j (Nat.le_of_succ_le hge)
        obtain ⟨hInter, hF', hT', hSC', hSG'⟩ :=
          close3A_cap_gp_preserved_by_diffeo Φ (G j).disc hCo_pt
            (fun x hx => hΦ_fix x (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, hj_ne, hx⟩)))))
            hOX_o (subset_iUnion₂_of_subset j hge Subset.rfl |>.trans hX_OX) hΦ_OX hF hT hSC hSG
        exact ⟨hF', hT', hSC', hSG', fun j' hne' => hInter ▸ hNo3 j' hne'⟩
      refine ⟨C_next,
        hFr_open_sub.trans (union_subset (union_subset hCk_fr hΩs_sub_Ωall) hΩW_sub_Ωall),
        hNext_co, hNext_gen, hNext_si.trans hCk_si, hNext_col.trans hCk_col,
        hNext_Kkeep, hNext_UA2, hNext_guard, hNext_base, hNext_r3, hNext_done, hNext_rem⟩
  obtain ⟨C_m, hCm_fr, hCm_co, hCm_gen, hCm_si, hCm_col, hCm_Kkeep, hCm_UA2, hCm_guard, hCm_base, hCm_r3,
      hCm_done, _⟩ := hLoop m le_rfl
  -- Step 3: Clear ALL accumulated hits of `C_m` on `r₃ = dec.r₃ i₁ i₂` via `hDS_r3` + `slide_and_clear_surface_hits_guardBall`!
  let S_sib1 : Set complexTwoSpace := ⋃ j : r₁.Outlet, if j ≠ i₁ then (dec.h₁ j).support else ∅
  let S_sib2 : Set complexTwoSpace := ⋃ j : r₂.Outlet, if j ≠ i₂ then (dec.h₂ i₁ j).support else ∅
  let S_out3 : Set complexTwoSpace := r₁.surface.image ∪ S_sib1 ∪ r₂.surface.image ∪ S_sib2
  let S_kids3 : Set complexTwoSpace := ⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support
  have hT_split3 : T6.tower.support = S_out3 ∪ r₃.surface.image ∪ S_kids3 := by
    have h1 : T6.tower.support = r₁.surface.image ∪ S_sib1 ∪ (dec.h₁ i₁).support :=
      congrArg Tower.support dec.eq₁ ▸ p1bStep3_uncapped_support_split i₁
    have h2 : (dec.h₁ i₁).support = r₂.surface.image ∪ S_sib2 ∪ (dec.h₂ i₁ i₂).support :=
      congrArg Tower.support (dec.eq₂ i₁) ▸ p1bStep3_uncapped_support_split i₂
    have h3 : (dec.h₂ i₁ i₂).support = r₃.surface.image ∪ S_kids3 := by
      rw [dec.eq₃ i₁ i₂]; simp [Tower.support, TowerStage.support, TowerStage.capInteriors, S_kids3, r₃]
    rw [h1, h2, h3]; simp only [S_out3, union_assoc]
  have hSout3_sub : S_out3 ⊆ T6.tower.support := by
    rw [hT_split3]; exact subset_union_left.trans subset_union_left
  have hSkids3_sub : S_kids3 ⊆ T6.tower.support := by
    rw [hT_split3]; exact subset_union_right
  have hSout3_cpt : IsCompact S_out3 :=
    ((r₁.surface.isCompact_image.union
      (isCompact_iUnion fun j => by split_ifs; exact (dec.h₁ j).compact_support; exact isCompact_empty)).union
      r₂.surface.isCompact_image).union
      (isCompact_iUnion fun j => by split_ifs; exact (dec.h₂ i₁ j).compact_support; exact isCompact_empty)
  have hSkids3_cpt : IsCompact S_kids3 := isCompact_iUnion fun j => (dec.h₃ i₁ i₂ j).compact_support
  let K_colL : Set M := range T6.collar.collarMap ∪ T6.Φ '' T6.L
  have hKcolL_cpt : IsCompact K_colL :=
    (isCompact_range T6.collar.isEmbedding.continuous).union
      (T6.compactL.image_of_continuousOn (T6.smooth.continuousOn.mono (subset_union_right.trans T6.base_sub)))
  let K_base_rest : Set M := K_colL ∪ T6.Φ '' (S_out3 ∪ S_kids3)
  have hKbr_cpt : IsCompact K_base_rest :=
    hKcolL_cpt.union ((hSout3_cpt.union hSkids3_cpt).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((union_subset hSout3_sub hSkids3_sub).trans hT_sub_W)))
  have hKbr_sub_base : K_base_rest ⊆ T6.baseCarrier :=
    union_subset (union_subset subset_union_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inr hz, rfl⟩))
      (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (union_subset hSout3_sub hSkids3_sub hz), rfl⟩)
  have hBase_eq_union : T6.baseCarrier ⊆ K_base_rest ∪ T6.Φ '' r₃.surface.image := by
    rintro _ (⟨z, hzT | hzL, rfl⟩ | hcol)
    · rw [hT_split3] at hzT
      rcases hzT with (ho | hr) | hk
      · exact Or.inl (Or.inr ⟨z, Or.inl ho, rfl⟩)
      · exact Or.inr ⟨z, hr, rfl⟩
      · exact Or.inl (Or.inr ⟨z, Or.inr hk, rfl⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨z, hzL, rfl⟩))
    · exact Or.inl (Or.inl (Or.inl hcol))
  have hKbr_disj_r3Reg : Disjoint K_base_rest
      (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
    have hR3_int_h2 : r₃.surface.interiorImage ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
    have hh2_int_h1 : (dec.h₂ i₁ i₂).interiorSupport ⊆ (dec.h₁ i₁).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ ((dec.h₂ i₁ i₂).nostrict.trans (ha₂.inside i₂))
    have hSout3_disj_h2 : Disjoint S_out3 (dec.h₂ i₁ i₂).interiorSupport := by
      rw [disjoint_union_left, disjoint_union_left, disjoint_union_left]
      refine ⟨⟨⟨(ha₁.interior_disjoint i₁).symm.mono r₁.body hh2_int_h1, ?_⟩,
        (ha₂.interior_disjoint i₂).symm.mono_left r₂.body⟩, ?_⟩
      · rw [disjoint_left]; intro x hx hx2; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        split_ifs at hj with hji
        · exact disjoint_left.mp (ha₁.sibling_interior_disjoint hji.symm) (hh2_int_h1 hx2) hj
        · exact hj
      · rw [disjoint_left]; intro x hx hx2; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        split_ifs at hj with hji
        · exact disjoint_left.mp (ha₂.sibling_interior_disjoint hji.symm) hx2 hj
        · exact hj
    rw [disjoint_union_left]
    refine ⟨(hCol_l i₁).mono_right (image_mono ((image_mono (by exact fun _ hx => hx.1.1)).trans hR3_sub_h2 |>.trans hsub_h2)), ?_⟩
    rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨x, hx_reg, rfl⟩, hEq⟩
    have hzx := T6.injective (hT_sub_W (union_subset hSout3_sub hSkids3_sub hz))
      (hR3_W (mem_image_of_mem _ hx_reg.1.1)) hEq.symm
    rcases hz with ho | hk
    · exact disjoint_left.mp hSout3_disj_h2 ho
        (hzx ▸ hR3_int_h2 (r₃.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx_reg.1))
    · exact disjoint_left.mp hKids3_disj_r3Reg hk (hzx ▸ ⟨x, hx_reg, rfl⟩)
  have hCm_disj_Kbr : Disjoint (range C_m.disc.core) K_base_rest := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hK
    by_cases hr3 : C_m.disc.core u ∈ T6.Φ '' r₃.surface.image
    · obtain ⟨_, _, x, hx_reg, hxEq, _⟩ := hCm_r3.2 u hr3
      exact disjoint_left.mp hKbr_disj_r3Reg hK (hxEq ▸ ⟨_, ⟨x, hx_reg, rfl⟩, rfl⟩)
    · exact disjoint_left.mp hCm_base ⟨u, rfl⟩ ⟨hKbr_sub_base hK, hr3⟩
  let K_keep_r3 : Set M := K_keep ∪ (⋃ j : Fin m, range (G j).disc.disc.core) ∪ K_base_rest
  have hKkr3_cpt : IsCompact K_keep_r3 := (hKkeep_cpt.union hGall_cpt).union hKbr_cpt
  have hCm_disj_Kkr3 : Disjoint (range C_m.disc.core) K_keep_r3 :=
    (hCm_Kkeep.union_right (disjoint_iUnion_right.mpr fun j => hCm_done j j.2)).union_right hCm_disj_Kbr
  have hKkr3_disj_r3Reg_sdiff : Disjoint K_keep_r3
      (T6.Φ '' (r₃.surface.parametrization ''
        (r₃.surface.sites.regularInterior \ r₃.surface.sites.planeInclusion '' ball z_guard r_guard))) := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨?_, hGall_disj_r3Reg.mono_right (image_mono (image_mono sdiff_subset))⟩,
      hKbr_disj_r3Reg.mono_right (image_mono (image_mono sdiff_subset))⟩
    refine hKkeep_disj_h2_sdiff.mono_right ?_
    rintro _ ⟨_, ⟨x, ⟨hx_reg, hx_nb⟩, rfl⟩, rfl⟩
    refine ⟨⟨_, hR3_sub_h2 (mem_image_of_mem _ hx_reg.1.1), rfl⟩, ?_⟩
    rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hEq⟩
    have hzx := T6.injective (hR3_W (mem_image_of_mem _ (hBg_reg ⟨z, ball_subset_closedBall hz, rfl⟩).1.1))
      (hR3_W (mem_image_of_mem _ hx_reg.1.1)) hEq
    have hxx := r₃.surface.embeddingOn_parametrization.injOn
      (hBg_reg ⟨z, ball_subset_closedBall hz, rfl⟩).1.1 hx_reg.1.1 hzx
    exact hx_nb ⟨z, hz, hxx⟩
  let K_avoid_DS : Set M := K_keep_r3 ∪ range b.map ∪ range C_m.disc.core
  have hKavoid_cl : IsClosed K_avoid_DS :=
    ((hKkr3_cpt.isClosed.union (isCompact_range b.isEmbedding.continuous).isClosed).union
      (isCompact_range C_m.disc.core.continuous).isClosed)
  have hKavoid_disj_UA2 : Disjoint K_avoid_DS U_A2 := by
    rw [disjoint_union_left, disjoint_union_left, disjoint_union_left, disjoint_union_left]
    refine ⟨⟨⟨⟨hUA2_disj_Kkeep.symm,
      disjoint_iUnion_left.mpr fun j => (hUA2_cl_disj_G j).symm.mono_right subset_closure⟩,
      hUA2_cl_disj_base_sdiff.symm.mono
        (show K_base_rest ⊆ T6.baseCarrier \ T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) from
          fun y hy => ⟨hKbr_sub_base hy, fun hR => disjoint_left.mp hKbr_disj_r3Reg hy hR⟩)
        subset_closure⟩,
      hUA2_cl_disj_b.symm.mono_right subset_closure⟩,
      hCm_UA2.mono_right subset_closure⟩
  obtain ⟨DS⟩ := hDS_r3 K_avoid_DS hKavoid_cl hKavoid_disj_UA2 hCm_r3.1.toFinset.card
  have hDS_disj_Bg : ∀ x : ClosedD2, DS.z_patch x ∉ closedBall z_guard r_guard := fun x hz => by
    have hU : DS.F_patch.core x ∈ U_A2 := (DS.F_range_sub (DS.F_patch.range_core_subset (mem_range_self x))).1
    rw [(DS.z_props x).2] at hU
    exact disjoint_left.mp hUA2_disj_Bg hU ⟨_, ⟨_, ⟨DS.z_patch x, hz, rfl⟩, rfl⟩, rfl⟩
  let Z_r3 : Set M := O_bdy ∪ OG.obstacleWExt ∪ K_keep_r3
  have hZ3_disj_r3Reg_sdiff : Disjoint (closure Z_r3)
      (T6.Φ '' (r₃.surface.parametrization ''
        (r₃.surface.sites.regularInterior \ r₃.surface.sites.planeInclusion '' ball z_guard r_guard))) := by
    have hcl : closure Z_r3 = closure O_bdy ∪ OG.obstacleWExt ∪ K_keep_r3 := by
      dsimp only [Z_r3]
      simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hKkr3_cpt.isClosed.closure_eq]
    rw [hcl, disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hObdy_disj.mono_right (by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact Or.inl (Or.inl ⟨_, Or.inl (hR3_T (mem_image_of_mem _ hx.1.1.1)), rfl⟩)),
      Set.disjoint_left.mpr (by
        rintro _ hO ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact H5.U_sub_ext l (T6.image_sub ⟨_, hR3_W (mem_image_of_mem _ hx.1.1.1), rfl⟩) hO)⟩,
      hKkr3_disj_r3Reg_sdiff⟩
  have hCm_disj_dual : ∀ q : Fin hCm_r3.1.toFinset.card, Disjoint (range C_m.disc.core)
      (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ DS.V_seam q) := fun q =>
    Set.disjoint_left.mpr fun _ hx hd => (DS.sp_sub q hd).2 (Or.inr hx)
  obtain ⟨C_out, hCout_open_Ω, hCout_co, hCout_gen, hCout_si, hCout_col, hCout_disj_r3, hCout_disj_Kkr3⟩ :=
    p1bStep3_fillTwist_slide_and_clear_surface_hits_guardBall P.orient C_m r₃.surface
      T6.openW T6.smooth T6.injective T6.regular hR3_W hCm_gen hCm_r3
      hrg_pos hBg_rem2 hCm_guard.symm
      hΩW_open hR3_ΩW hΩall_open
      hCm_fr hΩW_sub_Ωall hUA2_sub_Ωall
      hObdy_o hObdy_bdy (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
      hZ3_disj_r3Reg_sdiff hKkr3_cpt subset_union_right hCm_disj_Kkr3 subset_union_left le_rfl DS hDS_disj_Bg hCm_disj_dual
  refine ⟨C_out, hCout_open_Ω,
    hCout_co.trans (union_subset (union_subset (hCm_co.trans (subset_union_left))
      (subset_union_right.trans subset_union_left))
      subset_union_right),
    hCout_gen, hCout_si.trans hCm_si, hCout_col.trans hCm_col,
    fun j => hCout_disj_Kkr3.mono_right ((subset_iUnion (fun j => range (G j).disc.disc.core) j).trans
      (subset_union_right.trans subset_union_left)),
    (hCout_disj_Kkr3.mono_right subset_union_right).union_right hCout_disj_r3 |>.mono_right hBase_eq_union,
    hCout_disj_Kkr3.mono_right (subset_union_left.trans subset_union_left)⟩

end ClearHandleGuardBall

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_clear_cap_off_handle_cap7Pos_guardBall
