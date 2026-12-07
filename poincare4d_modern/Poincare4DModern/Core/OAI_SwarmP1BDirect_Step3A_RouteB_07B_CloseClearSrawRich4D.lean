import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_11_RichGuardHandleClear4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_34_RichFiniteClearDriver4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_15_RichOriginalBaseClear4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3A — Route B 07B: Unconditional Closure of `P1BStep3P181S3_S1_ClearSrawRich` (`P3_pre_rich`)
(`OAI_SwarmP1BDirect_Step3A_RouteB_07B_CloseClearSrawRich4D`)

Discharges `P1BStep3P181S3_S1_ClearSrawRich` (`P3_pre_rich` of `P181S3_S1_01_RichStep1Assembly4D`)
**UNCONDITIONALLY** with zero extra hypotheses:
1. **`routeB07B_oneHandleClear`**: proves `CdxUltra3ARichOneHandleClear P1` by normal-thinning `C`
   off the globally closed loop-invariant obstacle `Z_inv`, carving a precompact open working room
   `Ω_pre ⊆ Ω`, slicing `Z_inv` to a compact local kept set `K_keep`, extracting the planar guard
   ball `cdxS1_richGuardBall_exists` and precompact live-slot subroom `U_A2 ⊆ P1.W_h h ∩ Ω_pre`
   via `cdxS1_rich_slot_subroom`, and invoking
   `FillTwist_04A2b.p1bStep3_fillTwist_clear_cap_off_handle_cap7Pos_guardBall` with
   `cdxS1_slot_split_in_subroom`.
2. **`routeB_p181s3_s1_clearSrawRich_uncond`**: unconditional **`P1BStep3P181S3_S1_ClearSrawRich`**,
   together with **`routeB_p181s3_step1_of_two_rich_pieces`** and
   **`routeB_p181s3_hP1B_v3_of_two_rich_pieces`** (reducing ALL of Pillar B `hP1B_v3` to `k = 2`
   non-vacuous rich pieces `P1_rich` and `P2_rich`!).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private close3A_t6_collar_disj_foreign_H5U close3A_exists_precompact_open
  close3A_locallyFinite_finite_inter_compact from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D

section RouteB07BCloseClearSrawRich

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

private lemma routeB07B_H5U_disj_foreign_base
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    {k l : OG.κ} (hne : k ≠ l) :
    Disjoint (H5.U k) (P1.T6₁ l).baseCarrier := by
  refine Disjoint.mono_right (P1.hbase_sub l) (Disjoint.union_right ?_
    (disjoint_iUnion_right.mpr fun j₁ =>
      (H5.U_pw hne).mono_right (subset_closure.trans (P0.U_clean_cl_sub_H5U l j₁))))
  refine Disjoint.union_right ?_ (close3A_t6_collar_disj_foreign_H5U (C1.T6 l) hne.symm).symm
  exact (H5.U_pw hne).mono_right ((image_mono (C1.T6 l).base_sub).trans (C1.T6 l).image_sub)

private lemma routeB07B_base_pw_disj
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    {k l : OG.κ} (hne : k ≠ l) :
    Disjoint (P1.T6₁ k).baseCarrier (P1.T6₁ l).baseCarrier := by
  refine Disjoint.mono_left (P1.hbase_sub k) (Disjoint.union_left ?_
    (disjoint_iUnion_left.mpr fun j₁ =>
      (routeB07B_H5U_disj_foreign_base P1 hne).mono_left
        (subset_closure.trans (P0.U_clean_cl_sub_H5U k j₁))))
  refine Disjoint.union_left
    ((routeB07B_H5U_disj_foreign_base P1 hne).mono_left
      ((image_mono (C1.T6 k).base_sub).trans (C1.T6 k).image_sub)) ?_
  refine Disjoint.mono_right (P1.hbase_sub l) (Disjoint.union_right
    ((p1bStep3_t6_baseCarrier_pairwise_disjoint C1.T6 hne).mono_left subset_union_right)
    (disjoint_iUnion_right.mpr fun j₁ =>
      (close3A_t6_collar_disj_foreign_H5U (C1.T6 k) hne).mono_right
        (subset_closure.trans (P0.U_clean_cl_sub_H5U l j₁))))

private lemma routeB07B_cap7_foreign_base
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (l : OG.κ) (t : {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true})
    (l' : OG.κ) (hne : l ≠ l') :
    Disjoint (range (P1.cap7_pos l t).disc.disc.core) (P1.T6₁ l').baseCarrier := by
  have hEq : range (P1.cap7_pos l t).disc.disc.core =
      range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.core := by
    ext y; simp [P1.hcap7_pos_core l t]
  rw [hEq]
  refine Disjoint.mono_right (P1.hbase_sub l') (Disjoint.union_right
    ((S0.cap7_foreign_base l (P1.ePlusTerm l t).1 l' hne).mono_left
      (S0.cap7_gp l _).disc.disc.range_core_subset)
    (disjoint_iUnion_right.mpr fun j₁ =>
      (P0.U_clean_disj_for_cap7 l' j₁ l hne.symm (P1.ePlusTerm l t).1).symm.mono_right subset_closure))

private lemma routeB07B_cap7_diffHdl_disj_h2
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (a : CdxUltra3APlusTerm P1) (h : CdxUltra3ARichHdl P1)
    (hne : cdxUltra3A_termHandle P1 a ≠ h) :
    Disjoint (range (P1.cap7_pos a.1 a.2).disc.disc.core)
      ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support) := by
  rcases a with ⟨l', t'⟩; rcases h with ⟨l, j₁, j₂⟩
  have hh2_sub_T : ((P1.dec₁ l).h₂ j₁ j₂.1).support ⊆ (P1.T6₁ l).tower.support :=
    (congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.child_subset _ j₂.1).trans
      (congrArg Tower.support (P1.dec₁ l).eq₁ ▸ Tower.child_subset _ j₁)
  by_cases hll : l' = l
  · subst hll
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · exact cdxS2P2_rich_original_open_core_clear P1 l' t' u (mem_ball_zero_iff.mpr hu) l'
        (hEq ▸ Or.inl ⟨z, Or.inl (hh2_sub_T hz), rfl⟩)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : (P1.T6₁ l').Φ z ∈ (P1.T6₁ l').Φ '' ((P1.T6₁ l').tower.terminalBoundary t'.1).support := by
        rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos l' t')]; exact hEq ▸ ⟨u, hu1, rfl⟩
      obtain ⟨w, hw, hwEq⟩ := hmem
      have hwz : w = z := (P1.T6₁ l').injective
        ((subset_union_left.trans (P1.T6₁ l').base_sub) ((P1.T6₁ l').tower.outlet_subset t'.1 hw))
        ((subset_union_left.trans (P1.T6₁ l').base_sub) (hh2_sub_T hz)) hwEq
      have hw2 := cdxS2P2_plus_terminal_interior (P1.dec₁ l') (P1.T6₁ l').admissible t'.1 hw
      have ha₁ : (Tower.attach (P1.dec₁ l').r₁ (P1.dec₁ l').h₁).Admissible :=
        (P1.dec₁ l').eq₁ ▸ (P1.T6₁ l').admissible
      dsimp only [cdxUltra3A_termHandle] at hne
      by_cases h1 : ((P1.dec₁ l').terminalToSigma t'.1).1.1 = j₁
      · subst h1
        have h2ne : ((P1.dec₁ l').terminalToSigma t'.1).1.2.1 ≠ j₂.1 := fun h2 =>
          hne (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext h2)))))
        have ha₂' : (Tower.attach ((P1.dec₁ l').r₂ ((P1.dec₁ l').terminalToSigma t'.1).1.1)
            ((P1.dec₁ l').h₂ ((P1.dec₁ l').terminalToSigma t'.1).1.1)).Admissible :=
          (P1.dec₁ l').eq₂ _ ▸ ha₁.sub _
        exact disjoint_left.mp (ha₂'.sibling_interior_disjoint h2ne) hw2 (hwz ▸ hz)
      · let a1' : (P1.dec₁ l').r₁.Outlet := ((P1.dec₁ l').terminalToSigma t'.1).1.1
        have ha₂' : (Tower.attach ((P1.dec₁ l').r₂ a1') ((P1.dec₁ l').h₂ a1')).Admissible :=
          (P1.dec₁ l').eq₂ a1' ▸ ha₁.sub a1'
        have hw1 : w ∈ ((P1.dec₁ l').h₁ a1').interiorSupport := by
          rw [(P1.dec₁ l').eq₂ a1']
          exact (((P1.dec₁ l').h₂ a1' ((P1.dec₁ l').terminalToSigma t'.1).1.2.1).nostrict.trans
            (ha₂'.inside ((P1.dec₁ l').terminalToSigma t'.1).1.2.1)) hw2
        have hz1 : z ∈ ((P1.dec₁ l').h₁ j₁).support :=
          congrArg Tower.support ((P1.dec₁ l').eq₂ j₁) ▸ Tower.child_subset _ j₂.1 hz
        exact disjoint_left.mp (ha₁.sibling_interior_disjoint h1) hw1 (hwz ▸ hz1)
  · exact (routeB07B_cap7_foreign_base P1 l' t' l hll).mono_right (fun _ ⟨z, hz, hEq⟩ =>
      hEq ▸ Or.inl ⟨z, Or.inl (hh2_sub_T hz), rfl⟩)

set_option maxHeartbeats 2800000 in
/-- **Single-Handle Rich Cap Clearing (`routeB07B_oneHandleClear`)**:
Discharges `CdxUltra3ARichOneHandleClear P1` unconditionally via normal-thinning off `Z_inv`,
compact local slicing `K_keep`, `cdxS1_richGuardBall_exists`, `cdxS1_rich_slot_subroom`, and
`FillTwist_04A2b.p1bStep3_fillTwist_clear_cap_off_handle_cap7Pos_guardBall`! -/
theorem routeB07B_oneHandleClear
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :
    CdxUltra3ARichOneHandleClear P1 := by
  intro k i₁ Ω h todo C hΩ_open hΩ_obs hh_ntodo hH2_Ω hW_Ω hCaps_Ω hState
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  obtain ⟨hC_open, hC_gen, hC_bal, hC_base, hC_UA1, hC_D3, hC_caps, hC_slots⟩ := hState
  let SR := P1.S_raw_thin k i₁
  let l₀ := h.1
  let j₁₀ := h.2.1
  let j₂₀ := h.2.2
  -- Step 1: Global locally-finite families & closed loop-invariant obstacle `Z_inv`.
  have hLF_base : LocallyFinite (fun l => (P1.T6₁ l).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      _ fun l _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
  have hLF_UA1 : LocallyFinite (fun h' : CdxUltra3ARichHdl P1 => closure (P1.U_A1 h')) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁
      (I := fun l => Σ a₁ : (P1.dec₁ l).r₁.Outlet, {a₂ : ((P1.dec₁ l).r₂ a₁).Outlet // (P1.dec₁ l).isPlus2 a₂ = true})
      (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun l p => closure (P1.U_A1 ⟨l, p⟩)) (fun l p _ hx =>
        p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l) (P1.hWh_sub_H5U ⟨l, p⟩ (P1.hUA1_cl_sub ⟨l, p⟩ hx).1))
  have hLF_D3 : LocallyFinite (fun h' : CdxUltra3ARichHdl P1 => range (P1.D_pos3 h').disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁
      (I := fun l => Σ a₁ : (P1.dec₁ l).r₁.Outlet, {a₂ : ((P1.dec₁ l).r₂ a₁).Outlet // (P1.dec₁ l).isPlus2 a₂ = true})
      (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun l p => range (P1.D_pos3 ⟨l, p⟩).disc.core) (fun l p _ hx =>
        p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l) (P1.hWh_sub_H5U ⟨l, p⟩ (P1.hVext_sub_W ⟨l, p⟩
          (P1.hDpos3_sub_Vext ⟨l, p⟩ ((P1.D_pos3 ⟨l, p⟩).disc.range_core_subset hx)))))
  have hLF_cap : LocallyFinite (fun a : CdxUltra3APlusTerm P1 => range (P1.cap7_pos a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 1) (m_del := 1) (by omega) (by omega)
      _ (fun l t => cdxS1_richCap7_core_mixed P1 ⟨l, t⟩)
  let Z_inv : Set M :=
    (⋃ l, (P1.T6₁ l).baseCarrier) ∪
    (⋃ h' : CdxUltra3ARichHdl P1, closure (P1.U_A1 h')) ∪
    (⋃ h' : CdxUltra3ARichHdl P1, range (P1.D_pos3 h').disc.core) ∪
    (⋃ a : {a : CdxUltra3APlusTerm P1 // cdxUltra3A_termHandle P1 a ∉ insert h todo},
      range (P1.cap7_pos a.1.1 a.1.2).disc.disc.core) ∪
    (⋃ h' ∈ insert h todo, (P1.slot_r3 h').closedCarrier)
  have hZinv_cl : IsClosed Z_inv :=
    ((((hLF_base.isClosed_iUnion fun l => (P1.T6₁ l).isCompact_baseCarrier.isClosed).union
      (hLF_UA1.isClosed_iUnion fun _ => isClosed_closure)).union
      (hLF_D3.isClosed_iUnion fun h' => (isCompact_range (P1.D_pos3 h').disc.core.continuous).isClosed)).union
      ((hLF_cap.comp_injective Subtype.val_injective).isClosed_iUnion fun a =>
        (isCompact_range (P1.cap7_pos a.1.1 a.1.2).disc.disc.core.continuous).isClosed)).union
      ((insert h todo).finite_toSet.isClosed_biUnion fun h' _ => (P1.slot_r3 h').isCompact_closedCarrier.isClosed)
  have hC_Zinv : Disjoint (range C.disc.core) Z_inv :=
    ((((disjoint_iUnion_right.mpr hC_base).union_right
      (disjoint_iUnion_right.mpr hC_UA1)).union_right
      (disjoint_iUnion_right.mpr hC_D3)).union_right
      (disjoint_iUnion_right.mpr fun a => hC_caps a.1 a.2)).union_right
      (disjoint_iUnion₂_right.mpr hC_slots)
  have hb_Zinv : Disjoint (range SR.b_m.map) Z_inv := by
    have hb_prot := cdxS1_richCap_bdy_clear P1 k i₁
    have hb_SR : range SR.b_m.map ⊆ SR.closedCarrier :=
      (SR.V_seam_bdy.trans (subset_closure.trans (subset_union_right.trans subset_union_left))).trans
        (cdxS1_mvfSubsetClosedCarrier SR)
    rw [Set.disjoint_left]; intro x hx hZ
    rcases hZ with (((hB | hU) | hD) | hCap) | hSl
    · rcases mem_iUnion.mp hB with ⟨l, hl⟩
      exact disjoint_left.mp hb_prot hx (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hl⟩))))
    · rcases mem_iUnion.mp hU with ⟨h', hh'⟩
      exact disjoint_left.mp hb_prot hx (Or.inl (Or.inr (mem_iUnion.mpr ⟨h', hh'⟩)))
    · rcases mem_iUnion.mp hD with ⟨h', hh'⟩
      exact disjoint_left.mp hb_prot hx (Or.inr (mem_iUnion.mpr ⟨h', hh'⟩))
    · rcases mem_iUnion.mp hCap with ⟨a, ha⟩
      exact disjoint_left.mp hb_prot hx (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨a.1.1, a.1.2⟩, ha⟩))))
    · rcases mem_iUnion₂.mp hSl with ⟨h', _, hh'⟩
      exact disjoint_left.mp ((cdxUltra3A_richSlot_static P1).1 h' k i₁) hh' (hb_SR hx)
  -- Step 2: Normal-thin `C` off `Z_inv` so `range C_thin.disc.framing` is disjoint from `Z_inv`!
  obtain ⟨C_thin, hCth_V, _, hCth_open_sub, hCth_core, hCth_cm, _, _⟩ :=
    p1bStep3_thinNormal_into_open_of_core_and_bdy C hZinv_cl.isOpen_compl
      hC_Zinv.subset_compl_right hb_Zinv.subset_compl_right
  have hCth_fr_disj_Zinv : Disjoint (range C_thin.disc.framing) Z_inv :=
    Set.disjoint_left.mpr fun _ hx hZ => hCth_V hx hZ
  have hCth_cm_fun : discCoreMap4D C_thin.disc = discCoreMap4D C.disc := funext hCth_cm
  have hCth_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_thin.disc.core p.1 = C_thin.disc.core p.2}.Finite := by
    simpa only [hCth_core] using hC_gen.dp_fin
  have hCth_gen : P1BStep2GenericCap P.orient C_thin :=
    { dp_open := fun u hu v hv hne hEq => hC_gen.dp_open u hu v hv hne (by rwa [hCth_cm_fun] at hEq)
      transverse := fun u hu v hv hne hEq => by
        rw [hCth_cm_fun]; exact hC_gen.transverse u hu v hv hne (by rwa [hCth_cm_fun] at hEq)
      no_triple := fun u hu v hv w hw h12 h13 =>
        hC_gen.no_triple u hu v hv w hw (by rwa [hCth_cm_fun] at h12) (by rwa [hCth_cm_fun] at h13)
      dp_fin := hCth_fin }
  have hCth_bal : discSelfInterSignSum P.orient C_thin.disc = 0 :=
    (fab2_selfInterSignSum_eq_of_engine_equiv P.orient hC_gen.dp_fin hCth_fin
      (Equiv.subtypeEquivRight fun p => by
        change (p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2) ↔
          (p.1 ≠ p.2 ∧ C_thin.disc.core p.1 = C_thin.disc.core p.2)
        simp only [hCth_core])
      (fun _ => by simp only [hCth_cm_fun]; rfl)).symm.trans hC_bal
  -- Step 3: Enumerate all `(+)`-terminals `tSeq : Fin m₀ → ...` belonging to handle `h`.
  let T_h_set : Set {t : (P1.T6₁ l₀).tower.Terminal // (P1.dec₁ l₀).isPlusTerminal t = true} :=
    {t | cdxUltra3A_termHandle P1 ⟨l₀, t⟩ = h}
  let T_h_fin : Finset {t : (P1.T6₁ l₀).tower.Terminal // (P1.dec₁ l₀).isPlusTerminal t = true} :=
    (Set.toFinite T_h_set).toFinset
  let m₀ : ℕ := T_h_fin.card
  let eT : Fin m₀ ≃ T_h_fin := (Fintype.equivFinOfCardEq (by simp [m₀])).symm
  let tSeq : Fin m₀ → {t : (P1.T6₁ l₀).tower.Terminal // (P1.dec₁ l₀).isPlusTerminal t = true} := fun j => (eT j).1
  let sSeq : Fin m₀ → (P1.T6₁ l₀).tower.Terminal := fun j => (tSeq j).1
  have hs_inj : Function.Injective sSeq := fun a b hEq => eT.injective (Subtype.ext (Subtype.ext hEq))
  have hs_hdl_eq : ∀ j : Fin m₀, cdxUltra3A_termHandle P1 ⟨l₀, tSeq j⟩ = h := fun j =>
    (Set.toFinite T_h_set).mem_toFinset.mp (eT j).2
  have hs_handle : ∀ j : Fin m₀,
      (⟨((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.1, ((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.2.1⟩ :
        Σ a₁ : (P1.dec₁ l₀).r₁.Outlet, ((P1.dec₁ l₀).r₂ a₁).Outlet) = ⟨j₁₀, j₂₀.1⟩ := by
    intro j
    have h1 : (⟨((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.1,
        ⟨((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.2.1, (tSeq j).2⟩⟩ :
        Σ a₁ : (P1.dec₁ l₀).r₁.Outlet, {i₂ : ((P1.dec₁ l₀).r₂ a₁).Outlet // (P1.dec₁ l₀).isPlus2 i₂ = true}) =
        ⟨j₁₀, j₂₀⟩ := eq_of_heq (Sigma.mk.inj (hs_hdl_eq j)).2
    exact congrArg (fun q : Σ a₁ : (P1.dec₁ l₀).r₁.Outlet,
      {i₂ : ((P1.dec₁ l₀).r₂ a₁).Outlet // (P1.dec₁ l₀).isPlus2 i₂ = true} =>
      (⟨q.1, q.2.1⟩ : Σ a₁ : (P1.dec₁ l₀).r₁.Outlet, ((P1.dec₁ l₀).r₂ a₁).Outlet)) h1
  let GSeq : ∀ j : Fin m₀, SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P1.T6₁ l₀).tower.terminalBoundary (sSeq j)) (P1.T6₁ l₀).Φ ((P1.T6₁ l₀).D_o (sSeq j)) ((P1.T6₁ l₀).U_mod (sSeq j)) :=
    fun j => P1.cap7_pos l₀ (tSeq j)
  -- Step 4: Precompact open working room `Ω_pre ⊆ Ω` around `h₂(h) ∪ slot(h) ∪ K_G`, and local compact `K_keep`!
  have hh2_W : ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).support ⊆ (P1.T6₁ l₀).W :=
    ((congrArg Tower.support ((P1.dec₁ l₀).eq₂ j₁₀) ▸ Tower.child_subset _ j₂₀.1).trans
      (congrArg Tower.support (P1.dec₁ l₀).eq₁ ▸ Tower.child_subset _ j₁₀)).trans
      (subset_union_left.trans (P1.T6₁ l₀).base_sub)
  have hh2_cpt : IsCompact ((P1.T6₁ l₀).Φ '' ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).support) :=
    ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).compact_support.image_of_continuousOn
      ((P1.T6₁ l₀).smooth.continuousOn.mono hh2_W)
  let K_G : Set M := ⋃ j : Fin m₀, range (GSeq j).disc.disc.core
  have hKG_cpt : IsCompact K_G := isCompact_iUnion fun j => isCompact_range (GSeq j).disc.disc.core.continuous
  let K_work : Set M := (P1.T6₁ l₀).Φ '' ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).support ∪ (P1.slot_r3 h).closedCarrier ∪ K_G
  have hKwork_cpt : IsCompact K_work := (hh2_cpt.union (P1.slot_r3 h).isCompact_closedCarrier).union hKG_cpt
  have hKwork_Ω : K_work ⊆ Ω :=
    union_subset (union_subset hH2_Ω ((P1.slot_r3 h).closedCarrier_sub_U.trans hW_Ω))
      (iUnion_subset fun j => hCaps_Ω ⟨l₀, tSeq j⟩ (hs_hdl_eq j))
  obtain ⟨Ω_pre, hΩpre_open, hKwork_Ωpre, hΩpre_cpt, hΩpre_cl_Ω⟩ :=
    close3A_exists_precompact_open hKwork_cpt hΩ_open hKwork_Ω
  have hLnear_fin : {l : OG.κ | ((P1.T6₁ l).baseCarrier ∩ closure Ω_pre).Nonempty}.Finite :=
    close3A_locallyFinite_finite_inter_compact hLF_base hΩpre_cpt
  let L_near : Finset OG.κ := hLnear_fin.toFinset
  have hUA1near_fin : {h' : CdxUltra3ARichHdl P1 | (closure (P1.U_A1 h') ∩ closure Ω_pre).Nonempty}.Finite :=
    close3A_locallyFinite_finite_inter_compact hLF_UA1 hΩpre_cpt
  let UA1_near : Finset (CdxUltra3ARichHdl P1) := hUA1near_fin.toFinset
  have hD3near_fin : {h' : CdxUltra3ARichHdl P1 | (range (P1.D_pos3 h').disc.core ∩ closure Ω_pre).Nonempty}.Finite :=
    close3A_locallyFinite_finite_inter_compact hLF_D3 hΩpre_cpt
  let D3_near : Finset (CdxUltra3ARichHdl P1) := hD3near_fin.toFinset
  have hCapnear_fin : {a : {a : CdxUltra3APlusTerm P1 // cdxUltra3A_termHandle P1 a ∉ insert h todo} |
      (range (P1.cap7_pos a.1.1 a.1.2).disc.disc.core ∩ closure Ω_pre).Nonempty}.Finite :=
    close3A_locallyFinite_finite_inter_compact (hLF_cap.comp_injective Subtype.val_injective) hΩpre_cpt
  let Cap_near := hCapnear_fin.toFinset
  let K_keep : Set M :=
    (⋃ l ∈ L_near, if l = l₀ then ∅ else (P1.T6₁ l).baseCarrier) ∪
    (⋃ h' ∈ UA1_near, closure (P1.U_A1 h')) ∪
    (⋃ h' ∈ D3_near, range (P1.D_pos3 h').disc.core) ∪
    (⋃ a ∈ Cap_near, range (P1.cap7_pos a.1.1 a.1.2).disc.disc.core) ∪
    (⋃ h' ∈ todo, (P1.slot_r3 h').closedCarrier)
  have hKkeep_cpt : IsCompact K_keep :=
    ((((L_near.finite_toSet.isCompact_biUnion fun l _ => by
        split_ifs; exact isCompact_empty; exact (P1.T6₁ l).isCompact_baseCarrier).union
      (UA1_near.finite_toSet.isCompact_biUnion fun h' _ => P1.hUA1_cpt h')).union
      (D3_near.finite_toSet.isCompact_biUnion fun h' _ =>
        isCompact_range (P1.D_pos3 h').disc.core.continuous)).union
      (Cap_near.finite_toSet.isCompact_biUnion fun a _ =>
        isCompact_range (P1.cap7_pos a.1.1 a.1.2).disc.disc.core.continuous)).union
      (todo.finite_toSet.isCompact_biUnion fun h' _ => (P1.slot_r3 h').isCompact_closedCarrier)
  have hKkeep_sub_Zinv : K_keep ⊆ Z_inv := by
    rintro x ((((h1 | h2) | h3) | h4) | h5)
    · rcases mem_iUnion₂.mp h1 with ⟨l, _, hl⟩
      split_ifs at hl; exact hl.elim
      exact Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hl⟩))))
    · rcases mem_iUnion₂.mp h2 with ⟨h', _, hh'⟩
      exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h', hh'⟩))))
    · rcases mem_iUnion₂.mp h3 with ⟨h', _, hh'⟩
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h', hh'⟩)))
    · rcases mem_iUnion₂.mp h4 with ⟨a, _, ha⟩
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨a, ha⟩))
    · rcases mem_iUnion₂.mp h5 with ⟨h', hh't, hh'⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨h', Finset.mem_insert_of_mem hh't, hh'⟩)
  -- Step 5: Guard ball `cdxS1_richGuardBall_exists` + precompact slot subroom `U_A2 ⊆ P1.W_h h ∩ Ω_pre`!
  obtain ⟨r_guard, hrg_pos, hBg_rem2, hBg_cpt, hSlot_Bg⟩ := cdxS1_richGuardBall_exists P1 h
  let z_guard : ℂ := cdxS1_richPosGuard P1 h
  let Bg : Set M := cdxS1_richGuardMap P1 h '' closedBall z_guard r_guard
  let Z_slot : Set M := K_G ∪ range C_thin.disc.core ∪ range SR.b_m.map ∪ K_keep ∪ Bg
  have hZslot_cl : IsClosed Z_slot :=
    ((((hKG_cpt.union (isCompact_range C_thin.disc.core.continuous)).union
      (isCompact_range SR.b_m.isEmbedding.continuous)).union hKkeep_cpt).union hBg_cpt).isClosed
  have hSlot_disj_Kkeep : Disjoint (P1.slot_r3 h).closedCarrier K_keep := by
    have hst := cdxUltra3A_richSlot_static P1
    refine ((((disjoint_iUnion₂_right.mpr fun l _ => by
        split_ifs with hEq; exact disjoint_empty _; exact (routeB07B_H5U_disj_foreign_base P1 (Ne.symm hEq)).mono_left
          ((P1.slot_r3 h).closedCarrier_sub_U.trans (P1.hWh_sub_H5U h))).union_right
      (disjoint_iUnion₂_right.mpr fun h' _ => hst.2.2.2.1 h h')).union_right
      (disjoint_iUnion₂_right.mpr fun h' _ => hst.2.2.2.2 h h')).union_right
      (disjoint_iUnion₂_right.mpr fun a _ => hst.2.1 h a.1.1 a.1.2)).union_right
      (disjoint_iUnion₂_right.mpr fun h' hh't => hst.2.2.1 fun hEq => hh_ntodo (hEq ▸ hh't))
  have hSlot_disj_Zslot : Disjoint (P1.slot_r3 h).closedCarrier Z_slot :=
    ((((disjoint_iUnion_right.mpr fun j => (cdxUltra3A_richSlot_static P1).2.1 h l₀ (tSeq j)).union_right
      (hC_slots h (Finset.mem_insert_self _ _)).symm.mono_right (fun _ ⟨u, hu⟩ => ⟨u, hCth_core u ▸ hu⟩)).union_right
      (hb_Zinv.symm.mono_left (subset_biUnion_of_mem (Finset.mem_insert_self h todo)))).union_right
      hSlot_disj_Kkeep).union_right hSlot_Bg
  obtain ⟨U_A2, hUA2_open, hSlot_UA2, _, hUA2_cl_sub, hUA2_cl_Zslot, hUA2_cl_base_nonReg⟩ :=
    cdxS1_rich_slot_subroom P1 h hCol hZslot_cl hΩpre_open hSlot_disj_Zslot
      ((subset_union_right.trans subset_union_left).trans hKwork_Ωpre)
  have hUA2_sub_Ωpre : U_A2 ⊆ Ω_pre := subset_closure.trans (hUA2_cl_sub.trans inter_subset_right)
  have hUA2_obs : Disjoint U_A2 OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext h.1 (P1.hWh_sub_H5U h (hUA2_cl_sub (subset_closure hx)).1)
  have hBg_eq : Bg = (P1.T6₁ l₀).Φ '' (((P1.dec₁ l₀).r₃ j₁₀ j₂₀.1).surface.parametrization ''
      (((P1.dec₁ l₀).r₃ j₁₀ j₂₀.1).surface.sites.planeInclusion '' closedBall z_guard r_guard)) := by
    simp only [Bg, image_image]; rfl
  -- Step 6: Verify remaining hypotheses and call `FillTwist_04A2b`!
  have hG_fin_m0 : ∀ j₁ j₂ : Fin m₀,
      {p : ClosedD2 × ClosedD2 | (j₁, p.1) ≠ (j₂, p.2) ∧
        (GSeq j₁).disc.disc.core p.1 = (GSeq j₂).disc.disc.core p.2}.Finite := fun j₁ j₂ => by
    refine (S0.cap7_fin ⟨l₀, (P1.ePlusTerm l₀ (tSeq j₁)).1⟩ ⟨l₀, (P1.ePlusTerm l₀ (tSeq j₂)).1⟩).subset
      fun p ⟨hne, hEq⟩ => ⟨fun hEq' => hne ?_, by simpa only [GSeq, P1.hcap7_pos_core] using hEq⟩
    have h1 := Prod.mk.inj hEq'
    have ht : tSeq j₁ = tSeq j₂ := (P1.ePlusTerm l₀).injective (Subtype.ext (eq_of_heq (Sigma.mk.inj h1.1).2))
    exact Prod.ext (hs_inj (congrArg Subtype.val ht)) h1.2
  have hG_open_own : ∀ j : Fin m₀, ∀ u : Euc2, ‖u‖ < 1 →
      (GSeq j).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P1.T6₁ l₀).baseCarrier := fun j u hu => by
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have hcore := (GSeq j).disc.disc.extMap_eq (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hcore]
    exact cdxS2P2_rich_original_open_core_clear P1 l₀ (tSeq j) uD (mem_ball_zero_iff.mpr hu) l₀
  have hKkeep_G_fin : ∀ j : Fin m₀, {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ K_keep}.Finite := fun j => by
    have hsub : {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ K_keep} ⊆
        ⋃ a ∈ Cap_near, {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ range (P1.cap7_pos a.1.1 a.1.2).disc.disc.core} := by
      intro u hu
      rcases hu with (((h1 | h2) | h3) | h4) | h5
      · exfalso; rcases mem_iUnion₂.mp h1 with ⟨l, _, hl⟩
        split_ifs at hl with hEq; exact hl
        exact Set.disjoint_left.mp (routeB07B_cap7_foreign_base P1 l₀ (tSeq j) l (Ne.symm hEq)) ⟨u, rfl⟩ hl
      · exfalso; rcases mem_iUnion₂.mp h2 with ⟨h', _, hh'⟩
        exact Set.disjoint_left.mp (P1.hWh_disj_cap7 h' l₀ (tSeq j)) ((P1.hUA1_cl_sub h' hh').1) ⟨u, rfl⟩
      · exfalso; rcases mem_iUnion₂.mp h3 with ⟨h', _, hh'⟩
        exact Set.disjoint_left.mp (P1.hWh_disj_cap7 h' l₀ (tSeq j))
          (P1.hVext_sub_W h' (P1.hDpos3_sub_Vext h' ((P1.D_pos3 h').disc.range_core_subset hh'))) ⟨u, rfl⟩
      · rcases mem_iUnion₂.mp h4 with ⟨a, ha, hmem⟩
        exact mem_iUnion₂.mpr ⟨a, ha, hmem⟩
      · exfalso; rcases mem_iUnion₂.mp h5 with ⟨h', _, hh'⟩
        exact Set.disjoint_left.mp (P1.hWh_disj_cap7 h' l₀ (tSeq j)) ((P1.slot_r3 h').closedCarrier_sub_U hh') ⟨u, rfl⟩
    refine (Cap_near.finite_toSet.biUnion fun a _ => ?_).subset hsub
    have hne_idx : (⟨l₀, (P1.ePlusTerm l₀ (tSeq j)).1⟩ : Σ m, (C1.T6 m).tower.Terminal) ≠
        ⟨a.1.1, (P1.ePlusTerm a.1.1 a.1.2).1⟩ := fun hEq => by
      rcases a with ⟨⟨la, ta⟩, ha_n⟩
      have hll : la = l₀ := (congrArg Sigma.fst hEq).symm; subst hll
      have ht : tSeq j = ta := (P1.ePlusTerm l₀).injective (Subtype.ext (eq_of_heq (Sigma.mk.inj hEq).2))
      exact ha_n (by rw [← ht, hs_hdl_eq j]; exact Finset.mem_insert_self _ _)
    refine ((S0.cap7_fin ⟨l₀, (P1.ePlusTerm l₀ (tSeq j)).1⟩ ⟨a.1.1, (P1.ePlusTerm a.1.1 a.1.2).1⟩).image Prod.fst).subset ?_
    rintro u ⟨w, hw⟩
    refine ⟨(u, w), ⟨fun hEq => hne_idx (Prod.mk.inj hEq).1, ?_⟩, rfl⟩
    rw [← P1.hcap7_pos_core l₀ (tSeq j) u, ← P1.hcap7_pos_core a.1.1 a.1.2 w]; exact hw.symm
  have hKkeep_disj_h2_sdiff : Disjoint K_keep
      ((P1.T6₁ l₀).Φ '' ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).support \
        (P1.T6₁ l₀).Φ '' (((P1.dec₁ l₀).r₃ j₁₀ j₂₀.1).surface.parametrization ''
          (((P1.dec₁ l₀).r₃ j₁₀ j₂₀.1).surface.sites.planeInclusion '' ball z_guard r_guard))) := by
    have hh2_sub_base : (P1.T6₁ l₀).Φ '' ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).support ⊆ (P1.T6₁ l₀).baseCarrier :=
      (image_mono ((congrArg Tower.support ((P1.dec₁ l₀).eq₂ j₁₀) ▸ Tower.child_subset _ j₂₀.1).trans
        ((congrArg Tower.support (P1.dec₁ l₀).eq₁ ▸ Tower.child_subset _ j₁₀).trans subset_union_left))).trans subset_union_left
    rw [Set.disjoint_left]; rintro x ((((h1 | h2) | h3) | h4) | h5) ⟨hx2, hxnb⟩
    · rcases mem_iUnion₂.mp h1 with ⟨l, _, hl⟩
      split_ifs at hl with hEq; exact hl
      exact Set.disjoint_left.mp (routeB07B_base_pw_disj P1 hEq) hl (hh2_sub_base hx2)
    · rcases mem_iUnion₂.mp h2 with ⟨h', _, hh'⟩
      by_cases heq : h' = h
      · subst heq; exact (P1.hUA1_cl_sub h' hh').2 (hh2_sub_base hx2)
      · exact Set.disjoint_left.mp (P1.hWh_disj_other_h2 h' h heq) (P1.hUA1_cl_sub h' hh').1 hx2
    · rcases mem_iUnion₂.mp h3 with ⟨h', _, hh'⟩
      by_cases heq : h' = h
      · subst heq
        rcases hh' with ⟨u, rfl⟩
        have hu0 := P1.hDpos3_core_inter_base h' u (hh2_sub_base hx2)
        rw [hu0, cdxS1_richPosGuard_hit P1 h'] at hxnb
        exact hxnb ⟨_, ⟨_, ⟨z_guard, mem_ball_self hrg_pos, rfl⟩, rfl⟩, rfl⟩
      · exact Set.disjoint_left.mp (P1.hWh_disj_other_h2 h' h heq)
          (P1.hVext_sub_W h' (P1.hDpos3_sub_Vext h' ((P1.D_pos3 h').disc.range_core_subset hh'))) hx2
    · rcases mem_iUnion₂.mp h4 with ⟨a, _, ha⟩
      exact Set.disjoint_left.mp (routeB07B_cap7_diffHdl_disj_h2 P1 a.1 h
        (fun hEq => a.2 (hEq ▸ Finset.mem_insert_self _ _))) ha hx2
    · rcases mem_iUnion₂.mp h5 with ⟨h', hh't, hh'⟩
      exact Set.disjoint_left.mp (P1.hWh_disj_other_h2 h' h fun hEq => hh_ntodo (hEq ▸ hh't))
        ((P1.slot_r3 h').closedCarrier_sub_U hh') hx2
  obtain ⟨C_out, hCout_open, hCout_core_sub, hCout_gen, hCout_bal, _, hCout_G, hCout_base0, hCout_Kkeep⟩ :=
    p1bStep3_fillTwist_clear_cap_off_handle_cap7Pos_guardBall (P1.T6₁ l₀) (P1.dec₁ l₀)
      (cdxS1_rich_grafted_col P1 hCol l₀) j₁₀ j₂₀.1 sSeq hs_inj hs_handle GSeq hG_fin_m0 hG_open_own
      C_thin hCth_gen
      ((hCth_fr_disj_Zinv.mono_left C_thin.disc.range_core_subset).mono_right
        ((subset_iUnion _ l₀).trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      (hb_Zinv.mono_right ((subset_iUnion _ l₀).trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      (fun j => (cdxS1_rich_mvf_disj_cap7 P1 k i₁ l₀ (tSeq j)).mono_left
        (SR.V_seam_bdy.trans (subset_closure.trans (subset_union_right.trans subset_union_left))))
      hrg_pos hBg_rem2 hKkeep_cpt
      ((hCth_fr_disj_Zinv.mono_left C_thin.disc.range_core_subset).mono_right hKkeep_sub_Zinv)
      (hb_Zinv.mono_right hKkeep_sub_Zinv) hKkeep_G_fin hKkeep_disj_h2_sdiff
      hΩpre_open (fun j => ((subset_iUnion _ j).trans subset_union_right).trans hKwork_Ωpre)
      hΩpre_open ((subset_union_left.trans subset_union_left).trans hKwork_Ωpre)
      hUA2_open hUA2_cl_base_nonReg
      (by rw [← hBg_eq]; exact hUA2_cl_Zslot.mono subset_closure subset_union_right)
      (fun j => hUA2_cl_Zslot.mono_right ((subset_iUnion _ j).trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      (hUA2_cl_Zslot.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      (hUA2_cl_Zslot.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      (hUA2_cl_Zslot.mono subset_closure (subset_union_right.trans subset_union_left))
      hΩ_open (hCth_open_sub.trans hC_open)
      (subset_closure.trans hΩpre_cl_Ω) (subset_closure.trans hΩpre_cl_Ω)
      (hUA2_sub_Ωpre.trans (subset_closure.trans hΩpre_cl_Ω))
      (fun K_avoid hKav_cl hKav_disj N =>
        cdxS1_slot_split_in_subroom (P1.slot_r3 h) hUA2_open hUA2_obs hSlot_UA2 hKav_cl hKav_disj.symm N)
  -- Step 7: Verify `CdxUltra3ARichCapLoopState P1 Ω todo C_out`!
  have hCout_core_env : range C_out.disc.core ⊆ range C_thin.disc.framing ∪ Ω_pre := by
    intro y hy
    rcases hCout_core_sub hy with ((h1 | h2) | h3) | h4
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inr h3
    · exact Or.inr (hUA2_sub_Ωpre h4)
  have hFar_disj : ∀ {X : Set M}, X ⊆ Z_inv → Disjoint X (closure Ω_pre) →
      Disjoint (range C_out.disc.core) X := fun {X} hXZ hXfar =>
    Disjoint.mono_left hCout_core_env (Disjoint.union_left
      (hCth_fr_disj_Zinv.mono_right hXZ) (hXfar.symm.mono_left subset_closure))
  refine ⟨C_out, hCout_open, hCout_gen, hCout_bal.trans hCth_bal, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = l₀
    · subst hl; exact hCout_base0
    · by_cases hne : ((P1.T6₁ l).baseCarrier ∩ closure Ω_pre).Nonempty
      · refine hCout_Kkeep.mono_right ?_
        have hmem : l ∈ L_near := hLnear_fin.mem_toFinset.mpr hne
        exact (fun _ hx => mem_iUnion₂.mpr ⟨l, hmem, by simp [hl, hx]⟩ : _ ⊆ _).trans
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      · exact hFar_disj ((subset_iUnion _ l).trans (subset_union_left.trans
          (subset_union_left.trans (subset_union_left.trans subset_union_left))))
          (Set.not_nonempty_iff_eq_empty.mp hne |> Set.disjoint_iff_inter_eq_empty.mpr)
  · intro h'
    by_cases hne : (closure (P1.U_A1 h') ∩ closure Ω_pre).Nonempty
    · exact hCout_Kkeep.mono_right ((subset_biUnion_of_mem (hUA1near_fin.mem_toFinset.mpr hne)).trans
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
    · exact hFar_disj ((subset_iUnion _ h').trans (subset_union_right.trans
        (subset_union_left.trans (subset_union_left.trans subset_union_left))))
        (Set.not_nonempty_iff_eq_empty.mp hne |> Set.disjoint_iff_inter_eq_empty.mpr)
  · intro h'
    by_cases hne : (range (P1.D_pos3 h').disc.core ∩ closure Ω_pre).Nonempty
    · exact hCout_Kkeep.mono_right ((subset_biUnion_of_mem (hD3near_fin.mem_toFinset.mpr hne)).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left)))
    · exact hFar_disj ((subset_iUnion _ h').trans (subset_union_right.trans
        (subset_union_left.trans subset_union_left)))
        (Set.not_nonempty_iff_eq_empty.mp hne |> Set.disjoint_iff_inter_eq_empty.mpr)
  · intro a ha_ntodo
    by_cases hah : cdxUltra3A_termHandle P1 a = h
    · rcases a with ⟨la, ta⟩
      have hll : la = l₀ := congrArg Sigma.fst hah
      subst hll
      have hmemT : ta ∈ T_h_fin := (Set.toFinite T_h_set).mem_toFinset.mpr hah
      let j : Fin m₀ := eT.symm ⟨ta, hmemT⟩
      have htj : tSeq j = ta := congrArg Subtype.val (eT.apply_symm_apply ⟨ta, hmemT⟩)
      simpa only [GSeq, htj] using hCout_G j
    · have ha_nin : cdxUltra3A_termHandle P1 a ∉ insert h todo := by
        rw [Finset.mem_insert]; push Not; exact ⟨hah, ha_ntodo⟩
      let a' : {a : CdxUltra3APlusTerm P1 // cdxUltra3A_termHandle P1 a ∉ insert h todo} := ⟨a, ha_nin⟩
      by_cases hne : (range (P1.cap7_pos a.1 a.2).disc.disc.core ∩ closure Ω_pre).Nonempty
      · exact hCout_Kkeep.mono_right ((subset_biUnion_of_mem (f := fun q : {a : CdxUltra3APlusTerm P1 //
            cdxUltra3A_termHandle P1 a ∉ insert h todo} => range (P1.cap7_pos q.1.1 q.1.2).disc.disc.core)
          (hCapnear_fin.mem_toFinset.mpr hne)).trans (subset_union_right.trans subset_union_left))
      · exact hFar_disj ((subset_iUnion (fun q : {a : CdxUltra3APlusTerm P1 //
            cdxUltra3A_termHandle P1 a ∉ insert h todo} => range (P1.cap7_pos q.1.1 q.1.2).disc.disc.core) a').trans
          (subset_union_right.trans subset_union_left))
          (Set.not_nonempty_iff_eq_empty.mp hne |> Set.disjoint_iff_inter_eq_empty.mpr)
  · intro h' hh't
    exact hCout_Kkeep.mono_right ((subset_biUnion_of_mem hh't).trans subset_union_right)

/-- **UNCONDITIONAL CLOSURE OF `P1BStep3P181S3_S1_ClearSrawRich` (`P3_pre_rich`)**! -/
theorem routeB_p181s3_s1_clearSrawRich_uncond :
    P1BStep3P181S3_S1_ClearSrawRich :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ C1 hCol S0 P0 P1 =>
    cdxUltra3A_richClear_of_oneHandleClear P1 (routeB07B_oneHandleClear hCol P1)

/-- **Rich Step 1 Assembly from ONLY Two Non-Vacuous Pieces (`P1_rich` and `P2_rich`, `k = 2`)**! -/
theorem routeB_p181s3_step1_of_two_rich_pieces
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_p181s3_step1_of_rich_pieces hP1 routeB_p181s3_s1_clearSrawRich_uncond hP2

/-- **Frozen Pillar B `Poincare4DModern.Core.hP1B_v3` from ONLY Two Non-Vacuous Rich Pieces (`k = 2`)**! -/
theorem routeB_p181s3_hP1B_v3_of_two_rich_pieces
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_rich_pieces hP1 routeB_p181s3_s1_clearSrawRich_uncond hP2

end RouteB07BCloseClearSrawRich

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB07B_oneHandleClear
#print axioms Poincare4DModern.Core.routeB_p181s3_s1_clearSrawRich_uncond
#print axioms Poincare4DModern.Core.routeB_p181s3_step1_of_two_rich_pieces
#print axioms Poincare4DModern.Core.routeB_p181s3_hP1B_v3_of_two_rich_pieces
