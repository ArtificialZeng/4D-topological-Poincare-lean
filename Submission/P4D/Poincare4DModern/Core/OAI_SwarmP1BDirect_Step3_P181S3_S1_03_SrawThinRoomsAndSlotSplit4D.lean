import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_02_CloseClearSrawRich4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_R3_01_BuildSlotR3_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_08_GuardedLifts4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_02_GraftAndRetag4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — `P1_rich` Components: `S_raw_thin`, Clean Handle Rooms `W_h`,
# Live Stage-3 Slots `slot_r3`, Field (D) Split, and Reduced `hP1B_v3` Assembly
(`OAI_SwarmP1BDirect_Step3_P181S3_S1_03_SrawThinRoomsAndSlotSplit4D`)

Unconditionally constructs and wires the complete `S_raw_thin`, clean precompact handle-room `W_h`,
guarded Stage-2 base-lift, and `slot_r3` + Field (D) splitting infrastructure for
`P1BStep3P181S3_S1_Piece1Rich`:
1. **`P181S3S1_03CleanRoomsPkg`** & **`p1bStep3_p181s3_s1_03_build_srawThin_and_rooms`**:
   For ANY `(hCol, P0)`, builds normal-thinned `P0_thin` (`S_raw_thin := P0_thin.S_raw`), global
   closed `Z_Sraw`, pairwise-disjoint precompact clean handle rooms `W_orig h := U_room h \ Z_Sraw`
   (containing `r₃⁺`, `U_minus`, and the far handle torus while avoiding `Z_Sraw`, `OG.obstacleWExt`,
   all `cap7_gp⁺`, and all other `(+)`-side `h₂`), and guarded `UniEngStage2BaseLiftPkg` on every
   handle.
2. **`p1bStep3_p181s3_s1_03_piece1Rich_of_graftedBase_and_envs`**:
   Given ANY thinned `P0'`, grafted base `base : ∀ k, CdxS1GraftedBase P0' k`, clean rooms `W`,
   and ONE `env : P1BStep3UniDualHandleEnv ... (W h)` per handle, unconditionally splits every
   `env` via `routeB_split_handleEnv_to_h3Patch_and_liveSlot` into `(U_A1, V_ext, O_F, b_F, F_patch,
   z_patch, b_pos3, F_pos3, D_pos3, slot_r3)` and constructs literal
   `P1BStep3P181S3_Step1Piece1RichData C1 S0 P0`!
3. **`p1bStep3_p181s3_s1_03_piece1Rich_of_preparedGraftEnvs`** &
   **`p1bStep3_p181s3_s1_03_hP1B_v3_of_preparedGraftEnvs_and_P2`**:
   Transports the already-built `W_orig` clean rooms across any grafted `base`, eliminating every
   room, thinning, planar patch, height-3 dual, and `slot_r3` obligation from `P1_rich` and chaining
   directly with `S1_02`'s unconditional `ClearSrawRich` closure into frozen
   `Poincare4DModern.Core.hP1B_v3`!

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

section SrawThinRoomsAndSlotSplit

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

/-! ## Section 1 — Grafted Handle-Index Transport & Preserved Collar Shrinkage -/

private lemma s1_03_outlet_factor_cast
    {r₂ r₂' : TowerStage .uncapped} (h : r₂ = r₂') (i₂ : r₂.Outlet) :
    (h ▸ i₂ : r₂'.Outlet).1.2 = i₂.1.2 := by
  subst h; rfl

private lemma s1_03_cast_outlet_inj
    {r₁ r₁' : TowerStage .uncapped} (e : r₁ = r₁') {a b : r₁.Outlet}
    (h : (e ▸ a : r₁'.Outlet) = (e ▸ b : r₁'.Outlet)) : a = b := by
  subst e; exact h

/-- Canonical map from grafted `(+)`-handles to original Stage-0 `(+)`-handles via `hr1_eq, hr2_eq`. -/
def p181s3_s1_03_toOrigHdl
    {P0' : P1BStep3Prop181Step0Data C1 S0}
    (base : ∀ k, CdxS1GraftedBase P0' k)
    (h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec)) :
    CdxUltra3AHandleIdx S0 :=
  ⟨h.1, (base h.1).hr1_eq ▸ h.2.1,
    ⟨(base h.1).hr2_eq h.2.1 ▸ h.2.2.1, by
      have hf := s1_03_outlet_factor_cast ((base h.1).hr2_eq h.2.1) h.2.2.1
      simpa only [SixLevelTowerDecomp.isPlus2, hf] using h.2.2.2⟩⟩

theorem p181s3_s1_03_toOrigHdl_injective
    {P0' : P1BStep3Prop181Step0Data C1 S0}
    (base : ∀ k, CdxS1GraftedBase P0' k) :
    Function.Injective (p181s3_s1_03_toOrigHdl base) := by
  rintro ⟨k₁, i₁, ⟨i₂, hi₂⟩⟩ ⟨k₂, j₁, ⟨j₂, hj₂⟩⟩ hEq
  have hk : k₁ = k₂ := congrArg Sigma.fst hEq
  subst hk
  have h2 : (⟨(base k₁).hr1_eq ▸ i₁, ⟨(base k₁).hr2_eq i₁ ▸ i₂, by
      have hf := s1_03_outlet_factor_cast ((base k₁).hr2_eq i₁) i₂
      simpa only [SixLevelTowerDecomp.isPlus2, hf] using hi₂⟩⟩ :
      Σ a₁ : (S0.dec k₁).r₁.Outlet,
        {a₂ : ((S0.dec k₁).r₂ a₁).Outlet // (S0.dec k₁).isPlus2 a₂ = true}) =
      ⟨(base k₁).hr1_eq ▸ j₁, ⟨(base k₁).hr2_eq j₁ ▸ j₂, by
      have hf := s1_03_outlet_factor_cast ((base k₁).hr2_eq j₁) j₂
      simpa only [SixLevelTowerDecomp.isPlus2, hf] using hj₂⟩⟩ :=
    eq_of_heq (Sigma.mk.inj hEq).2
  have h1c : ((base k₁).hr1_eq ▸ i₁ : (S0.dec k₁).r₁.Outlet) = (base k₁).hr1_eq ▸ j₁ :=
    congrArg Sigma.fst h2
  have hi1 : i₁ = j₁ := s1_03_cast_outlet_inj (base k₁).hr1_eq h1c
  subst hi1
  have h2c : ((base k₁).hr2_eq i₁ ▸ i₂ : ((S0.dec k₁).r₂ ((base k₁).hr1_eq ▸ i₁)).Outlet) =
      (base k₁).hr2_eq i₁ ▸ j₂ :=
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h2).2)
  have hi2 : i₂ = j₂ := s1_03_cast_outlet_inj ((base k₁).hr2_eq i₁) h2c
  subst hi2
  rfl

/-- Preserved `collar_L_shrunk` on any grafted base `B : CdxS1GraftedBase P0' k`. -/
theorem p181s3_s1_03_grafted_collar_L_shrunk
    (hCol : P1BStep3CollarAndLShrunk C1)
    {P0' : P1BStep3Prop181Step0Data C1 S0}
    {k : OG.κ} (B : CdxS1GraftedBase P0' k) (i₁ : B.dec.r₁.Outlet) :
    Disjoint (range B.T6.collar.collarMap ∪ B.T6.Φ '' B.T6.L)
      (B.T6.Φ '' (B.dec.h₁ i₁).support) := by
  have hCL_sub : range B.T6.collar.collarMap ∪ B.T6.Φ '' B.T6.L ⊆
      range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L :=
    union_subset (B.hCol_eq ▸ subset_union_left) (B.hL_img_sub.trans subset_union_right)
  refine Disjoint.mono hCL_sub (B.h1_sub i₁)
    (Disjoint.union_right (hCol k (S0.dec k) (B.hr1_eq ▸ i₁)) ?_)
  refine (P0'.U_clean_disj_r1_L_col k (B.hr1_eq ▸ i₁)).symm.mono ?_ subset_closure
  rintro x (hxC | hxL)
  · exact Or.inr hxC
  · exact Or.inl (image_mono subset_union_right hxL)

/-! ## Section 2 — Unconditional `S_raw_thin`, Clean Handle Rooms `W_orig`, and Guarded Lifts -/

/-- Complete prepared `S_raw_thin` + clean precompact handle rooms `W_orig h := U_room h \ Z_Sraw`
+ guarded Stage-2 base-lift package over any admissible Step-0 input `(hCol, P0)`. -/
structure P181S3S1_03CleanRoomsPkg (P0 : P1BStep3Prop181Step0Data C1 S0) where
  Q : CdxUltra3APreparedLifts P0
  G_lift : ∀ k, CdxUltra3AGuardedLiftData Q k
  B_lift : ∀ h : CdxUltra3AHandleIdx S0,
    UniEngStage2BaseLiftPkg (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1
      (Q.R.U_room h) (cdxUltra3A_minusRoom Q.R h) (cdxUltra3A_Krest h)
      (cdxUltra3A_Zraw Q.P0_thin) (G_lift h.1).K_priv
  W_orig : CdxUltra3AHandleIdx S0 → Set M
  hWorig_eq : ∀ h, W_orig h = Q.R.U_room h \ cdxUltra3A_Zraw Q.P0_thin
  hWorig_open : ∀ h, IsOpen (W_orig h)
  hWorig_cpt : ∀ h, IsCompact (closure (W_orig h))
  hWorig_sub_H5U : ∀ h, W_orig h ⊆ H5.U h.1
  hWorig_pw : Pairwise fun h₁ h₂ => Disjoint (W_orig h₁) (W_orig h₂)
  hWorig_disj_Sraw : ∀ h l j₁, Disjoint (W_orig h) (Q.P0_thin.S_raw l j₁).closedCarrier
  hWorig_disj_cap7 : ∀ h a, Disjoint (W_orig h) (cdxUltra3A_capCore S0 a)
  hWorig_disj_other_h2 : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (W_orig h₁) (cdxUltra3A_plusSubtree S0 h₂)
  hWorig_contains_r3 : ∀ h,
    (C1.T6 h.1).Φ '' ((S0.dec h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆ W_orig h
  hWorig_contains_Uminus : ∀ h, cdxUltra3A_minusRoom Q.R h ⊆ W_orig h
  hWorig_contains_farTor : ∀ h,
    (C1.T6 h.1).Φ '' (((S0.dec h.1).r₂ h.2.1).surface.chart ''
      ((((S0.dec h.1).r₂ h.2.1).surface.sites.torusInclusion h.2.2.1.1.1.1 ''
        (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ ({(0 : ℂ)} : Set ℂ))) ⊆ W_orig h

/-- Unconditionally constructs `S_raw_thin`, globally pairwise-disjoint clean handle rooms
`W_orig h := U_room h \ Z_Sraw`, and guarded Stage-2 base lifts for every `(+)`-handle! -/
theorem p1bStep3_p181s3_s1_03_build_srawThin_and_rooms
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0) :
    Nonempty (P181S3S1_03CleanRoomsPkg P0) := by
  obtain ⟨Q⟩ := cdxUltra3A_prepared_lifts hCol P0
  let G_lift : ∀ k, CdxUltra3AGuardedLiftData Q k :=
    fun k => Classical.choice (cdxUltra3A_guarded_lift_data Q k)
  let B_lift : ∀ h : CdxUltra3AHandleIdx S0,
      UniEngStage2BaseLiftPkg (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1
        (Q.R.U_room h) (cdxUltra3A_minusRoom Q.R h) (cdxUltra3A_Krest h)
        (cdxUltra3A_Zraw Q.P0_thin) (G_lift h.1).K_priv :=
    fun h => Classical.choice (cdxUltra3A_guarded_stage2_lift Q h (G_lift h.1))
  let W_orig : CdxUltra3AHandleIdx S0 → Set M := fun h => Q.R.U_room h \ cdxUltra3A_Zraw Q.P0_thin
  refine ⟨{
    Q := Q
    G_lift := G_lift
    B_lift := B_lift
    W_orig := W_orig
    hWorig_eq := fun _ => rfl
    hWorig_open := fun h => (Q.R.hRoom_open h).sdiff Q.H.hZ_cl
    hWorig_cpt := fun h => (Q.R.hRoom_cpt h).of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
    hWorig_sub_H5U := fun h => sdiff_subset.trans (subset_closure.trans (Q.R.hRoom_sub h))
    hWorig_pw := fun _ _ hne => (Q.R.hRoom_pw hne).mono
      (sdiff_subset.trans subset_closure) (sdiff_subset.trans subset_closure)
    hWorig_disj_Sraw := fun h l j₁ =>
      disjoint_left.mpr fun _ hx hS => hx.2 (mem_iUnion.mpr ⟨⟨l, j₁⟩, hS⟩)
    hWorig_disj_cap7 := fun h a =>
      (Q.R.hRoom_cap h a).mono_left (sdiff_subset.trans subset_closure)
    hWorig_disj_other_h2 := fun h₁ h₂ hne =>
      (Q.R.hRoom_other h₁ h₂ hne).mono_left (sdiff_subset.trans subset_closure)
    hWorig_contains_r3 := fun h =>
      subset_sdiff.mpr ⟨(image_mono (subset_union_left.trans subset_union_left)).trans (Q.R.hRoom_core h),
        (Q.H.hZ_disj_r3 h).symm⟩
    hWorig_contains_Uminus := fun h =>
      subset_sdiff.mpr ⟨Q.H.hUminus_sub h, (Q.H.hZ_disj_Uminus h).symm⟩
    hWorig_contains_farTor := fun h =>
      subset_sdiff.mpr ⟨?_, (Q.H.hZ_disj_farTor h).symm⟩ }⟩
  exact (image_mono (image_mono (prod_mono_left (image_mono
    (compl_subset_compl.mpr (image_mono (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3)))))))).trans
    ((image_mono subset_union_right).trans (Q.R.hRoom_core h))

/-! ## Section 3 — Complete `slot_r3` + Field (D) Split & `P1_rich` Assembly from Handle Envs -/

set_option maxHeartbeats 2400000 in
/-- **Full `P1BStep3P181S3_Step1Piece1RichData` Assembly from Thinned `P0'`, Grafted `base`,
Clean Rooms `W`, and Per-Handle `env : P1BStep3UniDualHandleEnv`**:
Unconditionally discharges EVERY sub-room `(U_A1, V_ext, O_F)`, embedded planar patch
`(b_F, F_patch, z_patch)`, height-3 exterior dual `(b_pos3, F_pos3, D_pos3)`, and live height-2
Stage-3 dual slot `slot_r3 : P1BStep3UniDualHandleSlot (env h)` via
`routeB_split_handleEnv_to_h3Patch_and_liveSlot`! -/
theorem p1bStep3_p181s3_s1_03_piece1Rich_of_graftedBase_and_envs
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P0 P0' : P1BStep3Prop181Step0Data C1 S0)
    (hC : ∀ k i₁, (P0'.S_raw k i₁).closedCarrier ⊆ (P0.S_raw k i₁).closedCarrier)
    (hM : ∀ k i₁, (P0'.S_raw k i₁).mvfClosedCarrier ⊆ (P0.S_raw k i₁).mvfClosedCarrier)
    (hU : P0'.U_clean = P0.U_clean)
    (base : ∀ k, CdxS1GraftedBase P0' k)
    (W : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec) → Set M)
    (hW_open : ∀ h, IsOpen (W h))
    (hW_sub : ∀ h, W h ⊆ H5.U h.1)
    (hW_pw : Pairwise fun h₁ h₂ => Disjoint (W h₁) (W h₂))
    (hW_S : ∀ h l j₁, Disjoint (W h) (P0'.S_raw l j₁).closedCarrier)
    (hW_C : ∀ h l t, Disjoint (W h) (range ((base l).cap7_pos t).disc.disc.core))
    (hW_H : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (W h₁)
      ((base h₂.1).T6.Φ '' ((base h₂.1).dec.h₂ h₂.2.1 h₂.2.2.1).support))
    (env : ∀ h, P1BStep3UniDualHandleEnv (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1 (W h)) :
    Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) := by
  classical
  let T6₁ := fun k => (base k).T6
  let dec₁ := fun k => (base k).dec
  let H := P181S3PlusHdl T6₁ dec₁
  let sp (h : H) := Classical.choice (routeB_split_handleEnv_to_h3Patch_and_liveSlot
    (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1
    (p181s3_s1_03_grafted_collar_L_shrunk hCol (base h.1) h.2.1) (env h))
  have hDbase (h : H) : range (sp h).D_pos3.disc.framing ∩ (T6₁ h.1).baseCarrier ⊆ range (sp h).F_patch.core :=
    (inter_subset_inter_left _ ((sp h).hDpos3_sub_Vext.trans subset_closure)).trans (sp h).hVext_inter_base
  exact ⟨{
    T6₁ := T6₁
    dec₁ := dec₁
    hL_img_sub := fun k => (base k).hL_img_sub
    hΦ_eqOn_r1r2 := fun k => (base k).hΦ_eqOn_r1r2
    hCol_eq := fun k => (base k).hCol_eq
    hr1_eq := fun k => (base k).hr1_eq
    hr2_eq := fun k i₁ => (base k).hr2_eq i₁
    h1_sub := fun k i₁ => by simpa only [hU] using (base k).h1_sub i₁
    hbase_sub := fun k => by simpa only [hU] using (base k).hbase_sub
    hminus_term_sub := fun k t => by simpa only [hU] using (base k).hminus_term_sub t
    hPlus_h2_img_eq := fun k i₁ i₂ hp => (base k).hPlus_h2_img_eq i₁ i₂ hp
    ePlusTerm := fun k => (base k).ePlusTerm
    cap7_pos := fun k t => (base k).cap7_pos t
    hcap7_pos_core := fun k t u => (base k).hcap7_pos_core t u
    hcap7_pos_fr := fun k t => (base k).hcap7_pos_fr t
    S_raw_thin := P0'.S_raw
    hSraw_thin_car := hC
    hSraw_thin_mvf := hM
    hSraw_thin_in_W := fun k i₁ => (base k).hSR_in_W i₁
    W_h := W
    U_A1 := fun h => (sp h).U_A1
    V_ext := fun h => (sp h).V_ext
    O_F := fun h => (sp h).O_F
    hWh_open := hW_open
    hWh_sub_H5U := hW_sub
    hWh_pw := hW_pw
    hWh_disj_Sraw := hW_S
    hWh_disj_cap7 := hW_C
    hWh_disj_other_h2 := hW_H
    hUA1_open := fun h => (sp h).hUA1_open
    hUA1_cpt := fun h => (sp h).hUA1_cpt
    hUA1_cl_sub := fun h => (sp h).hUA1_cl_sub
    hVext_open := fun h => (sp h).hVext_open
    hVext_sub_W := fun h => subset_closure.trans (sp h).hVext_cl_sub
    hOF_open := fun h => (sp h).hOF_open
    hOF_sub_W := fun h => subset_closure.trans (sp h).hOF_cl_sub
    hUA1_disj_OF := fun h => (sp h).hUA1_disj_OF
    b_F := fun h => (sp h).b_F
    F_patch := fun h => (sp h).F_patch
    z_patch := fun h => (sp h).z_patch
    hF_inj := fun h => (sp h).hF_inj
    hF_bij := fun h => (sp h).hF_bij
    hF_sub_OF := fun h => (sp h).hF_sub_OF
    hz_cont := fun h => (sp h).hz_cont
    hz_inj := fun h => (sp h).hz_inj
    hz_props := fun h => (sp h).hz_props
    hF_transv_of_plane := fun h => (sp h).hF_transv_of_plane
    b_pos3 := fun h => (sp h).b_pos3
    F_pos3 := fun h => (sp h).F_pos3
    D_pos3 := fun h => (sp h).D_pos3
    u₀ := fun _ => 0
    hu₀_open := fun _ => mem_ball_self zero_lt_one
    hFpos3_sub := fun h => (sp h).hFpos3_sub_UA1
    hDpos3_sub_Vext := fun h => (sp h).hDpos3_sub_Vext
    hFpos3_inter_D := fun h => (sp h).hFpos3_inter_D
    hFpos3_open_disj_D := fun h => (sp h).hFpos3_open_disj_D
    hDpos3_inj := fun h => (sp h).hDpos3_inj
    hDpos3_hit0 := fun h => (sp h).hHit0
    hDpos3_uniq0 := fun h => (sp h).hUniq0
    hDpos3_tr0 := fun h => (sp h).hTr0
    hDpos3_core_inter_base := fun h x hx =>
      (sp h).hUniq0 x (hDbase h ⟨(sp h).D_pos3.disc.range_core_subset (mem_range_self x), hx⟩)
    hDpos3_fr_disj_otherBase := fun h =>
      disjoint_left.mpr fun _ hx hy => hy.2 (hDbase h ⟨hx, hy.1⟩)
    env_r3 := env
    slot_r3 := fun h => (sp h).S_slot
    hSlot_disj_UA1 := fun h =>
      (sp h).hSlot_disj_P2.mono_right (subset_union_left.trans subset_union_left)
    hSlot_disj_Dpos3 := fun h =>
      (sp h).hSlot_disj_P2.mono_right
        ((sp h).D_pos3.disc.range_core_subset.trans
          ((sp h).hDpos3_sub_Vext.trans
            (subset_closure.trans (subset_union_right.trans subset_union_left)))) }⟩

/-- **Minimal Remaining `P1_rich` Kernel (`P1BStep3P181S3_S1_PreparedGraftEnvs`)**:
Given the ALREADY-CONSTRUCTED thinned spheres, clean handle rooms `W_orig`, and guarded Stage-2
base lifts (`P181S3S1_03CleanRoomsPkg P0`), supply ONLY a grafted `(-)`-side Stage-6 base `base`
and one live `P1BStep3UniDualHandleEnv` per handle inside `R.W_orig`. -/
def P1BStep3P181S3_S1_PreparedGraftEnvs : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (R : P181S3S1_03CleanRoomsPkg P0),
    ∃ (base : ∀ k, CdxS1GraftedBase R.Q.P0_thin k),
      Nonempty (∀ h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec),
        P1BStep3UniDualHandleEnv (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1
          (R.W_orig (p181s3_s1_03_toOrigHdl base h)))

/-- **`P1_rich` Reduction to Prepared Graft + Handle Envs**:
Discharges `S_raw_thin`, `W_h`, `(U_A1, V_ext, O_F)`, `(F_patch, z_patch)`, `(F_pos3, D_pos3)`,
and `slot_r3` completely! -/
theorem p1bStep3_p181s3_s1_03_piece1Rich_of_preparedGraftEnvs
    (hEnv : P1BStep3P181S3_S1_PreparedGraftEnvs) :
    P1BStep3P181S3_S1_Piece1Rich := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0
  obtain ⟨R⟩ := p1bStep3_p181s3_s1_03_build_srawThin_and_rooms hCol P0
  obtain ⟨base, ⟨env⟩⟩ := hEnv ε P OG D H5 C1 hCol S0 P0 R
  let eH := p181s3_s1_03_toOrigHdl base
  have heH_inj : Function.Injective eH := p181s3_s1_03_toOrigHdl_injective base
  refine p1bStep3_p181s3_s1_03_piece1Rich_of_graftedBase_and_envs hCol P0 R.Q.P0_thin
    R.Q.hC R.Q.hM R.Q.hU base (fun h => R.W_orig (eH h))
    (fun h => R.hWorig_open (eH h))
    (fun h => R.hWorig_sub_H5U (eH h))
    (fun _ _ hne => R.hWorig_pw (heH_inj.ne hne))
    (fun h l j₁ => R.hWorig_disj_Sraw (eH h) l j₁)
    (fun h l t => by
      have hEq : range ((base l).cap7_pos t).disc.disc.core =
          cdxUltra3A_capCore S0 ⟨l, (base l).ePlusTerm t⟩ := by
        ext y; simp [cdxUltra3A_capCore, (base l).hcap7_pos_core]
      rw [hEq]
      exact R.hWorig_disj_cap7 (eH h) ⟨l, (base l).ePlusTerm t⟩)
    (fun h₁ h₂ hne => by
      rw [(base h₂.1).hPlus_h2_img_eq h₂.2.1 h₂.2.2.1 h₂.2.2.2]
      exact R.hWorig_disj_other_h2 (eH h₁) (eH h₂) (heH_inj.ne hne))
    env

/-- **Prop. 18.1 Step 1 Reduction (`ClearSrawRich` closed + `P1_rich` reduced to `PreparedGraftEnvs`)**! -/
theorem p1bStep3_p181s3_s1_03_step1_of_preparedGraftEnvs_and_P2
    (hEnv : P1BStep3P181S3_S1_PreparedGraftEnvs)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_p181s3_step1_of_two_rich_pieces
    (p1bStep3_p181s3_s1_03_piece1Rich_of_preparedGraftEnvs hEnv) hP2

/-- **Frozen `Poincare4DModern.Core.hP1B_v3` Reduction** (`ClearSrawRich` unconditionally closed,
`S_raw_thin` / `W_h` / `U_A1` / `V_ext` / `O_F` / `F_patch` / `F_pos3` / `D_pos3` / `slot_r3`
unconditionally closed)! -/
theorem p1bStep3_p181s3_s1_03_hP1B_v3_of_preparedGraftEnvs_and_P2
    (hEnv : P1BStep3P181S3_S1_PreparedGraftEnvs)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_two_rich_pieces
    (p1bStep3_p181s3_s1_03_piece1Rich_of_preparedGraftEnvs hEnv) hP2

end SrawThinRoomsAndSlotSplit

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p181s3_s1_03_toOrigHdl_injective
#print axioms Poincare4DModern.Core.p181s3_s1_03_grafted_collar_L_shrunk
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s1_03_build_srawThin_and_rooms
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s1_03_piece1Rich_of_graftedBase_and_envs
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s1_03_piece1Rich_of_preparedGraftEnvs
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s1_03_step1_of_preparedGraftEnvs_and_P2
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s1_03_hP1B_v3_of_preparedGraftEnvs_and_P2
