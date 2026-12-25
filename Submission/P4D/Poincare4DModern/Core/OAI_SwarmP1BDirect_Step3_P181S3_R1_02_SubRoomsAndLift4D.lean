import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_R1_01_SrawThinAndRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2C1_Stage2LiftAndConeRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_13_RestrictHandleRoom4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — `P1_rich` Lane R1 Part 02:
# Clean Sub-Rooms `(U_A1, U_A2, V_ext, O_F)`, Stage-2 Base Lift & `W_h`-Scoped `HandleEnv`
(`OAI_SwarmP1BDirect_Step3_P181S3_R1_02_SubRoomsAndLift4D`)

Builds on `P181S3_R1_01_SrawThinAndRooms4D` over any grafted base `B : ∀ k, CdxS1GraftedBase P0 k`:
1. **`p1bStep3_p181s3_r1_stage2BaseLift`**: invokes compiled `UniEng_P181_04A2C1` directly on
   `HR.U_room, HR.U_minus, HR.K_avoid_tor, HR.Z_Sraw` to supply `(S₂', S_B, G_A)` and cone rooms
   `V_room x ⊆ HR.U_minus h ⊆ HR.W_h h` for `R2` and `R3`.
2. **`p1bStep3_p181s3_r1_handleEnv_of_TM`**: restricts any exterior dual `TM` built on `HR.U_room h`
   avoiding `HR.K_avoid_tor h ∪ HR.Z_Sraw` directly into `HR.W_h h = HR.U_room h \ HR.Z_Sraw`
   via `CdxUltra3A_13.cdxUltra3A_removeHandleObstacle`, producing exact `P1BStep3UniDualHandleEnv`
   on `HR.W_h h` for `R3`.
3. **`P1BStep3P181S3_R1_FullRoomsBC`** + **`p1bStep3_p181s3_r1_carve_subRooms`** +
   **`p1bStep3_p181s3_r1_fullRoomsBC_uncond`**:
   - Complete Section (B)+(C) bundle `(S_raw_thin, W_h, U_A1, U_A2, V_ext, O_F)` satisfying EVERY
     condition in Sections (B) and (C) of `P1BStep3P181S3_Step1Piece1RichData`!
   - Parametrized geometric carver (`carve_subRooms`) carving precompact `U_A1, U_A2` and open
     `V_ext, O_F ⊆ W_h ∩ Φ '' W` around any compact `(K_A1, K_A2)` and closed `Z_slot` supplied
     by `R2` and `R3`.
   - Unconditional nonempty witness (`fullRoomsBC_uncond`) exhibiting genuinely nonempty
     `U_A1 h, U_A2 h, V_ext h, O_F h` with `r₃⁺ ⊆ O_F h` over any grafted base `B`!

Fully proved in standard Lean foundations.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private uniDual_03C2B_r3_sub_W from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D
open private uniDual_03B1_dualCore_pre_sub_h1_int from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D

section R1SubRoomsAndLift

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

/-! ## Section 1 — Stage-2 Base Lift & `W_h`-Scoped `P1BStep3UniDualHandleEnv` Bridges -/

/-- Re-index any grafted base `B k : CdxS1GraftedBase P0 k` onto `HR.P0_thin` while keeping
`T6`, `dec`, `ePlusTerm`, and `cap7_pos` **definitionally identical** to `B k`, so `R2`, `R3`,
and `CdxUltra3A_14.cdxUltra3A_piece1Rich_of_cleanSplit` can consume `(HR.P0_thin, base_thin, HR.W_h)`
directly with zero glue casts. -/
def p1bStep3_p181s3_r1_graftedBase_thin
    {P0 : P1BStep3Prop181Step0Data C1 S0} {B : ∀ k, CdxS1GraftedBase P0 k}
    (HR : P1BStep3P181S3_R1_HandleRoomsData P0 B) (k : OG.κ) :
    CdxS1GraftedBase HR.P0_thin k where
  T6 := (B k).T6
  dec := (B k).dec
  hL_img_sub := (B k).hL_img_sub
  hΦ_eqOn_r1r2 := (B k).hΦ_eqOn_r1r2
  hSR_in_W := fun i₁ => by rw [HR.hP0_thin_Sraw]; exact HR.hSraw_thin_in_W k i₁
  hCol_eq := (B k).hCol_eq
  hr1_eq := (B k).hr1_eq
  hr2_eq := (B k).hr2_eq
  h1_sub := fun i₁ => by rw [HR.hP0_thin_Uclean]; exact (B k).h1_sub i₁
  hbase_sub := by rw [HR.hP0_thin_Uclean]; exact (B k).hbase_sub
  hminus_term_sub := fun t => by rw [HR.hP0_thin_Uclean]; exact (B k).hminus_term_sub t
  hPlus_h2_img_eq := (B k).hPlus_h2_img_eq
  ePlusTerm := (B k).ePlusTerm
  cap7_pos := (B k).cap7_pos
  hcap7_pos_core := (B k).hcap7_pos_core
  hcap7_pos_fr := (B k).hcap7_pos_fr

/-- Stage-2 base lift `(S₂', S_B, G_A)` and pairwise-disjoint `r₃⁻`-outlet cone rooms `V_room x ⊆ HR.U_minus h ⊆ HR.W_h h`
over any grafted base `B` and compact `K_priv ⊆ T6.W` disjoint from `r₂`. -/
theorem p1bStep3_p181s3_r1_stage2BaseLift
    {P0 : P1BStep3Prop181Step0Data C1 S0} {B : ∀ k, CdxS1GraftedBase P0 k}
    (HR : P1BStep3P181S3_R1_HandleRoomsData P0 B)
    (h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec))
    {K_priv : Set complexTwoSpace}
    (hKpriv_cpt : IsCompact K_priv) (hKpriv_sub_W : K_priv ⊆ (B h.1).T6.W)
    (hKpriv_disj_r2 : Disjoint K_priv ((B h.1).dec.r₂ h.2.1).surface.image) :
    Nonempty (UniEngStage2BaseLiftPkg (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1
      (HR.U_room h) (HR.U_minus h) (HR.K_avoid_tor h) HR.Z_Sraw K_priv) :=
  p1bStep3_uniEng_build_stage2_baseLift (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1
    (HR.hUroom_open h) (HR.hUminus_open h) (HR.hUminus_sub_Uroom h) (HR.hUminus_h2d h)
    ((image_mono subset_union_right).trans (HR.hUroom_core h))
    (HR.hKavoid_closed h) (HR.hKavoid_disj_tor h) (HR.hUminus_disj_Kavoid h)
    HR.hZSraw_closed (HR.hUminus_disj_ZSraw h) (HR.hZSraw_disj_farTor h)
    hKpriv_cpt hKpriv_sub_W hKpriv_disj_r2

/-- Specialization of `p1bStep3_p181s3_r1_stage2BaseLift` with `K_priv = ∅`. -/
theorem p1bStep3_p181s3_r1_stage2BaseLift_empty
    {P0 : P1BStep3Prop181Step0Data C1 S0} {B : ∀ k, CdxS1GraftedBase P0 k}
    (HR : P1BStep3P181S3_R1_HandleRoomsData P0 B)
    (h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec)) :
    Nonempty (UniEngStage2BaseLiftPkg (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1
      (HR.U_room h) (HR.U_minus h) (HR.K_avoid_tor h) HR.Z_Sraw ∅) :=
  p1bStep3_p181s3_r1_stage2BaseLift HR h isCompact_empty (empty_subset _) (by simp)

/-- Restrict any exterior dual `TM` built on `HR.U_room h` avoiding `HR.K_avoid_tor h ∪ HR.Z_Sraw`
into `HR.W_h h = HR.U_room h \ HR.Z_Sraw`, producing exact `P1BStep3UniDualHandleEnv` on `HR.W_h h`! -/
def p1bStep3_p181s3_r1_handleEnv_of_TM
    {P0 : P1BStep3Prop181Step0Data C1 S0} {B : ∀ k, CdxS1GraftedBase P0 k}
    (HR : P1BStep3P181S3_R1_HandleRoomsData P0 B)
    (h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec))
    {K_body : Set M}
    (TM : P1BStep3UniDualRoomTMinusPkg (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1
      (HR.U_room h) (HR.K_avoid_tor h ∪ HR.Z_Sraw) K_body) :
    P1BStep3UniDualHandleEnv (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1 (HR.W_h h) where
  K_avoid_tot := HR.K_avoid_tor h ∪ HR.Z_Sraw
  K_body_avoid := K_body
  TM := (HR.hWh_eq h).symm ▸ cdxUltra3A_removeHandleObstacle TM
    (Set.disjoint_left.mpr fun _ hy hZ => (TM.hText_car_clean hy).2 (Or.inl (Or.inl (Or.inl (Or.inr hZ)))))
    (Set.disjoint_left.mpr fun _ hy hZ => (TM.hDext_clean hy).2 (Or.inl (Or.inl (Or.inr hZ))))
    (fun u hlo hhi hZ => (TM.hSB_core_clean u hlo hhi).2 (Or.inl (Or.inr hZ)))
  hU_open := HR.hWh_open h
  hU_obs := HR.hWh_obs h
  hr₃_W := uniDual_03C2B_r3_sub_W (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1
  hBase_sub := (HR.hKavoid_base_sub h).trans (union_subset_union_left _ subset_union_left)
  hH3Ax_sub := (HR.hKavoid_h3ax_sub h).trans subset_union_left

/-! ## Section 2 — Full Section-(B)+(C) Sub-Room Bundle & Parametrized Geometric Carver -/

/-- **Complete Section-(B)+(C) Package (`P1BStep3P181S3_R1_FullRoomsBC`)**:
Bundles `S_raw_thin` and ALL clean handle rooms `(W_h, U_A1, U_A2, V_ext, O_F)` over any
`B : ∀ k, CdxS1GraftedBase P0 k`, satisfying EVERY condition in Sections (B) and (C) of
`P1BStep3P181S3_Step1Piece1RichData` plus precompactness and chart localization. -/
structure P1BStep3P181S3_R1_FullRoomsBC
    (P0 : P1BStep3Prop181Step0Data C1 S0) (B : ∀ k, CdxS1GraftedBase P0 k) where
  HR : P1BStep3P181S3_R1_HandleRoomsData P0 B
  U_A1 : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M
  U_A2 : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M
  V_ext : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M
  O_F : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M
  hUA1_open : ∀ h, IsOpen (U_A1 h)
  hUA1_cpt : ∀ h, IsCompact (closure (U_A1 h))
  hUA1_cl_sub : ∀ h, closure (U_A1 h) ⊆ HR.W_h h \ (B h.1).T6.baseCarrier
  hUA2_open : ∀ h, IsOpen (U_A2 h)
  hUA2_cpt : ∀ h, IsCompact (closure (U_A2 h))
  hUA2_cl_sub : ∀ h, closure (U_A2 h) ⊆ HR.W_h h \ (B h.1).T6.baseCarrier
  hUA1_disj_UA2 : ∀ h, Disjoint (closure (U_A1 h)) (closure (U_A2 h))
  hVext_open : ∀ h, IsOpen (V_ext h)
  hVext_sub_W : ∀ h, V_ext h ⊆ HR.W_h h
  hVext_sub_chart : ∀ h, V_ext h ⊆ (B h.1).T6.Φ '' (B h.1).T6.W
  hOF_open : ∀ h, IsOpen (O_F h)
  hOF_sub_W : ∀ h, O_F h ⊆ HR.W_h h
  hOF_sub_chart : ∀ h, O_F h ⊆ (B h.1).T6.Φ '' (B h.1).T6.W
  hUA1_disj_OF : ∀ h, Disjoint (U_A1 h) (O_F h)
  hUA2_disj_OF : ∀ h, Disjoint (U_A2 h) (O_F h)
  hUA1_cl_disj_OF : ∀ h, Disjoint (closure (U_A1 h)) (O_F h)
  hUA2_cl_disj_OF : ∀ h, Disjoint (closure (U_A2 h)) (O_F h)

/-- Global pairwise-disjointness and obstacle clearances inherited automatically by `(U_A1, U_A2, V_ext, O_F)`. -/
theorem p1bStep3_p181s3_r1_fullRoomsBC_global_clear
    {P0 : P1BStep3Prop181Step0Data C1 S0} {B : ∀ k, CdxS1GraftedBase P0 k}
    (R : P1BStep3P181S3_R1_FullRoomsBC P0 B) :
    (Pairwise fun h₁ h₂ => Disjoint (closure (R.U_A1 h₁)) (closure (R.U_A1 h₂))) ∧
    (Pairwise fun h₁ h₂ => Disjoint (closure (R.U_A2 h₁)) (closure (R.U_A2 h₂))) ∧
    (Pairwise fun h₁ h₂ => Disjoint (R.V_ext h₁) (R.V_ext h₂)) ∧
    (Pairwise fun h₁ h₂ => Disjoint (R.O_F h₁) (R.O_F h₂)) ∧
    (∀ h l j₁, Disjoint (closure (R.U_A1 h)) (R.HR.S_raw_thin l j₁).closedCarrier) ∧
    (∀ h l t, Disjoint (closure (R.U_A1 h)) (range ((B l).cap7_pos t).disc.disc.core)) ∧
    (∀ h l j₁, Disjoint (closure (R.U_A2 h)) (R.HR.S_raw_thin l j₁).closedCarrier) ∧
    (∀ h l t, Disjoint (closure (R.U_A2 h)) (range ((B l).cap7_pos t).disc.disc.core)) :=
  ⟨fun _ _ hne => (R.HR.hWh_pw hne).mono ((R.hUA1_cl_sub _).trans sdiff_subset) ((R.hUA1_cl_sub _).trans sdiff_subset),
   fun _ _ hne => (R.HR.hWh_pw hne).mono ((R.hUA2_cl_sub _).trans sdiff_subset) ((R.hUA2_cl_sub _).trans sdiff_subset),
   fun _ _ hne => (R.HR.hWh_pw hne).mono (R.hVext_sub_W _) (R.hVext_sub_W _),
   fun _ _ hne => (R.HR.hWh_pw hne).mono (R.hOF_sub_W _) (R.hOF_sub_W _),
   fun h l j₁ => (R.HR.hWh_disj_Sraw h l j₁).mono_left ((R.hUA1_cl_sub h).trans sdiff_subset),
   fun h l t => (R.HR.hWh_disj_cap7 h l t).mono_left ((R.hUA1_cl_sub h).trans sdiff_subset),
   fun h l j₁ => (R.HR.hWh_disj_Sraw h l j₁).mono_left ((R.hUA2_cl_sub h).trans sdiff_subset),
   fun h l t => (R.HR.hWh_disj_cap7 h l t).mono_left ((R.hUA2_cl_sub h).trans sdiff_subset)⟩

/-- **Parametrized Sub-Room Carver (`p1bStep3_p181s3_r1_carve_subRooms`)**:
Given `HR`, compact `K_A1 h, K_A2 h ⊆ HR.W_h h \ T6.baseCarrier` (e.g. `R2`'s `F_pos3.carrier`
and `R3`'s `slot_r3.T_slot.carrier`) and closed `Z_slot h ⊇ K_A2 h` disjoint from `K_A1 h`
(e.g. `R3`'s `slot_r3.closedCarrier`), carves precompact `U_A1, U_A2` and open `V_ext, O_F`
satisfying every Section (B)+(C) condition while preserving all containments and `Z_slot`-clearances! -/
theorem p1bStep3_p181s3_r1_carve_subRooms
    {P0 : P1BStep3Prop181Step0Data C1 S0} {B : ∀ k, CdxS1GraftedBase P0 k}
    (HR : P1BStep3P181S3_R1_HandleRoomsData P0 B)
    (K_A1 K_A2 Z_slot : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M)
    (hKA1_cpt : ∀ h, IsCompact (K_A1 h))
    (hKA1_sub : ∀ h, K_A1 h ⊆ HR.W_h h \ (B h.1).T6.baseCarrier)
    (hKA2_cpt : ∀ h, IsCompact (K_A2 h))
    (hKA2_sub : ∀ h, K_A2 h ⊆ HR.W_h h \ (B h.1).T6.baseCarrier)
    (hZslot_cl : ∀ h, IsClosed (Z_slot h))
    (hKA2_in_Z : ∀ h, K_A2 h ⊆ Z_slot h)
    (hKA1_disj_Z : ∀ h, Disjoint (K_A1 h) (Z_slot h)) :
    ∃ R : P1BStep3P181S3_R1_FullRoomsBC P0 B,
      R.HR = HR ∧
      (∀ h, K_A1 h ⊆ R.U_A1 h) ∧
      (∀ h, K_A2 h ⊆ R.U_A2 h) ∧
      (∀ h, Disjoint (closure (R.U_A1 h)) (Z_slot h)) ∧
      (∀ h, R.V_ext h = (HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W) \ Z_slot h) ∧
      (∀ h, ((B h.1).T6.Φ '' ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.image) \ Z_slot h ⊆ R.O_F h) ∧
      (∀ h, Disjoint (R.V_ext h) (Z_slot h)) ∧
      (∀ h, Disjoint (R.O_F h) (Z_slot h)) := by
  classical
  let H := P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec)
  have hBase_cl (h : H) : IsClosed (B h.1).T6.baseCarrier := (B h.1).T6.isCompact_baseCarrier.isClosed
  choose U_A1 hUA1_o hKA1_U hUA1_cpt hUA1_cl using fun h : H =>
    routeB_exists_open_closure_subset (hKA1_cpt h)
      ((HR.hWh_open h).sdiff ((hBase_cl h).union (hZslot_cl h)))
      (fun _ hx => ⟨(hKA1_sub h hx).1, fun hb => hb.elim (hKA1_sub h hx).2 (Set.disjoint_left.mp (hKA1_disj_Z h) hx)⟩)
  choose U_A2 hUA2_o hKA2_U hUA2_cpt hUA2_cl using fun h : H =>
    routeB_exists_open_closure_subset (hKA2_cpt h)
      ((HR.hWh_open h).sdiff ((hBase_cl h).union isClosed_closure))
      (fun _ hx => ⟨(hKA2_sub h hx).1, fun hb => hb.elim (hKA2_sub h hx).2
        fun hcl => (hUA1_cl h hcl).2 (Or.inr (hKA2_in_Z h hx))⟩)
  let V_ext (h : H) : Set M := (HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W) \ Z_slot h
  let O_F (h : H) : Set M :=
    (HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W) \ (closure (U_A1 h) ∪ closure (U_A2 h) ∪ Z_slot h)
  have hUA1_sub_base (h : H) : closure (U_A1 h) ⊆ HR.W_h h \ (B h.1).T6.baseCarrier :=
    (hUA1_cl h).trans (sdiff_subset_sdiff Subset.rfl subset_union_left)
  have hUA2_sub_base (h : H) : closure (U_A2 h) ⊆ HR.W_h h \ (B h.1).T6.baseCarrier :=
    (hUA2_cl h).trans (sdiff_subset_sdiff Subset.rfl subset_union_left)
  have hR3_sub_OF (h : H) :
      ((B h.1).T6.Φ '' ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.image) \ Z_slot h ⊆ O_F h := fun y ⟨hyR3, hyNZ⟩ => by
    have hyBase : y ∈ (B h.1).T6.baseCarrier := by
      rcases hyR3 with ⟨x, hx, rfl⟩
      have hxT : x ∈ (B h.1).T6.tower.support := by
        have h1 : x ∈ ((B h.1).dec.h₂ h.2.1 h.2.2.1).support :=
          (congrArg Tower.support ((B h.1).dec.eq₃ h.2.1 h.2.2.1)).symm ▸
            Tower.stage _ (((B h.1).dec.r₃ h.2.1 h.2.2.1).body hx)
        have h2 : x ∈ ((B h.1).dec.h₁ h.2.1).support :=
          (congrArg Tower.support ((B h.1).dec.eq₂ h.2.1)).symm ▸ Tower.child_subset _ h.2.2.1 h1
        exact (congrArg Tower.support (B h.1).dec.eq₁).symm ▸ Tower.child_subset _ h.2.1 h2
      exact Or.inl ⟨x, Or.inl hxT, rfl⟩
    refine ⟨⟨HR.hWh_contains_r3 h hyR3, image_mono (uniDual_03C2B_r3_sub_W (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1) hyR3⟩, ?_⟩
    rintro ((h1 | h2) | hZ)
    · exact (hUA1_sub_base h h1).2 hyBase
    · exact (hUA2_sub_base h h2).2 hyBase
    · exact hyNZ hZ
  refine ⟨{
    HR := HR, U_A1 := U_A1, U_A2 := U_A2, V_ext := V_ext, O_F := O_F
    hUA1_open := hUA1_o, hUA1_cpt := hUA1_cpt, hUA1_cl_sub := hUA1_sub_base
    hUA2_open := hUA2_o, hUA2_cpt := hUA2_cpt, hUA2_cl_sub := hUA2_sub_base
    hUA1_disj_UA2 := fun h => Set.disjoint_right.mpr fun _ h2 h1 => (hUA2_cl h h2).2 (Or.inr h1)
    hVext_open := fun h => ((HR.hWh_open h).inter (B h.1).T6.openV).sdiff (hZslot_cl h)
    hVext_sub_W := fun _ => sdiff_subset.trans inter_subset_left
    hVext_sub_chart := fun _ => sdiff_subset.trans inter_subset_right
    hOF_open := fun h => ((HR.hWh_open h).inter (B h.1).T6.openV).sdiff ((isClosed_closure.union isClosed_closure).union (hZslot_cl h))
    hOF_sub_W := fun _ => sdiff_subset.trans inter_subset_left
    hOF_sub_chart := fun _ => sdiff_subset.trans inter_subset_right
    hUA1_disj_OF := fun _ => Set.disjoint_left.mpr fun _ h1 hO => hO.2 (Or.inl (Or.inl (subset_closure h1)))
    hUA2_disj_OF := fun _ => Set.disjoint_left.mpr fun _ h2 hO => hO.2 (Or.inl (Or.inr (subset_closure h2)))
    hUA1_cl_disj_OF := fun _ => Set.disjoint_left.mpr fun _ h1 hO => hO.2 (Or.inl (Or.inl h1))
    hUA2_cl_disj_OF := fun _ => Set.disjoint_left.mpr fun _ h2 hO => hO.2 (Or.inl (Or.inr h2)) },
    rfl, hKA1_U, hKA2_U, fun h => Set.disjoint_left.mpr fun _ h1 hZ => (hUA1_cl h h1).2 (Or.inr hZ),
    fun _ => rfl, hR3_sub_OF, fun _ => Set.disjoint_left.mpr fun _ hV hZ => hV.2 hZ,
    fun _ => Set.disjoint_left.mpr fun _ hO hZ => hO.2 (Or.inr hZ)⟩

/-! ## Section 3 — Unconditional Nonempty Section-(B)+(C) Witness Over Any Grafted Base -/

private lemma r1_two_clean_pts_in_Wh
    (hCol : P1BStep3CollarAndLShrunk C1)
    {P0 : P1BStep3Prop181Step0Data C1 S0} {B : ∀ k, CdxS1GraftedBase P0 k}
    (HR : P1BStep3P181S3_R1_HandleRoomsData P0 B)
    (h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec)) :
    ∃ y₁ y₂ : M, y₁ ≠ y₂ ∧
      y₁ ∈ HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W ∧ y₁ ∉ (B h.1).T6.baseCarrier ∧
      y₂ ∈ HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W ∧ y₂ ∉ (B h.1).T6.baseCarrier ∧
      ((B h.1).T6.Φ '' ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.image).Nonempty := by
  classical
  let T6 := (B h.1).T6; let dec := (B h.1).dec
  let i₁ := h.2.1; let i₂ := h.2.2.1; let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let r₃ := dec.r₃ i₁ i₂
  obtain ⟨BL⟩ := p1bStep3_p181s3_r1_stage2BaseLift_empty HR h
  let t₀ : ℝ := 1 - min (BL.ε_far / 2) (1 / 2)
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith [min_le_right (BL.ε_far / 2) (1 / 2)]
  have ht₀_lt1 : t₀ < 1 := by dsimp [t₀]; linarith [lt_min (half_pos BL.hεfar_pos) (by norm_num : (0 : ℝ) < 1 / 2)]
  have ht₀_gt : 1 - BL.ε_far < t₀ := by dsimp [t₀]; linarith [min_le_left (BL.ε_far / 2) (1 / 2), BL.hεfar_pos]
  let z₀ : ℂ := (t₀ : ℂ)
  have hz₀_norm : ‖z₀‖ = t₀ := by simp [z₀, Complex.norm_real, abs_of_pos ht₀_pos]
  obtain ⟨hz₀_pd, hz₀_rem2_fn, _⟩ := BL.hr3_band_sub_chart z₀ (hz₀_norm ▸ ht₀_gt) (hz₀_norm ▸ ht₀_lt1.le)
  have hz₀_rem2 : z₀ ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) :=
    hz₀_rem2_fn (hz₀_norm ▸ ht₀_lt1)
  have hz₀_src : z₀ ∈ r₃.surface.sites.planeChartSource := by
    rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]
    intro p hp hm
    exact r₃.surface.sites.remainingPlane_iff.mp hz₀_rem2.2 p hp
      (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
  let s₀ := r₃.surface.sites.planeInclusion z₀
  have hs₀_surf : s₀ ∈ r₃.surface.sites.surface := r₃.surface.sites.plane_mem_surface hz₀_pd
  have hs₀_int : s₀ ∈ r₃.surface.sites.interior :=
    (r₃.surface.sites.planeInclusion_mem_interior_iff hz₀_src).mpr (mem_ball_zero_iff.mp hz₀_rem2.1)
  have hs₀_nax : s₀ ∉ r₃.surface.sites.axisCircles := r₃.surface.sites.planeInclusion_not_mem_axisCircles hz₀_src
  let x₀ : complexTwoSpace := r₃.surface.parametrization s₀
  have hx₀_r3 : x₀ ∈ r₃.surface.image := ⟨s₀, hs₀_surf, rfl⟩
  have hx₀_W : x₀ ∈ T6.W := uniDual_03C2B_r3_sub_W T6 dec i₁ i₂ hx₀_r3
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hs₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).support ⊆ T6.W :=
    dec.eq₃ i₁ i₂ ▸ (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  have hr2_W : (dec.r₂ i₁).surface.image ⊆ T6.W := ((dec.r₂ i₁).body.trans (Tower.stage _)).trans hs₂
  have hx₀_h2_int : x₀ ∈ (dec.h₂ i₁ i₂).interiorSupport := by
    have hx₀_r3int : x₀ ∈ r₃.surface.interiorImage := r₃.surface.interiorImage_eq_image ▸ ⟨s₀, hs₀_int, rfl⟩
    refine ⟨(congrArg Tower.support (dec.eq₃ i₁ i₂)).symm ▸ Tower.stage _ (r₃.body hx₀_r3int.1), fun hb => ?_⟩
    rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb; exact hx₀_r3int.2 hb
  have hx₀_h1_int : x₀ ∈ (dec.h₁ i₁).interiorSupport :=
    uniDual_03B1_dualCore_pre_sub_h1_int T6 dec i₁ i₂ (Or.inl (Or.inl hx₀_r3))
  obtain ⟨hRest_cl, _, _, hBase_part⟩ := uniDual_baseRest_props T6 dec i₁ i₂ (p181s3_r1_collarLShrunk hCol (B h.1) i₁)
  let Z_other : Set M :=
    uniDual_baseRest T6 dec i₁ i₂ ∪ T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' (dec.r₂ i₁).surface.image
  have hZoth_cl : IsClosed Z_other :=
    (hRest_cl.union ((dec.h₂ i₁ i₂d).compact_support.image_of_continuousOn
      (T6.smooth.continuousOn.mono hh2d_W)).isClosed).union
      ((dec.r₂ i₁).surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr2_W)).isClosed
  have hx₀_not_Zoth : T6.Φ x₀ ∉ Z_other := by
    rintro ((hRest | ⟨y, hy, hEq⟩) | ⟨y, hy, hEq⟩)
    · rcases hRest with hCL | ⟨y, hy, hEq⟩
      · exact Set.disjoint_left.mp (p181s3_r1_collarLShrunk hCol (B h.1) i₁)
          (hCL.elim Or.inr Or.inl) ⟨x₀, hx₀_h1_int.1, rfl⟩
      · have hyW : y ∈ T6.W := by
          rcases hy with ((h1 | h2) | h3) | h4
          · exact (Tower.stage dec.h₁).trans hs₁ h1
          · rcases mem_iUnion₂.mp h2 with ⟨i₁', _, hi⟩; exact (Tower.child_subset dec.h₁ i₁').trans hs₁ hi
          · rcases mem_iUnion₂.mp h3 with ⟨i₂', _, hi⟩; exact (Tower.child_subset (dec.h₂ i₁) i₂').trans hs₂ hi
          · rcases mem_iUnion.mp h4 with ⟨i₃, hi⟩; exact (Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hs₃ hi
        have hxy : y = x₀ := T6.injective hyW hx₀_W hEq; subst hxy
        rcases hy with ((h1 | h2) | h3) | h4
        · exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) hx₀_h1_int h1
        · rcases mem_iUnion₂.mp h2 with ⟨i₁', hne, hi⟩
          exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hne.symm) hx₀_h1_int hi
        · rcases mem_iUnion₂.mp h3 with ⟨i₂', hne, hi⟩
          exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hne.1.symm) hx₀_h2_int hi
        · rcases mem_iUnion.mp h4 with ⟨i₃, hi⟩
          have hb : x₀ ∈ (r₃.outletCircle i₃).support :=
            (ha₃.entry i₃).framedCircle_image_eq ▸ (ha₃.contact i₃ ▸ ⟨r₃.body hx₀_r3, hi⟩)
          rw [(r₃.outletCircle i₃).image_eq_range_circle] at hb
          rcases hb with ⟨z, hz⟩
          have hcirc : (r₃.outletCircle i₃).circle z =
              r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 z) :=
            congrFun (r₃.surface.circle_outgoingBoundary i₃.1) z
          have hax : r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 z ∈ r₃.surface.sites.axisCircles :=
            r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 z
          have hs_eq : s₀ = r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 z :=
            r₃.surface.embeddingOn_parametrization.injOn hs₀_surf
              (r₃.surface.sites.axisCircles_subset_interior hax).1 (hz.symm.trans hcirc)
          exact hs₀_nax (hs_eq ▸ hax)
    · have hxy : y = x₀ := T6.injective (hh2d_W hy) hx₀_W hEq; subst hxy
      exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint (p1bStep3_dualStage2Outlet_ne dec i₂).symm) hx₀_h2_int hy
    · have hxy : y = x₀ := T6.injective (hr2_W hy) hx₀_W hEq; subst hxy
      exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hx₀_h2_int ((dec.r₂ i₁).body hy)
  let O_amb : Set M := (HR.W_h h ∩ T6.Φ '' T6.W) \ Z_other
  have hOamb_o : IsOpen O_amb := ((HR.hWh_open h).inter T6.openV).sdiff hZoth_cl
  obtain ⟨O_c, hOc_o, hZero_Oc, hOc_dif⟩ := r₃.surface.diffeoOn.extends_to_open r₃.surface.sites.isCompact_zeroSection
  let g : ℂ → complexTwoSpace := fun w => r₃.surface.chart (s₀, w)
  let U1 : Set ℂ := (fun w : ℂ => (s₀, w)) ⁻¹' O_c
  have hU1_o : IsOpen U1 := hOc_o.preimage (continuous_const.prodMk continuous_id)
  have hg_cont : ContinuousOn g U1 :=
    hOc_dif.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hw => hw)
  let U2 : Set ℂ := U1 ∩ g ⁻¹' T6.W
  have hU2_o : IsOpen U2 := hg_cont.isOpen_inter_preimage hU1_o T6.openW
  let U3 : Set ℂ := U2 ∩ (T6.Φ ∘ g) ⁻¹' O_amb
  have hU3_o : IsOpen U3 :=
    (T6.smooth.continuousOn.comp (hg_cont.mono inter_subset_left) (fun _ hw => hw.2)).isOpen_inter_preimage hU2_o hOamb_o
  have h0_U3 : (0 : ℂ) ∈ U3 :=
    ⟨⟨hZero_Oc ⟨hs₀_surf, rfl⟩, hx₀_W⟩, ⟨⟨HR.hWh_contains_r3 h ⟨x₀, hx₀_r3, rfl⟩, ⟨x₀, hx₀_W, rfl⟩⟩, hx₀_not_Zoth⟩⟩
  obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp hU3_o 0 h0_U3
  let w₁ : ℂ := ((δ / 2 : ℝ) : ℂ); let w₂ : ℂ := ((-(δ / 2) : ℝ) : ℂ)
  have hw₁_mem : w₁ ∈ U3 := hδ_sub (by
    rw [mem_ball_zero_iff]; dsimp [w₁]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ0)]
    exact half_lt_self hδ0)
  have hw₂_mem : w₂ ∈ U3 := hδ_sub (by
    rw [mem_ball_zero_iff]; dsimp [w₂]; rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ0)]
    exact half_lt_self hδ0)
  have hw_not_base : ∀ w : ℂ, w ∈ U3 → w ≠ 0 → T6.Φ (g w) ∉ T6.baseCarrier := fun w hw hw0 hB => by
    rcases hBase_part hB with ((hR | hh) | hr2) | ⟨_, ⟨s', hs', rfl⟩, hEq⟩
    · exact hw.2.2 (Or.inl (Or.inl hR))
    · exact hw.2.2 (Or.inl (Or.inr hh))
    · exact hw.2.2 (Or.inr hr2)
    · have hch : r₃.surface.chart (s', 0) = r₃.surface.chart (s₀, w) :=
        T6.injective (uniDual_03C2B_r3_sub_W T6 dec i₁ i₂ ⟨s', hs', rfl⟩) hw.1.2 hEq
      have hz' : (s', (0 : ℂ)) ∈ O_c := hZero_Oc ⟨hs', rfl⟩
      have hp := hOc_dif.injOn hz' hw.1.1 hch
      exact hw0 (congrArg Prod.snd hp).symm
  refine ⟨T6.Φ (g w₁), T6.Φ (g w₂), fun hEq => ?_,
    hw₁_mem.2.1, hw_not_base w₁ hw₁_mem (by simp [w₁, hδ0.ne']),
    hw₂_mem.2.1, hw_not_base w₂ hw₂_mem (by simp [w₂, hδ0.ne']), ⟨T6.Φ x₀, x₀, hx₀_r3, rfl⟩⟩
  have h12 : (s₀, w₁) = (s₀, w₂) := hOc_dif.injOn hw₁_mem.1.1 hw₂_mem.1.1 (T6.injective hw₁_mem.1.2 hw₂_mem.1.2 hEq)
  have hre : (δ / 2 : ℝ) = -(δ / 2) := by simpa [w₁, w₂] using congrArg (fun p : _ × ℂ => p.2.re) h12
  linarith

/-- **Unconditional Section-(B)+(C) Theorem (`p1bStep3_p181s3_r1_fullRoomsBC_uncond`)**:
Produces a complete `P1BStep3P181S3_R1_FullRoomsBC P0 B` over any grafted base `B` (`CdxS1_02`),
satisfying EVERY condition in Sections (B) and (C) of `P1BStep3P181S3_Step1Piece1RichData`, with
genuinely nonempty `U_A1 h, U_A2 h, V_ext h, O_F h` and `(B h.1).T6.Φ '' r₃⁺.surface.image ⊆ O_F h`! -/
theorem p1bStep3_p181s3_r1_fullRoomsBC_uncond
    (hCol : P1BStep3CollarAndLShrunk C1) (P0 : P1BStep3Prop181Step0Data C1 S0)
    (B : ∀ k, CdxS1GraftedBase P0 k) :
    ∃ R : P1BStep3P181S3_R1_FullRoomsBC P0 B,
      (∀ h, (R.U_A1 h).Nonempty) ∧
      (∀ h, (R.U_A2 h).Nonempty) ∧
      (∀ h, (R.V_ext h).Nonempty) ∧
      (∀ h, (R.O_F h).Nonempty) ∧
      (∀ h, (B h.1).T6.Φ '' ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.image ⊆ R.O_F h) := by
  classical
  obtain ⟨HR⟩ := p1bStep3_p181s3_r1_build_handleRooms hCol P0 B
  choose y₁ y₂ hne hy₁_W hy₁_nb hy₂_W hy₂_nb hr3_ne using fun h => r1_two_clean_pts_in_Wh hCol HR h
  obtain ⟨R, _, h1U, h2U, _, hVeq, hR3O, _, _⟩ :=
    p1bStep3_p181s3_r1_carve_subRooms HR (fun h => {y₁ h}) (fun h => {y₂ h}) (fun h => {y₂ h})
      (fun _ => isCompact_singleton) (fun h => singleton_subset_iff.mpr ⟨(hy₁_W h).1, hy₁_nb h⟩)
      (fun _ => isCompact_singleton) (fun h => singleton_subset_iff.mpr ⟨(hy₂_W h).1, hy₂_nb h⟩)
      (fun _ => isClosed_singleton) (fun _ => Subset.rfl) (fun h => disjoint_singleton.mpr (hne h))
  have hR3_sub (h) : (B h.1).T6.Φ '' ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.image ⊆ R.O_F h := by
    intro y hy; apply hR3O h; refine ⟨hy, fun hy2 => hy₂_nb h ?_⟩
    rw [mem_singleton_iff] at hy2
    rcases hy with ⟨x, hx, hEq⟩
    have hxT : x ∈ (B h.1).T6.tower.support := by
      have h1 : x ∈ ((B h.1).dec.h₂ h.2.1 h.2.2.1).support :=
        (congrArg Tower.support ((B h.1).dec.eq₃ h.2.1 h.2.2.1)).symm ▸
          Tower.stage _ (((B h.1).dec.r₃ h.2.1 h.2.2.1).body hx)
      have h2 : x ∈ ((B h.1).dec.h₁ h.2.1).support :=
        (congrArg Tower.support ((B h.1).dec.eq₂ h.2.1)).symm ▸ Tower.child_subset _ h.2.2.1 h1
      exact (congrArg Tower.support (B h.1).dec.eq₁).symm ▸ Tower.child_subset _ h.2.1 h2
    exact Or.inl ⟨x, Or.inl hxT, hEq.trans hy2⟩
  refine ⟨R, fun h => ⟨y₁ h, h1U h rfl⟩, fun h => ⟨y₂ h, h2U h rfl⟩,
    fun h => ⟨y₁ h, by rw [hVeq h]; exact ⟨hy₁_W h, hne h⟩⟩,
    fun h => (hr3_ne h).mono (hR3_sub h), hR3_sub⟩

end R1SubRoomsAndLift
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_graftedBase_thin
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_stage2BaseLift
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_stage2BaseLift_empty
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_handleEnv_of_TM
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_fullRoomsBC_global_clear
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_carve_subRooms
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_fullRoomsBC_uncond
