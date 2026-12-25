import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_R1_02_SubRoomsAndLift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_03_SrawThinRoomsAndSlotSplit4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — `P1_rich` Lane R1 Part 03:
# Strict Interior-Precompact Sub-Room Carving & Direct `P1_rich` Assembly Bridges
(`OAI_SwarmP1BDirect_Step3_P181S3_R1_03_PrecompactSubRoomsAndBridge4D`)

Purely additive companion to `P181S3_R1_01` and `P181S3_R1_02` over any grafted base
`B : ∀ k, CdxS1GraftedBase P0 k` (`CdxS1_02`) and `hCol : P1BStep3CollarAndLShrunk C1`:
1. **`p1bStep3_p181s3_r1_fullRoomsBC_precompact_props`**: certifies explicit precompactness,
   `H5.U` closure containment, pairwise closure disjointness, obstacle avoidance, and
   `S_raw_thin` / `cap7_pos` clearances for all five rooms `(W_h, U_A1, U_A2, V_ext, O_F)` of any
   `R : P1BStep3P181S3_R1_FullRoomsBC P0 B`.
2. **`p1bStep3_p181s3_r1_carve_precompact_subRooms`** &
   **`p1bStep3_p181s3_r1_fullRoomsBC_precompact_uncond`**: carves all four sub-rooms
   `(U_A1, U_A2, V_ext, O_F)` with compact closures strictly inside `HR.W_h h` (and inside
   `T6.Φ '' T6.W` for `V_ext, O_F`), certifying `Disjoint (closure (U_A2 h)) (closure (V_ext h))`,
   `Disjoint (closure (U_A1 h) ∪ closure (U_A2 h)) (closure (O_F h))`, and full `Z_slot` avoidance.
3. **`p1bStep3_p181s3_r1_UA2_of_routeBSplit`**: carves a precompact base-avoiding slot room
   `U_A2 h ⊆ HR.W_h h \ T6.baseCarrier` around `(sp h).S_slot.T_slot.carrier` strictly disjoint
   from `closure (sp h).U_A1 ∪ closure (sp h).V_ext ∪ closure (sp h).O_F` for any `RouteB_07A` split.
4. **`p1bStep3_p181s3_r1_piece1Rich_of_graftedBase_and_envs`** &
   **`p1bStep3_p181s3_r1_piece1Rich_of_graftedBase_and_TM`**: directly wire `R1_01`/`R1_02` rooms
   plus per-handle `env` (or pre-`Z_Sraw` `TM` on `HR.U_room`) into literal
   `Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)`.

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

open private r1_two_clean_pts_in_Wh from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_R1_02_SubRoomsAndLift4D
open private uniDual_03C2B_r3_sub_W uniDual_03C2B_r3_sub_baseCarrier from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D

section R1PrecompactAndBridge

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

/-! ## Section 1 — Precompactness & Closure Clearances for `FullRoomsBC` -/

/-- Explicit precompactness, `H5.U` closure inclusion, pairwise closure disjointness, obstacle
avoidance, and `S_raw_thin` / `cap7_pos` clearances inherited by `(U_A1, U_A2, V_ext, O_F)` for
every `R : P1BStep3P181S3_R1_FullRoomsBC P0 B`. -/
theorem p1bStep3_p181s3_r1_fullRoomsBC_precompact_props
    {P0 : P1BStep3Prop181Step0Data C1 S0} {B : ∀ k, CdxS1GraftedBase P0 k}
    (R : P1BStep3P181S3_R1_FullRoomsBC P0 B) :
    (∀ h, IsCompact (closure (R.V_ext h))) ∧
    (∀ h, IsCompact (closure (R.O_F h))) ∧
    (∀ h, closure (R.V_ext h) ⊆ H5.U h.1) ∧
    (∀ h, closure (R.O_F h) ⊆ H5.U h.1) ∧
    (Pairwise fun h₁ h₂ => Disjoint (closure (R.V_ext h₁)) (closure (R.V_ext h₂))) ∧
    (Pairwise fun h₁ h₂ => Disjoint (closure (R.O_F h₁)) (closure (R.O_F h₂))) ∧
    (∀ h, Disjoint (R.U_A1 h) OG.obstacleWExt ∧ Disjoint (R.U_A2 h) OG.obstacleWExt ∧
      Disjoint (R.V_ext h) OG.obstacleWExt ∧ Disjoint (R.O_F h) OG.obstacleWExt) ∧
    (∀ h l j₁, Disjoint (R.V_ext h) (R.HR.S_raw_thin l j₁).closedCarrier ∧
      Disjoint (R.O_F h) (R.HR.S_raw_thin l j₁).closedCarrier) ∧
    (∀ h l t, Disjoint (R.V_ext h) (range ((B l).cap7_pos t).disc.disc.core) ∧
      Disjoint (R.O_F h) (range ((B l).cap7_pos t).disc.disc.core)) := by
  refine ⟨
    fun h => (R.HR.hWh_cpt h).of_isClosed_subset isClosed_closure (closure_mono (R.hVext_sub_W h)),
    fun h => (R.HR.hWh_cpt h).of_isClosed_subset isClosed_closure (closure_mono (R.hOF_sub_W h)),
    fun h => (closure_mono (R.hVext_sub_W h)).trans (R.HR.hWh_cl_sub_H5U h),
    fun h => (closure_mono (R.hOF_sub_W h)).trans (R.HR.hWh_cl_sub_H5U h),
    fun _ _ hne => (R.HR.hWh_cl_pw hne).mono (closure_mono (R.hVext_sub_W _)) (closure_mono (R.hVext_sub_W _)),
    fun _ _ hne => (R.HR.hWh_cl_pw hne).mono (closure_mono (R.hOF_sub_W _)) (closure_mono (R.hOF_sub_W _)),
    fun h => ⟨(R.HR.hWh_obs h).mono_left (subset_closure.trans ((R.hUA1_cl_sub h).trans sdiff_subset)),
      (R.HR.hWh_obs h).mono_left (subset_closure.trans ((R.hUA2_cl_sub h).trans sdiff_subset)),
      (R.HR.hWh_obs h).mono_left (R.hVext_sub_W h),
      (R.HR.hWh_obs h).mono_left (R.hOF_sub_W h)⟩,
    fun h l j₁ => ⟨(R.HR.hWh_disj_Sraw h l j₁).mono_left (R.hVext_sub_W h),
      (R.HR.hWh_disj_Sraw h l j₁).mono_left (R.hOF_sub_W h)⟩,
    fun h l t => ⟨(R.HR.hWh_disj_cap7 h l t).mono_left (R.hVext_sub_W h),
      (R.HR.hWh_disj_cap7 h l t).mono_left (R.hOF_sub_W h)⟩⟩

/-! ## Section 2 — Strict Interior-Precompact 4-Room Carver & Unconditional Witness -/

/-- **Strict Interior-Precompact 4-Room Carver (`p1bStep3_p181s3_r1_carve_precompact_subRooms`)**:
Carves precompact open sub-rooms `(U_A1, U_A2, V_ext, O_F)` around compact `(K_A1, K_A2, K_V, K_F)`
with ALL FOUR closures strictly inside `HR.W_h h` (and inside `T6.Φ '' T6.W` for `V_ext, O_F`),
simultaneously guaranteeing `Disjoint (closure (U_A2 h)) (closure (V_ext h))`,
`Disjoint (closure (U_A1 h) ∪ closure (U_A2 h)) (closure (O_F h))`, and full `Z_slot` avoidance. -/
theorem p1bStep3_p181s3_r1_carve_precompact_subRooms
    {P0 : P1BStep3Prop181Step0Data C1 S0} {B : ∀ k, CdxS1GraftedBase P0 k}
    (HR : P1BStep3P181S3_R1_HandleRoomsData P0 B)
    (K_A1 K_A2 K_V K_F Z_slot : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M)
    (hKA1_cpt : ∀ h, IsCompact (K_A1 h))
    (hKA1_sub : ∀ h, K_A1 h ⊆ HR.W_h h \ (B h.1).T6.baseCarrier)
    (hKA2_cpt : ∀ h, IsCompact (K_A2 h))
    (hKA2_sub : ∀ h, K_A2 h ⊆ HR.W_h h \ (B h.1).T6.baseCarrier)
    (hKV_cpt : ∀ h, IsCompact (K_V h))
    (hKV_sub : ∀ h, K_V h ⊆ HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W)
    (hKF_cpt : ∀ h, IsCompact (K_F h))
    (hKF_sub : ∀ h, K_F h ⊆ HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W)
    (hZslot_cl : ∀ h, IsClosed (Z_slot h))
    (hKA2_in_Z : ∀ h, K_A2 h ⊆ Z_slot h)
    (hKA1_disj_Z : ∀ h, Disjoint (K_A1 h) (Z_slot h))
    (hKV_disj_Z : ∀ h, Disjoint (K_V h) (Z_slot h))
    (hKF_disj_Z : ∀ h, Disjoint (K_F h) (Z_slot h))
    (hKA1_disj_KF : ∀ h, Disjoint (K_A1 h) (K_F h)) :
    ∃ R : P1BStep3P181S3_R1_FullRoomsBC P0 B,
      R.HR = HR ∧
      (∀ h, K_A1 h ⊆ R.U_A1 h) ∧
      (∀ h, K_A2 h ⊆ R.U_A2 h) ∧
      (∀ h, K_V h ⊆ R.V_ext h) ∧
      (∀ h, K_F h ⊆ R.O_F h) ∧
      (∀ h, IsCompact (closure (R.V_ext h))) ∧
      (∀ h, IsCompact (closure (R.O_F h))) ∧
      (∀ h, closure (R.V_ext h) ⊆ HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W) ∧
      (∀ h, closure (R.O_F h) ⊆ HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W) ∧
      (∀ h, Disjoint (closure (R.U_A2 h)) (closure (R.V_ext h))) ∧
      (∀ h, Disjoint (closure (R.U_A1 h) ∪ closure (R.U_A2 h)) (closure (R.O_F h))) ∧
      (∀ h, Disjoint (closure (R.U_A1 h) ∪ closure (R.V_ext h) ∪ closure (R.O_F h)) (Z_slot h)) := by
  classical
  let H := P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec)
  have hBase_cl (h : H) : IsClosed (B h.1).T6.baseCarrier := (B h.1).T6.isCompact_baseCarrier.isClosed
  choose U_A1 hUA1_o hKA1_U hUA1_cpt hUA1_cl using fun h : H =>
    routeB_exists_open_closure_subset (hKA1_cpt h)
      ((HR.hWh_open h).sdiff (((hBase_cl h).union (hZslot_cl h)).union (hKF_cpt h).isClosed))
      (fun _ hx => ⟨(hKA1_sub h hx).1, fun hb => hb.elim
        (fun h1 => h1.elim (hKA1_sub h hx).2 (Set.disjoint_left.mp (hKA1_disj_Z h) hx))
        (Set.disjoint_left.mp (hKA1_disj_KF h) hx)⟩)
  choose V_ext hVext_o hKV_V hVext_cpt hVext_cl using fun h : H =>
    routeB_exists_open_closure_subset (hKV_cpt h)
      (((HR.hWh_open h).inter (B h.1).T6.openV).sdiff (hZslot_cl h))
      (fun _ hx => ⟨hKV_sub h hx, Set.disjoint_left.mp (hKV_disj_Z h) hx⟩)
  choose O_F hOF_o hKF_O hOF_cpt hOF_cl using fun h : H =>
    routeB_exists_open_closure_subset (hKF_cpt h)
      (((HR.hWh_open h).inter (B h.1).T6.openV).sdiff (isClosed_closure.union (hZslot_cl h)))
      (fun _ hx => ⟨hKF_sub h hx, fun hb => hb.elim
        (fun h1 => (hUA1_cl h h1).2 (Or.inr hx))
        (Set.disjoint_left.mp (hKF_disj_Z h) hx)⟩)
  choose U_A2 hUA2_o hKA2_U hUA2_cpt hUA2_cl using fun h : H =>
    routeB_exists_open_closure_subset (hKA2_cpt h)
      ((HR.hWh_open h).sdiff ((((hBase_cl h).union isClosed_closure).union isClosed_closure).union isClosed_closure))
      (fun _ hx => ⟨(hKA2_sub h hx).1, fun hb => hb.elim
        (fun h1 => h1.elim
          (fun h2 => h2.elim (hKA2_sub h hx).2 (fun hcl => (hUA1_cl h hcl).2 (Or.inl (Or.inr (hKA2_in_Z h hx)))))
          (fun hcl => (hVext_cl h hcl).2 (hKA2_in_Z h hx)))
        (fun hcl => (hOF_cl h hcl).2 (Or.inr (hKA2_in_Z h hx)))⟩)
  have hUA1_base (h : H) : closure (U_A1 h) ⊆ HR.W_h h \ (B h.1).T6.baseCarrier :=
    (hUA1_cl h).trans (sdiff_subset_sdiff Subset.rfl (subset_union_left.trans subset_union_left))
  have hUA2_base (h : H) : closure (U_A2 h) ⊆ HR.W_h h \ (B h.1).T6.baseCarrier :=
    (hUA2_cl h).trans (sdiff_subset_sdiff Subset.rfl
      ((subset_union_left.trans subset_union_left).trans subset_union_left))
  have hUA1_cl_disj_OF (h : H) : Disjoint (closure (U_A1 h)) (closure (O_F h)) :=
    Set.disjoint_right.mpr fun _ hO h1 => (hOF_cl h hO).2 (Or.inl h1)
  have hUA2_cl_disj_OF (h : H) : Disjoint (closure (U_A2 h)) (closure (O_F h)) :=
    Set.disjoint_left.mpr fun _ h2 hO => (hUA2_cl h h2).2 (Or.inr hO)
  refine ⟨{
    HR := HR, U_A1 := U_A1, U_A2 := U_A2, V_ext := V_ext, O_F := O_F
    hUA1_open := hUA1_o, hUA1_cpt := hUA1_cpt, hUA1_cl_sub := hUA1_base
    hUA2_open := hUA2_o, hUA2_cpt := hUA2_cpt, hUA2_cl_sub := hUA2_base
    hUA1_disj_UA2 := fun h => Set.disjoint_right.mpr fun _ h2 h1 => (hUA2_cl h h2).2 (Or.inl (Or.inl (Or.inr h1)))
    hVext_open := hVext_o
    hVext_sub_W := fun h => subset_closure.trans ((hVext_cl h).trans (sdiff_subset.trans inter_subset_left))
    hVext_sub_chart := fun h => subset_closure.trans ((hVext_cl h).trans (sdiff_subset.trans inter_subset_right))
    hOF_open := hOF_o
    hOF_sub_W := fun h => subset_closure.trans ((hOF_cl h).trans (sdiff_subset.trans inter_subset_left))
    hOF_sub_chart := fun h => subset_closure.trans ((hOF_cl h).trans (sdiff_subset.trans inter_subset_right))
    hUA1_disj_OF := fun h => (hUA1_cl_disj_OF h).mono subset_closure subset_closure
    hUA2_disj_OF := fun h => (hUA2_cl_disj_OF h).mono subset_closure subset_closure
    hUA1_cl_disj_OF := fun h => (hUA1_cl_disj_OF h).mono_right subset_closure
    hUA2_cl_disj_OF := fun h => (hUA2_cl_disj_OF h).mono_right subset_closure },
    rfl, hKA1_U, hKA2_U, hKV_V, hKF_O, hVext_cpt, hOF_cpt,
    fun h => (hVext_cl h).trans sdiff_subset, fun h => (hOF_cl h).trans sdiff_subset,
    fun h => Set.disjoint_left.mpr fun _ h2 hV => (hUA2_cl h h2).2 (Or.inl (Or.inr hV)),
    fun h => Disjoint.union_left (hUA1_cl_disj_OF h) (hUA2_cl_disj_OF h),
    fun h => Disjoint.union_left
      (Disjoint.union_left
        (Set.disjoint_left.mpr fun _ h1 hZ => (hUA1_cl h h1).2 (Or.inl (Or.inr hZ)))
        (Set.disjoint_left.mpr fun _ hV hZ => (hVext_cl h hV).2 hZ))
      (Set.disjoint_left.mpr fun _ hO hZ => (hOF_cl h hO).2 (Or.inr hZ))⟩

/-- **Unconditional Strict-Precompact Nonempty Section-(B)+(C) Witness
(`p1bStep3_p181s3_r1_fullRoomsBC_precompact_uncond`)**:
Over any grafted base `B : ∀ k, CdxS1GraftedBase P0 k`, produces `R : P1BStep3P181S3_R1_FullRoomsBC P0 B`
where ALL FIVE rooms `(W_h, U_A1, U_A2, V_ext, O_F)` are nonempty and precompact, with
`closure (V_ext h), closure (O_F h) ⊆ W_h h ∩ T6.Φ '' T6.W`,
`Disjoint (closure (U_A2 h)) (closure (V_ext h))`,
`Disjoint (closure (U_A1 h) ∪ closure (U_A2 h)) (closure (O_F h))`, and `r₃⁺ ⊆ O_F h`. -/
theorem p1bStep3_p181s3_r1_fullRoomsBC_precompact_uncond
    (hCol : P1BStep3CollarAndLShrunk C1) (P0 : P1BStep3Prop181Step0Data C1 S0)
    (B : ∀ k, CdxS1GraftedBase P0 k) :
    ∃ R : P1BStep3P181S3_R1_FullRoomsBC P0 B,
      (∀ h, (R.U_A1 h).Nonempty) ∧
      (∀ h, (R.U_A2 h).Nonempty) ∧
      (∀ h, (R.V_ext h).Nonempty) ∧
      (∀ h, (R.O_F h).Nonempty) ∧
      (∀ h, IsCompact (closure (R.V_ext h))) ∧
      (∀ h, IsCompact (closure (R.O_F h))) ∧
      (∀ h, closure (R.V_ext h) ⊆ R.HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W) ∧
      (∀ h, closure (R.O_F h) ⊆ R.HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W) ∧
      (∀ h, Disjoint (closure (R.U_A2 h)) (closure (R.V_ext h))) ∧
      (∀ h, Disjoint (closure (R.U_A1 h) ∪ closure (R.U_A2 h)) (closure (R.O_F h))) ∧
      (∀ h, (B h.1).T6.Φ '' ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.image ⊆ R.O_F h) := by
  classical
  obtain ⟨HR⟩ := p1bStep3_p181s3_r1_build_handleRooms hCol P0 B
  choose y₁ y₂ hne hy₁_W hy₁_nb hy₂_W hy₂_nb hr3_ne using fun h => r1_two_clean_pts_in_Wh hCol HR h
  let K_F (h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec)) : Set M :=
    (B h.1).T6.Φ '' ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.image
  have hKF_cpt (h) : IsCompact (K_F h) :=
    ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.isCompact_image.image_of_continuousOn
      ((B h.1).T6.smooth.continuousOn.mono (uniDual_03C2B_r3_sub_W (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1))
  have hKF_sub (h) : K_F h ⊆ HR.W_h h ∩ (B h.1).T6.Φ '' (B h.1).T6.W :=
    subset_inter (HR.hWh_contains_r3 h) (image_mono (uniDual_03C2B_r3_sub_W (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1))
  have hKF_base (h) : K_F h ⊆ (B h.1).T6.baseCarrier :=
    uniDual_03C2B_r3_sub_baseCarrier (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1
  obtain ⟨R, hHR, h1U, h2U, h1V, hFO, hVcpt, hOcpt, hVcl, hOcl, h2V, h12O, _⟩ :=
    p1bStep3_p181s3_r1_carve_precompact_subRooms HR (fun h => {y₁ h}) (fun h => {y₂ h})
      (fun h => {y₁ h}) K_F (fun h => {y₂ h})
      (fun _ => isCompact_singleton) (fun h => singleton_subset_iff.mpr ⟨(hy₁_W h).1, hy₁_nb h⟩)
      (fun _ => isCompact_singleton) (fun h => singleton_subset_iff.mpr ⟨(hy₂_W h).1, hy₂_nb h⟩)
      (fun _ => isCompact_singleton) (fun h => singleton_subset_iff.mpr (hy₁_W h))
      hKF_cpt hKF_sub (fun _ => isClosed_singleton) (fun _ => Subset.rfl)
      (fun h => disjoint_singleton.mpr (hne h)) (fun h => disjoint_singleton.mpr (hne h))
      (fun h => disjoint_singleton_right.mpr fun hy => hy₂_nb h (hKF_base h hy))
      (fun h => disjoint_singleton_left.mpr fun hy => hy₁_nb h (hKF_base h hy))
  exact ⟨R, fun h => ⟨y₁ h, h1U h rfl⟩, fun h => ⟨y₂ h, h2U h rfl⟩, fun h => ⟨y₁ h, h1V h rfl⟩,
    fun h => (hr3_ne h).mono (hFO h), hVcpt, hOcpt,
    fun h => hHR.symm ▸ hVcl h, fun h => hHR.symm ▸ hOcl h, h2V, h12O, hFO⟩

/-! ## Section 3 — `RouteB_07A` Slot-Room Extraction & Direct `P1_rich` Assembly Bridges -/

/-- Carves a precompact base-avoiding slot room `U_A2 h ⊆ HR.W_h h \ T6.baseCarrier` around
`(sp h).S_slot.T_slot.carrier` strictly disjoint from `closure (sp h).U_A1 ∪ closure (sp h).V_ext
∪ closure (sp h).O_F` for any `RouteB_07A` per-handle split `sp`. -/
theorem p1bStep3_p181s3_r1_UA2_of_routeBSplit
    {P0 : P1BStep3Prop181Step0Data C1 S0} {B : ∀ k, CdxS1GraftedBase P0 k}
    (HR : P1BStep3P181S3_R1_HandleRoomsData P0 B)
    (env : ∀ h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec),
      P1BStep3UniDualHandleEnv (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1 (HR.W_h h))
    (sp : ∀ h, RouteBStep1SplitHandlePkg (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1 (HR.W_h h) (env h)) :
    ∃ U_A2 : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M,
      (∀ h, IsOpen (U_A2 h)) ∧
      (∀ h, IsCompact (closure (U_A2 h))) ∧
      (∀ h, (sp h).S_slot.T_slot.carrier ⊆ U_A2 h) ∧
      (∀ h, closure (U_A2 h) ⊆ HR.W_h h \ (B h.1).T6.baseCarrier) ∧
      (∀ h, Disjoint (closure (U_A2 h))
        (closure (sp h).U_A1 ∪ closure (sp h).V_ext ∪ closure (sp h).O_F)) ∧
      (Pairwise fun h₁ h₂ => Disjoint (closure (U_A2 h₁)) (closure (U_A2 h₂))) := by
  classical
  let H := P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec)
  have hTcpt (h : H) : IsCompact (sp h).S_slot.T_slot.carrier :=
    (SmoothModelGrope4D.isCompact_bodyCarrier (sp h).S_slot.T_slot).union
      (SmoothModelGrope4D.isCompact_capsCarrier (sp h).S_slot.T_slot)
  let Zp2 (h : H) : Set M := closure (sp h).U_A1 ∪ closure (sp h).V_ext ∪ closure (sp h).O_F
  have hZp2_cl (h : H) : IsClosed (Zp2 h) :=
    (isClosed_closure.union isClosed_closure).union isClosed_closure
  choose U_A2 hUA2_o hT_sub hUA2_cpt hUA2_cl using fun h : H =>
    routeB_exists_open_closure_subset (hTcpt h)
      ((HR.hWh_open h).sdiff ((B h.1).T6.isCompact_baseCarrier.isClosed.union (hZp2_cl h)))
      (fun _ hx => ⟨((sp h).S_slot.hT_UZ hx).1, fun hb => hb.elim ((sp h).S_slot.hT_UZ hx).2
        (Set.disjoint_left.mp (sp h).hSlot_disj_P2 (Or.inl hx))⟩)
  exact ⟨U_A2, hUA2_o, hUA2_cpt, hT_sub,
    fun h => (hUA2_cl h).trans (sdiff_subset_sdiff Subset.rfl subset_union_left),
    fun h => Set.disjoint_left.mpr fun _ hx hP => (hUA2_cl h hx).2 (Or.inr hP),
    fun _ _ hne => (HR.hWh_pw hne).mono
      ((hUA2_cl _).trans sdiff_subset) ((hUA2_cl _).trans sdiff_subset)⟩

/-- **Direct `R1` + `env` → Literal `P1BStep3P181S3_Step1Piece1RichData` Bridge**:
Plugs `HR : P1BStep3P181S3_R1_HandleRoomsData P0 B` and any per-handle `env` on `HR.W_h` directly
into `S1_03.p1bStep3_p181s3_s1_03_piece1Rich_of_graftedBase_and_envs` with zero casts. -/
theorem p1bStep3_p181s3_r1_piece1Rich_of_graftedBase_and_envs
    (hCol : P1BStep3CollarAndLShrunk C1) (P0 : P1BStep3Prop181Step0Data C1 S0)
    (B : ∀ k, CdxS1GraftedBase P0 k)
    (HR : P1BStep3P181S3_R1_HandleRoomsData P0 B)
    (env : ∀ h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec),
      P1BStep3UniDualHandleEnv (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1 (HR.W_h h)) :
    Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :=
  p1bStep3_p181s3_s1_03_piece1Rich_of_graftedBase_and_envs hCol P0 HR.P0_thin
    (fun k i₁ => by rw [HR.hP0_thin_Sraw]; exact HR.hSraw_thin_car k i₁)
    (fun k i₁ => by rw [HR.hP0_thin_Sraw]; exact HR.hSraw_thin_mvf k i₁)
    HR.hP0_thin_Uclean (p1bStep3_p181s3_r1_graftedBase_thin HR) HR.W_h
    HR.hWh_open HR.hWh_sub_H5U HR.hWh_pw
    (fun h l j₁ => by rw [HR.hP0_thin_Sraw]; exact HR.hWh_disj_Sraw h l j₁)
    HR.hWh_disj_cap7 HR.hWh_disj_other_h2 env

/-- **Direct `R1` + Pre-`Z_Sraw` `TM` → Literal `P1BStep3P181S3_Step1Piece1RichData` Bridge**:
Restricts any per-handle exterior dual `TM` built on `HR.U_room h` avoiding
`HR.K_avoid_tor h ∪ HR.Z_Sraw` into `HR.W_h h` via `p1bStep3_p181s3_r1_handleEnv_of_TM` and
assembles full `P1BStep3P181S3_Step1Piece1RichData C1 S0 P0`. -/
theorem p1bStep3_p181s3_r1_piece1Rich_of_graftedBase_and_TM
    (hCol : P1BStep3CollarAndLShrunk C1) (P0 : P1BStep3Prop181Step0Data C1 S0)
    (B : ∀ k, CdxS1GraftedBase P0 k)
    (HR : P1BStep3P181S3_R1_HandleRoomsData P0 B)
    (K_body : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M)
    (TM : ∀ h, P1BStep3UniDualRoomTMinusPkg (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1
      (HR.U_room h) (HR.K_avoid_tor h ∪ HR.Z_Sraw) (K_body h)) :
    Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :=
  p1bStep3_p181s3_r1_piece1Rich_of_graftedBase_and_envs hCol P0 B HR
    (fun h => p1bStep3_p181s3_r1_handleEnv_of_TM HR h (TM h))

end R1PrecompactAndBridge
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_fullRoomsBC_precompact_props
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_carve_precompact_subRooms
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_fullRoomsBC_precompact_uncond
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_UA2_of_routeBSplit
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_piece1Rich_of_graftedBase_and_envs
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_piece1Rich_of_graftedBase_and_TM
