import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_07A_LinkedP1InterfaceAndSplit4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_13_RestrictHandleRoom4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_02_GraftAndRetag4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_10_SlotSubroom4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — `P1_rich` Lane R3 Part 01:
# Concrete Live Stage-3 Dual Slot `(env_r3, slot_r3)` for Field (E)
(`OAI_SwarmP1BDirect_Step3_P181S3_R3_01_BuildSlotR3_4D`)

Dedicated sub-lemma lane for **Field (E)** of `P1BStep3P181S3_Step1Piece1RichData`
(`P181S3_S1_01_RichStep1Assembly4D`, lines 185–189):
```lean
env_r3 : ∀ h : P181S3PlusHdl T6₁ dec₁,
  P1BStep3UniDualHandleEnv (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (W_h h)
slot_r3 : ∀ h : P181S3PlusHdl T6₁ dec₁, P1BStep3UniDualHandleSlot (env_r3 h)
hSlot_disj_UA1 : ∀ h, Disjoint (slot_r3 h).closedCarrier (closure (U_A1 h))
hSlot_disj_Dpos3 : ∀ h, Disjoint (slot_r3 h).closedCarrier (range (D_pos3 h).disc.core)
```

Provides unconditional, zero-obstruction constructors covering every Field (E) assembly pattern:
1. **`P181S3R3FieldEHandlePkg`**: exact per-handle Field (E) bundle (`env_r3`, `slot_r3`,
   `hSlot_disj_UA1`, `hSlot_disj_Dpos3`) together with planar guard-ball localization
   `ball slot_r3.zCenter r_z_slot ⊂ ball 0 1 ∩ r₃⁺.remainingPlane (closedDisk 2)`.
2. **Subroom `TM → env_r3` lifting (`p181s3_r3_env_of_subroomTM`, `p181s3_r3_env_of_roomStep5`)**:
   widens any `P1BStep3UniDualRoomTMinusPkg` (or `RoomStep5Pkg`) from an open subroom `U_sub ⊆ W_h`
   (e.g., `U_A2 h ⊆ W_h h`) to `P1BStep3UniDualHandleEnv ... W_h` via `cdxUltra3A_restrictHandleTM`
   while retaining the carrier inside `U_sub`.
3. **Live `N`-slot and Field (E) builders (`p181s3_r3_build_slots_in_subroom`,
   `p181s3_r3_build_fieldE_from_subroomTM`, `p181s3_r3_build_fieldE_from_UA2_Vext`,
   `p181s3_r3_build_fieldE_from_env_avoid`)**: splits `TM` via
   `p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus (ι := Empty)` and localizes via
   `.shrinkIntoBall`, automatically certifying `hSlot_disj_UA1` and `hSlot_disj_Dpos3` inside
   `U_A2 ⊆ W_h \ (closure U_A1 ∪ range D_pos3.disc.core)` (or `W_h \ (closure U_A1 ∪ V_ext)`).
4. **Composable R2 + R3 single-`env` splitter (`p181s3_r3_split_env_for_R2_and_R3`,
   `p181s3_r3_fieldE_of_splitForR2`)**: splits ANY single `env : P1BStep3UniDualHandleEnv ... W_h`
   into a Field (D) slot + precompact rooms `(S_D, U_A1, V_ext, O_F)` (ready for sibling `R2`) AND
   a guard-ball-localized Field (E) slot `slot_r3` strictly disjoint from
   `closure U_A1 ∪ closure V_ext ∪ closure O_F`.
5. **Global Field (E) & full `P1_rich` assembly bridges (`p181s3_r3_global_fieldE_from_subroomTMs`,
   `p181s3_r3_piece1Rich_of_graftedBase_and_envs`, `p181s3_r3_slot_subroom_ready`)**: bridges
   directly to `P1BStep3P181S3_Step1Piece1RichData` and `CdxS1_10.cdxS1_slot_split_in_subroom`.

Clean Lean 4 proof (standard axioms only).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section BuildSlotR3

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Local Geometric Helpers & Exact Field (E) Package -/

private lemma r3_isOpen_rem2 (C : HandleSites) : IsOpen (C.remainingPlane (closedDisk 2)) := by
  have heq : C.remainingPlane (closedDisk 2) = (⋃ p ∈ C.sites, p.parametrize '' closedDisk 2)ᶜ := by
    ext z; simp only [HandleSites.remainingPlane, mem_compl_iff, mem_iUnion, exists_prop]
  rw [heq]
  exact (C.finite.isCompact_biUnion fun p _ =>
    (isCompact_closedDisk (2 : ℝ)).image p.continuous_parametrize).isClosed.isOpen_compl

private lemma r3_r3_sub_tower
    {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    (dec.r₃ i₁ i₂).surface.image ⊆ T.support := by
  have h1 := (dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage (dec.h₃ i₁ i₂))
  have h2 := h1.trans (Tower.child_subset (dec.h₂ i₁) i₂)
  have h3 := h2.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset dec.h₁ i₁)
  exact congrArg Tower.support dec.eq₁ ▸ h3

private lemma r3_r3_sub_W
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    (dec.r₃ i₁ i₂).surface.image ⊆ T6.W :=
  (r3_r3_sub_tower dec i₁ i₂).trans (subset_union_left.trans T6.base_sub)

private lemma r3_r3_sub_baseCarrier
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆ T6.baseCarrier :=
  (image_mono ((r3_r3_sub_tower dec i₁ i₂).trans subset_union_left)).trans subset_union_left

omit [SecondCountableTopology M] in
private lemma r3_openCaps_sub_caps {K_obs : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K_obs} (G : SmoothModelGrope4D b d),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _ => image_subset_range _ _
  | _ + 1, _, G => union_subset_union
      (iUnion_mono fun j => r3_openCaps_sub_caps (G.childA j))
      (iUnion_mono fun j => r3_openCaps_sub_caps (G.childB j))

/-- **Per-Handle Field (E) Output Bundle (`P181S3R3FieldEHandlePkg`)**:
Packages the exact four Field (E) fields of `P1BStep3P181S3_Step1Piece1RichData`
(`env_r3`, `slot_r3`, `hSlot_disj_UA1`, `hSlot_disj_Dpos3`) together with planar guard-ball
localization of `slot_r3` on `(dec.r₃ i₁ i₂).surface`. -/
structure P181S3R3FieldEHandlePkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (W_h U_A1 : Set M)
    {b_pos3 : FramedDiskBoundary M OG.obstacleWExt}
    (D_pos3 : SmoothCap4D b_pos3) where
  env_r3 : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h
  slot_r3 : P1BStep3UniDualHandleSlot env_r3
  hSlot_disj_UA1 : Disjoint slot_r3.closedCarrier (closure U_A1)
  hSlot_disj_Dpos3 : Disjoint slot_r3.closedCarrier (range D_pos3.disc.core)
  r_z_slot : ℝ
  hrz_slot_pos : 0 < r_z_slot
  hSlot_ball_sub : closedBall slot_r3.zCenter r_z_slot ⊆
    ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)
  hSlot_inter_r3 : range slot_r3.D_slot.disc.framing ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
    T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
      ((dec.r₃ i₁ i₂).surface.sites.planeInclusion '' ball slot_r3.zCenter r_z_slot))

/-- **Composable Single-`env` Split for Sibling Lane R2 + Lane R3 (`P181S3R3SplitForR2AndR3Pkg`)**:
Splits a single `env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h` into:
1. A Field (D) slot `S_D` and precompact open sub-rooms `(U_A1, V_ext, O_F)` ready for sibling
   `R2` (`p181s3_r2_build_fieldD_from_slot_in_rooms`), and
2. A live, guard-ball-localized Field (E) slot `slot_r3` strictly disjoint from
   `closure U_A1 ∪ closure V_ext ∪ closure O_F`. -/
structure P181S3R3SplitForR2AndR3Pkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (W_h : Set M)
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h) where
  -- (A) Field (D) slot & precompact rooms for R2:
  S_D : P1BStep3UniDualHandleSlot env
  U_A1 : Set M
  V_ext : Set M
  O_F : Set M
  hUA1_open : IsOpen U_A1
  hUA1_cpt : IsCompact (closure U_A1)
  hUA1_cl_sub : closure U_A1 ⊆ W_h \ T6.baseCarrier
  hVext_open : IsOpen V_ext
  hVext_cpt : IsCompact (closure V_ext)
  hVext_cl_sub : closure V_ext ⊆ W_h
  hOF_open : IsOpen O_F
  hOF_cpt : IsCompact (closure O_F)
  hOF_cl_sub : closure O_F ⊆ W_h
  hUA1_disj_OF : Disjoint U_A1 O_F
  hSD_T_sub : S_D.T_slot.carrier ⊆ U_A1
  hSD_D_core_sub : range S_D.D_slot.disc.core ⊆ V_ext
  hSD_hit_OF : S_D.D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ O_F
  -- (B) Live Field (E) slot localized in a round planar guard ball & strictly disjoint from R2 rooms:
  slot_r3 : P1BStep3UniDualHandleSlot env
  r_z_slot : ℝ
  hrz_slot_pos : 0 < r_z_slot
  hSlot_ball_sub : closedBall slot_r3.zCenter r_z_slot ⊆
    ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)
  hSlot_inter_r3 : range slot_r3.D_slot.disc.framing ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
    T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
      ((dec.r₃ i₁ i₂).surface.sites.planeInclusion '' ball slot_r3.zCenter r_z_slot))
  hSlot_disj_SD : Disjoint slot_r3.closedCarrier S_D.closedCarrier
  hSlot_disj_R2Rooms : Disjoint slot_r3.closedCarrier (closure U_A1 ∪ closure V_ext ∪ closure O_F)

/-! ## Section 2 — Lifting Subroom `TM` & `RoomStep5` into `P1BStep3UniDualHandleEnv` on `W_h` -/

/-- Lift any exterior dual packet `TM : P1BStep3UniDualRoomTMinusPkg` built inside a subroom
`U_sub ⊆ W_h` (e.g., `U_A2 ⊆ W_h` or `W_h \ (closure U_A1 ∪ V_ext)`) to a
`P1BStep3UniDualHandleEnv` on `W_h`, keeping `T_ext`, `D_ext`, and the collar formula
definitionally unchanged. -/
def p181s3_r3_env_of_subroomTM
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_sub W_h K_avoid_tot K_body_avoid : Set M}
    (hUsub_sub : U_sub ⊆ W_h)
    (hWh_open : IsOpen W_h)
    (hWh_obs : Disjoint W_h OG.obstacleWExt)
    (TM : P1BStep3UniDualRoomTMinusPkg T6 dec i₁ i₂ U_sub K_avoid_tot K_body_avoid)
    (hBase_sub : T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
      K_avoid_tot ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        T6.Φ '' (dec.r₂ i₁).surface.image))
    (hH3Ax_sub :
      (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) ∪
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles) ⊆
        K_avoid_tot) :
    P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h :=
  { K_avoid_tot := K_avoid_tot
    K_body_avoid := K_body_avoid
    TM := cdxUltra3A_restrictHandleTM TM
      ((TM.hText_car_clean.trans sdiff_subset).trans hUsub_sub)
      ((TM.hDext_clean.trans (sdiff_subset.trans inter_subset_right)).trans hUsub_sub)
      (fun u hlo hhi => hUsub_sub (TM.hSB_core_clean u hlo hhi).1.2)
    hU_open := hWh_open
    hU_obs := hWh_obs
    hr₃_W := r3_r3_sub_W T6 dec i₁ i₂
    hBase_sub := hBase_sub
    hH3Ax_sub := hH3Ax_sub }

/-- The lifted environment `p181s3_r3_env_of_subroomTM` retains `T_ext.carrier ⊆ U_sub` and
`range D_ext.disc.framing ⊆ U_sub`. -/
lemma p181s3_r3_env_of_subroomTM_in_subroom
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_sub W_h K_avoid_tot K_body_avoid : Set M}
    (hUsub_sub : U_sub ⊆ W_h)
    (hWh_open : IsOpen W_h)
    (hWh_obs : Disjoint W_h OG.obstacleWExt)
    (TM : P1BStep3UniDualRoomTMinusPkg T6 dec i₁ i₂ U_sub K_avoid_tot K_body_avoid)
    (hBase_sub : T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
      K_avoid_tot ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        T6.Φ '' (dec.r₂ i₁).surface.image))
    (hH3Ax_sub :
      (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) ∪
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles) ⊆
        K_avoid_tot) :
    let env := p181s3_r3_env_of_subroomTM T6 dec i₁ i₂ hUsub_sub hWh_open hWh_obs TM hBase_sub hH3Ax_sub
    env.TM.T_ext.carrier ⊆ U_sub ∧ range env.TM.D_ext.disc.framing ⊆ U_sub :=
  ⟨TM.hText_car_clean.trans sdiff_subset, TM.hDext_clean.trans (sdiff_subset.trans inter_subset_right)⟩

/-- Construct `P1BStep3UniDualHandleEnv ... W_h` directly from a `RoomStep5` packet inside any
open subroom `U_sub ⊆ W_h`, retaining `T_ext.carrier ∪ range D_ext.disc.framing ⊆ U_sub`. -/
theorem p181s3_r3_env_of_roomStep5
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_sub W_h K_avoid_tot K_body_avoid : Set M}
    (hUsub_open : IsOpen U_sub) (hUsub_sub : U_sub ⊆ W_h)
    (hWh_open : IsOpen W_h) (hWh_obs : Disjoint W_h OG.obstacleWExt)
    (hKtot_cl : IsClosed K_avoid_tot) (hKbody_cl : IsClosed K_body_avoid)
    (P5 : P1BStep3UniDualRoomStep5Pkg T6 dec i₁ i₂ U_sub K_avoid_tot K_body_avoid)
    (hBase_sub : T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
      K_avoid_tot ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        T6.Φ '' (dec.r₂ i₁).surface.image))
    (hH3Ax_sub :
      (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) ∪
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles) ⊆
        K_avoid_tot) :
    ∃ env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h,
      env.TM.T_ext.carrier ⊆ U_sub ∧ range env.TM.D_ext.disc.framing ⊆ U_sub := by
  obtain ⟨TM⟩ := p1bStep3_uniDual_03C1B_build_roomTMinus T6 dec i₁ i₂ hUsub_open hKtot_cl hKbody_cl P5
  exact ⟨p181s3_r3_env_of_subroomTM T6 dec i₁ i₂ hUsub_sub hWh_open hWh_obs TM hBase_sub hH3Ax_sub,
    p181s3_r3_env_of_subroomTM_in_subroom T6 dec i₁ i₂ hUsub_sub hWh_open hWh_obs TM hBase_sub hH3Ax_sub⟩

/-! ## Section 3 — Guard-Ball Localization & Multi-Slot Construction in Subrooms -/

/-- Localize ANY live slot `S_raw : P1BStep3UniDualHandleSlot env` into a round planar guard ball
`ball S.zCenter r_z ⊂ ball 0 1 ∩ r₃⁺.remainingPlane (closedDisk 2)`, preserving `α_slot`,
`zCenter`, and `S.closedCarrier ⊆ S_raw.closedCarrier`. -/
theorem p181s3_r3_shrink_slot_into_guardBall
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {W_h : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h}
    (S_raw : P1BStep3UniDualHandleSlot env) :
    ∃ (S : P1BStep3UniDualHandleSlot env) (r_z : ℝ),
      0 < r_z ∧
      S.α_slot = S_raw.α_slot ∧
      S.zCenter = S_raw.zCenter ∧
      S.closedCarrier ⊆ S_raw.closedCarrier ∧
      closedBall S.zCenter r_z ⊆
        ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2) ∧
      range S.D_slot.disc.framing ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
          ((dec.r₃ i₁ i₂).surface.sites.planeInclusion '' ball S.zCenter r_z)) := by
  let S3 := (dec.r₃ i₁ i₂).surface
  have hRem_open : IsOpen (ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2)) :=
    isOpen_ball.inter (r3_isOpen_rem2 S3.sites)
  obtain ⟨r_big, hrbig0, hrbig_sub⟩ :=
    Metric.isOpen_iff.mp hRem_open S_raw.zCenter S_raw.zCenter_props.1
  let r_z : ℝ := r_big / 2
  have hrz0 : 0 < r_z := half_pos hrbig0
  have hBall_raw : closedBall S_raw.zCenter r_z ⊆
      ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2) :=
    (closedBall_subset_ball (half_lt_self hrbig0)).trans hrbig_sub
  obtain ⟨S, hα_eq, hsub, hinter⟩ := S_raw.shrinkIntoBall hrz0 hBall_raw
  have hz_eq : S.zCenter = S_raw.zCenter := by
    simp only [P1BStep3UniDualHandleSlot.zCenter, hα_eq]
  exact ⟨S, r_z, hrz0, hα_eq, hz_eq, hsub, hz_eq ▸ hBall_raw, hz_eq ▸ hinter⟩

set_option maxHeartbeats 2400000 in
/-- **Unified Multi-Slot Subroom Splitter (`p181s3_r3_build_slots_in_subroom`)**:
Given ANY `env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h`, an open subroom `U_sub ⊆ W_h`
containing `env.TM.T_ext.carrier` and `range env.TM.D_ext.disc.framing`, any closed obstacle
`Z_avoid` disjoint from `env.TM.T_ext.carrier ∪ range env.TM.D_ext.disc.framing`, and any slot
count `N : ℕ`, unconditionally builds `N` strictly pairwise full-carrier-disjoint,
`zCenter`-injective, guard-ball-localized live height-2 dual slots `slots : Fin N →
P1BStep3UniDualHandleSlot env` inside `U_sub \ Z_avoid`! -/
theorem p181s3_r3_build_slots_in_subroom
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {W_h U_sub Z_avoid : Set M}
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h)
    (hUsub_open : IsOpen U_sub) (hUsub_sub : U_sub ⊆ W_h)
    (hZ_cl : IsClosed Z_avoid)
    (hT_sub : env.TM.T_ext.carrier ⊆ U_sub)
    (hD_sub : range env.TM.D_ext.disc.framing ⊆ U_sub)
    (hT_disj : Disjoint env.TM.T_ext.carrier Z_avoid)
    (hD_disj : Disjoint (range env.TM.D_ext.disc.framing) Z_avoid)
    (N : ℕ) :
    ∃ (slots : Fin N → P1BStep3UniDualHandleSlot env) (r_z : Fin N → ℝ),
      (∀ q, 0 < r_z q) ∧
      (∀ q, (slots q).closedCarrier ⊆ U_sub) ∧
      (∀ q, Disjoint (slots q).closedCarrier Z_avoid) ∧
      (Pairwise fun q₁ q₂ : Fin N => Disjoint (slots q₁).closedCarrier (slots q₂).closedCarrier) ∧
      Function.Injective (fun q : Fin N => (slots q).zCenter) ∧
      (∀ q, closedBall (slots q).zCenter (r_z q) ⊆
        ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
      (∀ q, range (slots q).D_slot.disc.framing ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
          ((dec.r₃ i₁ i₂).surface.sites.planeInclusion '' ball (slots q).zCenter (r_z q)))) := by
  classical
  let TM := env.TM
  let S3 := (dec.r₃ i₁ i₂).surface
  have hBase_cl : IsClosed T6.baseCarrier := (p1bStep3_t6_baseCarrier_isCompact T6).isClosed
  have hZbad_cl : IsClosed (T6.baseCarrier ∪ Z_avoid) := hBase_cl.union hZ_cl
  have hUsub_obs : Disjoint U_sub OG.obstacleWExt := env.hU_obs.mono_left hUsub_sub
  have hDext_inj : Function.Injective TM.D_ext.disc.framing := injOn_univ.mp TM.hDext_injOn
  have hText_UZ : TM.T_ext.carrier ⊆ U_sub \ (T6.baseCarrier ∪ Z_avoid) := fun y hy => by
    have hc := TM.hText_car_clean hy
    refine ⟨hT_sub hy, fun hbad => hbad.elim (fun hB => ?_) (Set.disjoint_left.mp hT_disj hy)⟩
    by_cases hr3 : y ∈ T6.Φ '' S3.image
    · exact hc.2 (Or.inr hr3)
    · exact hc.2 (Or.inl (Or.inl (env.hBase_sub ⟨hB, hr3⟩)))
  have hDext_open_disj_Text :
      Disjoint (TM.D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) TM.T_ext.carrier := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hb | hc)
    · exact Set.disjoint_left.mp TM.D_ext.open_disj_bdy ⟨p, hp, rfl⟩ (TM.hText_inter_D ▸ ⟨hb, mem_range_self p⟩)
    · exact Set.disjoint_left.mp TM.hText_caps_disj_D hc (mem_range_self p)
  have hText_open_disj_Dext : Disjoint TM.T_ext.openCapsCarrier (Set.range TM.D_ext.disc.framing) :=
    TM.hText_caps_disj_D.mono_left (r3_openCaps_sub_caps TM.T_ext)
  obtain ⟨α_h, ρ_h, hα_h, hρ_h0, hρ_h32, T_ext2, D_ext2, -, -,
      hT2_UZ, -, hD2_rng, hD2_inj, hD2_fr, -, hD2_open_T2, hT2_open_D2, hT2_pw, -⟩ :=
    p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus (ι := Empty)
      (b_out := Empty.elim)
      P.orient hUsub_open hUsub_obs hZbad_cl
      TM.T_ext TM.D_ext hDext_inj hText_UZ hDext_open_disj_Text hText_open_disj_Dext hD_sub
      (fun t => Empty.elim t) (fun t => Empty.elim t) (fun t => Empty.elim t)
      (fun t => Empty.elim t) (fun t => Empty.elim t) (fun t => Empty.elim t) N
  let rawSlots : Fin N → P1BStep3UniDualHandleSlot env := fun q =>
    { α_slot := α_h q, ρ_slot := ρ_h, hα_slot := hα_h q, hρ_slot0 := hρ_h0, hρ_slot32 := hρ_h32
      b_slot := TM.b_ext.subDisc (hα_h q) hρ_h0 hρ_h32
      T_slot := T_ext2 q, D_slot := D_ext2 q
      hT_UZ := fun _ hy => ⟨hUsub_sub (hT2_UZ q hy).1, fun hB => (hT2_UZ q hy).2 (Or.inl hB)⟩
      hD_inj := hD2_inj q, hD_rng := hD2_rng q, hD_fr := hD2_fr q
      hD_open_disj_T := hD2_open_T2 q, hT_open_disj_D := hT2_open_D2 q }
  choose slots r_z hrz0 _ _ hSlot_sub_raw hBall_sub hInter_r3 using fun q : Fin N =>
    p181s3_r3_shrink_slot_into_guardBall (rawSlots q)
  have hPw : Pairwise fun q₁ q₂ : Fin N => Disjoint (slots q₁).closedCarrier (slots q₂).closedCarrier :=
    fun _ _ hne => (hT2_pw hne).mono (hSlot_sub_raw _) (hSlot_sub_raw _)
  have hSub : ∀ q, (slots q).closedCarrier ⊆ U_sub := fun q =>
    (hSlot_sub_raw q).trans (union_subset ((hT2_UZ q).trans sdiff_subset) ((hD2_rng q).trans hD_sub))
  have hDisj : ∀ q, Disjoint (slots q).closedCarrier Z_avoid := fun q =>
    (Disjoint.union_left
      (Set.disjoint_left.mpr fun _ hy hZ => (hT2_UZ q hy).2 (Or.inr hZ))
      (hD_disj.mono_left (hD2_rng q))).mono_left (hSlot_sub_raw q)
  have hZinj : Function.Injective (fun q : Fin N => (slots q).zCenter) := by
    intro q₁ q₂ hEq
    dsimp only at hEq
    by_contra hne
    have hpt : (slots q₁).D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (slots q₂).D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [(slots q₁).zCenter_props.2.1, (slots q₂).zCenter_props.2.1, hEq]
    exact Set.disjoint_left.mp (hPw hne)
      (Or.inr ((slots q₁).D_slot.disc.range_core_subset (mem_range_self _)))
      (Or.inr (hpt ▸ (slots q₂).D_slot.disc.range_core_subset (mem_range_self _)))
  exact ⟨slots, r_z, hrz0, hSub, hDisj, hPw, hZinj, hBall_sub, hInter_r3⟩

/-! ## Section 4 — Primary Field (E) Builders (`U_A2 ⊆ W_h` & Direct Obstacle-Avoiding `env`) -/

/-- **Primary Field (E) Builder inside `U_A2 ⊆ W_h` (`p181s3_r3_build_fieldE_from_subroomTM`)**:
Given an open subroom `U_A2 ⊆ W_h` disjoint from `closure U_A1` and `range D_pos3.disc.core`
carrying `TM : P1BStep3UniDualRoomTMinusPkg T6 dec i₁ i₂ U_A2 K_avoid_tot K_body_avoid`,
unconditionally produces `pkg : P181S3R3FieldEHandlePkg T6 dec i₁ i₂ W_h U_A1 D_pos3` with
`pkg.slot_r3.closedCarrier ⊆ U_A2` (certifying `hSlot_disj_UA1` and `hSlot_disj_Dpos3`
automatically!). -/
theorem p181s3_r3_build_fieldE_from_subroomTM
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {W_h U_A1 U_A2 K_avoid_tot K_body_avoid : Set M}
    {b_pos3 : FramedDiskBoundary M OG.obstacleWExt}
    (D_pos3 : SmoothCap4D b_pos3)
    (hWh_open : IsOpen W_h) (hWh_obs : Disjoint W_h OG.obstacleWExt)
    (hUA2_open : IsOpen U_A2) (hUA2_sub_Wh : U_A2 ⊆ W_h)
    (hUA2_disj_UA1 : Disjoint U_A2 (closure U_A1))
    (hUA2_disj_Dpos3 : Disjoint U_A2 (range D_pos3.disc.core))
    (TM : P1BStep3UniDualRoomTMinusPkg T6 dec i₁ i₂ U_A2 K_avoid_tot K_body_avoid)
    (hBase_sub : T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
      K_avoid_tot ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        T6.Φ '' (dec.r₂ i₁).surface.image))
    (hH3Ax_sub :
      (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) ∪
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles) ⊆
        K_avoid_tot) :
    ∃ pkg : P181S3R3FieldEHandlePkg T6 dec i₁ i₂ W_h U_A1 D_pos3,
      pkg.slot_r3.closedCarrier ⊆ U_A2 := by
  let env := p181s3_r3_env_of_subroomTM T6 dec i₁ i₂ hUA2_sub_Wh hWh_open hWh_obs TM hBase_sub hH3Ax_sub
  obtain ⟨hT_sub, hD_sub⟩ :=
    p181s3_r3_env_of_subroomTM_in_subroom T6 dec i₁ i₂ hUA2_sub_Wh hWh_open hWh_obs TM hBase_sub hH3Ax_sub
  obtain ⟨slots, r_z, hrz0, hSub, -, -, -, hBall, hInter⟩ :=
    p181s3_r3_build_slots_in_subroom env hUA2_open hUA2_sub_Wh isClosed_empty
      hT_sub hD_sub (disjoint_empty _) (disjoint_empty _) 1
  exact ⟨{
    env_r3 := env
    slot_r3 := slots 0
    hSlot_disj_UA1 := hUA2_disj_UA1.mono_left (hSub 0)
    hSlot_disj_Dpos3 := hUA2_disj_Dpos3.mono_left (hSub 0)
    r_z_slot := r_z 0
    hrz_slot_pos := hrz0 0
    hSlot_ball_sub := hBall 0
    hSlot_inter_r3 := hInter 0 }, hSub 0⟩

/-- **Corollary for Disjoint `(U_A2, closure U_A1, V_ext)` (`p181s3_r3_build_fieldE_from_UA2_Vext`)**:
When `U_A2 ⊆ W_h` is disjoint from `closure U_A1` and `V_ext`, and `range D_pos3.disc.framing ⊆ V_ext`,
produces `P181S3R3FieldEHandlePkg` with BOTH `hSlot_disj_UA1`, `hSlot_disj_Dpos3`, AND full framing
disjointness `Disjoint pkg.slot_r3.closedCarrier (range D_pos3.disc.framing)`. -/
theorem p181s3_r3_build_fieldE_from_UA2_Vext
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {W_h U_A1 V_ext U_A2 K_avoid_tot K_body_avoid : Set M}
    {b_pos3 : FramedDiskBoundary M OG.obstacleWExt}
    (D_pos3 : SmoothCap4D b_pos3)
    (hWh_open : IsOpen W_h) (hWh_obs : Disjoint W_h OG.obstacleWExt)
    (hUA2_open : IsOpen U_A2) (hUA2_sub_Wh : U_A2 ⊆ W_h)
    (hUA2_disj_UA1 : Disjoint U_A2 (closure U_A1))
    (hUA2_disj_Vext : Disjoint U_A2 V_ext)
    (hDpos3_sub_Vext : range D_pos3.disc.framing ⊆ V_ext)
    (TM : P1BStep3UniDualRoomTMinusPkg T6 dec i₁ i₂ U_A2 K_avoid_tot K_body_avoid)
    (hBase_sub : T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
      K_avoid_tot ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        T6.Φ '' (dec.r₂ i₁).surface.image))
    (hH3Ax_sub :
      (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) ∪
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles) ⊆
        K_avoid_tot) :
    ∃ pkg : P181S3R3FieldEHandlePkg T6 dec i₁ i₂ W_h U_A1 D_pos3,
      pkg.slot_r3.closedCarrier ⊆ U_A2 ∧
      Disjoint pkg.slot_r3.closedCarrier (range D_pos3.disc.framing) := by
  obtain ⟨pkg, hSub⟩ := p181s3_r3_build_fieldE_from_subroomTM T6 dec i₁ i₂ D_pos3
    hWh_open hWh_obs hUA2_open hUA2_sub_Wh hUA2_disj_UA1
    (hUA2_disj_Vext.mono_right (D_pos3.disc.range_core_subset.trans hDpos3_sub_Vext))
    TM hBase_sub hH3Ax_sub
  exact ⟨pkg, hSub, hUA2_disj_Vext.mono hSub hDpos3_sub_Vext⟩

/-- **Direct Field (E) Builder from an Obstacle-Avoiding `env` (`p181s3_r3_build_fieldE_from_env_avoid`)**:
Given an existing `env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h` whose height-3 dual
`(env.TM.T_ext, env.TM.D_ext)` avoids `closure U_A1 ∪ range D_pos3.disc.core`, constructs
`P181S3R3FieldEHandlePkg` with `pkg.env_r3 = env`. -/
theorem p181s3_r3_build_fieldE_from_env_avoid
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {W_h U_A1 : Set M}
    {b_pos3 : FramedDiskBoundary M OG.obstacleWExt}
    (D_pos3 : SmoothCap4D b_pos3)
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h)
    (hT_disj : Disjoint env.TM.T_ext.carrier (closure U_A1 ∪ range D_pos3.disc.core))
    (hD_disj : Disjoint (range env.TM.D_ext.disc.framing) (closure U_A1 ∪ range D_pos3.disc.core)) :
    ∃ pkg : P181S3R3FieldEHandlePkg T6 dec i₁ i₂ W_h U_A1 D_pos3,
      pkg.env_r3 = env := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hZ_cl : IsClosed (closure U_A1 ∪ range D_pos3.disc.core) :=
    isClosed_closure.union (isCompact_range D_pos3.disc.core.continuous).isClosed
  obtain ⟨slots, r_z, hrz0, -, hDisj, -, -, hBall, hInter⟩ :=
    p181s3_r3_build_slots_in_subroom env env.hU_open Subset.rfl hZ_cl
      (env.TM.hText_car_clean.trans sdiff_subset)
      (env.TM.hDext_clean.trans (sdiff_subset.trans inter_subset_right))
      hT_disj hD_disj 1
  exact ⟨{
    env_r3 := env
    slot_r3 := slots 0
    hSlot_disj_UA1 := (hDisj 0).mono_right subset_union_left
    hSlot_disj_Dpos3 := (hDisj 0).mono_right subset_union_right
    r_z_slot := r_z 0
    hrz_slot_pos := hrz0 0
    hSlot_ball_sub := hBall 0
    hSlot_inter_r3 := hInter 0 }, rfl⟩

/-! ## Section 5 — Composable R2 + R3 Splitter & `RouteB_07A` / `P1_rich` Bridges -/

/-- **Composable Single-`env` Splitter for Sibling R2 + R3 (`p181s3_r3_split_env_for_R2_and_R3`)**:
Splits ANY single `env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h` into TWO strictly
carrier-disjoint live height-2 slots `(S_D, slot_r3)` plus precompact open sub-rooms
`(U_A1, V_ext, O_F)` for `S_D` whose closures are 100% disjoint from `slot_r3.closedCarrier`!
Feeding `(S_D, U_A1, V_ext, O_F)` into sibling `R2` (`p181s3_r2_build_fieldD_from_slot_in_rooms`)
automatically satisfies both `hSlot_disj_UA1` and `hSlot_disj_Dpos3`! -/
theorem p181s3_r3_split_env_for_R2_and_R3
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {W_h : Set M}
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h) :
    Nonempty (P181S3R3SplitForR2AndR3Pkg T6 dec i₁ i₂ W_h env) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hBase_cl : IsClosed T6.baseCarrier := (p1bStep3_t6_baseCarrier_isCompact T6).isClosed
  obtain ⟨slots, r_z, hrz0, -, -, hPw, -, hBall, hInter⟩ :=
    p181s3_r3_build_slots_in_subroom env env.hU_open Subset.rfl isClosed_empty
      (env.TM.hText_car_clean.trans sdiff_subset)
      (env.TM.hDext_clean.trans (sdiff_subset.trans inter_subset_right))
      (disjoint_empty _) (disjoint_empty _) 2
  let S_D : P1BStep3UniDualHandleSlot env := slots 0
  let S_E : P1BStep3UniDualHandleSlot env := slots 1
  have hSE_disj_SD : Disjoint S_E.closedCarrier S_D.closedCarrier :=
    hPw (show (1 : Fin 2) ≠ 0 by decide)
  have hSE_cl : IsClosed S_E.closedCarrier := S_E.isCompact_closedCarrier.isClosed
  have hSD_T_cpt : IsCompact S_D.T_slot.carrier :=
    (SmoothModelGrope4D.isCompact_bodyCarrier S_D.T_slot).union
      (SmoothModelGrope4D.isCompact_capsCarrier S_D.T_slot)
  have hSD_T_in : S_D.T_slot.carrier ⊆ W_h \ (T6.baseCarrier ∪ S_E.closedCarrier) := fun y hy =>
    ⟨(S_D.hT_UZ hy).1, fun hbad =>
      hbad.elim (S_D.hT_UZ hy).2 (fun hE => Set.disjoint_left.mp hSE_disj_SD hE (Or.inl hy))⟩
  obtain ⟨U_A1, hUA1_open, hSD_T_UA1, hUA1_cpt, hUA1_cl_all⟩ :=
    routeB_exists_open_closure_subset hSD_T_cpt (env.hU_open.sdiff (hBase_cl.union hSE_cl)) hSD_T_in
  have hSD_core_cpt : IsCompact (range S_D.D_slot.disc.core) :=
    isCompact_range S_D.D_slot.disc.core.continuous
  have hSD_core_in : range S_D.D_slot.disc.core ⊆ W_h \ S_E.closedCarrier := fun y hy =>
    ⟨S_D.closedCarrier_sub_U (Or.inr (S_D.D_slot.disc.range_core_subset hy)),
      fun hE => Set.disjoint_left.mp hSE_disj_SD hE (Or.inr (S_D.D_slot.disc.range_core_subset hy))⟩
  obtain ⟨V_ext, hVext_open, hSD_core_Vext, hVext_cpt, hVext_cl_all⟩ :=
    routeB_exists_open_closure_subset hSD_core_cpt (env.hU_open.sdiff hSE_cl) hSD_core_in
  let p₀ : M := S_D.D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩
  have hp0_base : p₀ ∈ T6.baseCarrier := by
    refine r3_r3_sub_baseCarrier T6 dec i₁ i₂ ?_
    dsimp only [p₀]
    rw [S_D.zCenter_props.2.1]
    have hsrc : S_D.zCenter ∈ (dec.r₃ i₁ i₂).surface.sites.planeChartSource := by
      rw [HandleSites.planeChartSource, (dec.r₃ i₁ i₂).surface.sites.remainingPlane_iff]
      intro p hp hmem
      exact (dec.r₃ i₁ i₂).surface.sites.remainingPlane_iff.mp S_D.zCenter_props.1.2 p hp
        (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))
    have hmem_surf : (dec.r₃ i₁ i₂).surface.sites.planeInclusion S_D.zCenter ∈
        (dec.r₃ i₁ i₂).surface.sites.surface :=
      ((dec.r₃ i₁ i₂).surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp S_D.zCenter_props.1.1).le)
    exact ⟨_, ⟨_, hmem_surf, rfl⟩, rfl⟩
  have hp0_in : ({p₀} : Set M) ⊆ W_h \ (S_E.closedCarrier ∪ closure U_A1) := by
    rintro _ rfl
    refine ⟨S_D.closedCarrier_sub_U (Or.inr (S_D.D_slot.disc.range_core_subset (mem_range_self _))), ?_⟩
    rintro (hE | hU1)
    · exact Set.disjoint_left.mp hSE_disj_SD hE (Or.inr (S_D.D_slot.disc.range_core_subset (mem_range_self _)))
    · exact (hUA1_cl_all hU1).2 (Or.inl hp0_base)
  obtain ⟨O_F, hOF_open, hp0_OF, hOF_cpt, hOF_cl_all⟩ :=
    routeB_exists_open_closure_subset isCompact_singleton
      (env.hU_open.sdiff (hSE_cl.union isClosed_closure)) hp0_in
  exact ⟨{
    S_D := S_D
    U_A1 := U_A1, V_ext := V_ext, O_F := O_F
    hUA1_open := hUA1_open, hUA1_cpt := hUA1_cpt
    hUA1_cl_sub := fun _ hy => ⟨(hUA1_cl_all hy).1, fun hB => (hUA1_cl_all hy).2 (Or.inl hB)⟩
    hVext_open := hVext_open, hVext_cpt := hVext_cpt, hVext_cl_sub := hVext_cl_all.trans sdiff_subset
    hOF_open := hOF_open, hOF_cpt := hOF_cpt, hOF_cl_sub := hOF_cl_all.trans sdiff_subset
    hUA1_disj_OF := Set.disjoint_left.mpr fun _ h1 h2 =>
      (hOF_cl_all (subset_closure h2)).2 (Or.inr (subset_closure h1))
    hSD_T_sub := hSD_T_UA1
    hSD_D_core_sub := hSD_core_Vext
    hSD_hit_OF := hp0_OF rfl
    slot_r3 := S_E
    r_z_slot := r_z 1, hrz_slot_pos := hrz0 1
    hSlot_ball_sub := hBall 1, hSlot_inter_r3 := hInter 1
    hSlot_disj_SD := hSE_disj_SD
    hSlot_disj_R2Rooms := Set.disjoint_left.mpr fun _ hE hR => by
      rcases hR with (h1 | h2) | h3
      · exact (hUA1_cl_all h1).2 (Or.inr hE)
      · exact (hVext_cl_all h2).2 hE
      · exact (hOF_cl_all h3).2 (Or.inl hE) }⟩

/-- Extract `P181S3R3FieldEHandlePkg` from `P181S3R3SplitForR2AndR3Pkg` for ANY `D_pos3` whose
core (or framing) lies inside `sp.V_ext` (e.g., produced by sibling `R2`). -/
def p181s3_r3_fieldE_of_splitForR2
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {W_h : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h}
    (sp : P181S3R3SplitForR2AndR3Pkg T6 dec i₁ i₂ W_h env)
    {b_pos3 : FramedDiskBoundary M OG.obstacleWExt}
    (D_pos3 : SmoothCap4D b_pos3)
    (hD_core_sub : range D_pos3.disc.core ⊆ sp.V_ext) :
    P181S3R3FieldEHandlePkg T6 dec i₁ i₂ W_h sp.U_A1 D_pos3 :=
  { env_r3 := env
    slot_r3 := sp.slot_r3
    hSlot_disj_UA1 := sp.hSlot_disj_R2Rooms.mono_right (subset_union_left.trans subset_union_left)
    hSlot_disj_Dpos3 := sp.hSlot_disj_R2Rooms.mono_right
      (hD_core_sub.trans (subset_closure.trans (subset_union_right.trans subset_union_left)))
    r_z_slot := sp.r_z_slot
    hrz_slot_pos := sp.hrz_slot_pos
    hSlot_ball_sub := sp.hSlot_ball_sub
    hSlot_inter_r3 := sp.hSlot_inter_r3 }

/-- Extract `P181S3R3FieldEHandlePkg` directly from any compiled `RouteBStep1SplitHandlePkg`. -/
def p181s3_r3_fieldE_of_routeBSplit
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {W_h : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h}
    (sp : RouteBStep1SplitHandlePkg T6 dec i₁ i₂ W_h env) :
    P181S3R3FieldEHandlePkg T6 dec i₁ i₂ W_h sp.U_A1 sp.D_pos3 :=
  { env_r3 := env
    slot_r3 := sp.S_slot
    hSlot_disj_UA1 := sp.hSlot_disj_P2.mono_right (subset_union_left.trans subset_union_left)
    hSlot_disj_Dpos3 := sp.hSlot_disj_P2.mono_right
      (sp.D_pos3.disc.range_core_subset.trans
        (sp.hDpos3_sub_Vext.trans (subset_closure.trans (subset_union_right.trans subset_union_left))))
    r_z_slot := sp.r_z_slot
    hrz_slot_pos := sp.hrz_slot_pos
    hSlot_ball_sub := sp.hSlot_ball_sub
    hSlot_inter_r3 := sp.hSlot_inter_r3 }

/-- Simultaneously split any `env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h` (with `hCol_l`)
into BOTH `RouteBStep1SplitHandlePkg` (Fields C subrooms + D) AND `P181S3R3FieldEHandlePkg`
(Field E). -/
theorem p181s3_r3_build_fieldE_and_routeBSplit_of_env
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (hCol_l : Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁).support))
    {W_h : Set M}
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h) :
    ∃ sp : RouteBStep1SplitHandlePkg T6 dec i₁ i₂ W_h env,
      Nonempty (P181S3R3FieldEHandlePkg T6 dec i₁ i₂ W_h sp.U_A1 sp.D_pos3) := by
  obtain ⟨sp⟩ := routeB_split_handleEnv_to_h3Patch_and_liveSlot T6 dec i₁ i₂ hCol_l env
  exact ⟨sp, ⟨p181s3_r3_fieldE_of_routeBSplit sp⟩⟩

/-! ## Section 6 — Global Family Constructors & Piece-3 Subroom Readiness -/

/-- **Global Family Field (E) Builder over `P181S3PlusHdl T6₁ dec₁`**
(`p181s3_r3_global_fieldE_from_subroomTMs`):
Given per-handle subrooms `U_A2 h ⊆ W_h h` disjoint from `closure (U_A1 h)` and
`range (D_pos3 h).disc.core` carrying `TM h`, unconditionally constructs EVERY Field (E) field
of `P1BStep3P181S3_Step1Piece1RichData` across all `h : P181S3PlusHdl T6₁ dec₁`! -/
theorem p181s3_r3_global_fieldE_from_subroomTMs
    (T6₁ : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (dec₁ : ∀ k, SixLevelTowerDecomp (T6₁ k).tower)
    (W_h U_A1 U_A2 K_avoid_tot K_body_avoid : P181S3PlusHdl T6₁ dec₁ → Set M)
    (b_pos3 : P181S3PlusHdl T6₁ dec₁ → FramedDiskBoundary M OG.obstacleWExt)
    (D_pos3 : ∀ h, SmoothCap4D (b_pos3 h))
    (hWh_open : ∀ h, IsOpen (W_h h))
    (hWh_obs : ∀ h, Disjoint (W_h h) OG.obstacleWExt)
    (hUA2_open : ∀ h, IsOpen (U_A2 h))
    (hUA2_sub_Wh : ∀ h, U_A2 h ⊆ W_h h)
    (hUA2_disj_UA1 : ∀ h, Disjoint (U_A2 h) (closure (U_A1 h)))
    (hUA2_disj_Dpos3 : ∀ h, Disjoint (U_A2 h) (range (D_pos3 h).disc.core))
    (TM : ∀ h : P181S3PlusHdl T6₁ dec₁,
      P1BStep3UniDualRoomTMinusPkg (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1
        (U_A2 h) (K_avoid_tot h) (K_body_avoid h))
    (hBase_sub : ∀ h : P181S3PlusHdl T6₁ dec₁,
      (T6₁ h.1).baseCarrier \ (T6₁ h.1).Φ '' ((dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆
        K_avoid_tot h ∪ ((T6₁ h.1).Φ '' ((dec₁ h.1).h₂ h.2.1 (p1bStep3_dualStage2Outlet (dec₁ h.1) h.2.2.1)).support ∪
          (T6₁ h.1).Φ '' ((dec₁ h.1).r₂ h.2.1).surface.image))
    (hH3Ax_sub : ∀ h : P181S3PlusHdl T6₁ dec₁,
      (⋃ i₃ : ((dec₁ h.1).r₃ h.2.1 h.2.2.1).Outlet, (T6₁ h.1).Φ '' ((dec₁ h.1).h₃ h.2.1 h.2.2.1 i₃).support) ∪
        (T6₁ h.1).Φ '' (((dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
          ((dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.axisCircles) ⊆
        K_avoid_tot h) :
    ∃ (env_r3 : ∀ h : P181S3PlusHdl T6₁ dec₁,
        P1BStep3UniDualHandleEnv (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (W_h h))
      (slot_r3 : ∀ h : P181S3PlusHdl T6₁ dec₁, P1BStep3UniDualHandleSlot (env_r3 h)),
      (∀ h, (slot_r3 h).closedCarrier ⊆ U_A2 h) ∧
      (∀ h, Disjoint (slot_r3 h).closedCarrier (closure (U_A1 h))) ∧
      (∀ h, Disjoint (slot_r3 h).closedCarrier (range (D_pos3 h).disc.core)) := by
  classical
  choose pkg hSub using fun h : P181S3PlusHdl T6₁ dec₁ =>
    p181s3_r3_build_fieldE_from_subroomTM (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (D_pos3 h)
      (hWh_open h) (hWh_obs h) (hUA2_open h) (hUA2_sub_Wh h) (hUA2_disj_UA1 h) (hUA2_disj_Dpos3 h)
      (TM h) (hBase_sub h) (hH3Ax_sub h)
  exact ⟨fun h => (pkg h).env_r3, fun h => (pkg h).slot_r3,
    hSub, fun h => (pkg h).hSlot_disj_UA1, fun h => (pkg h).hSlot_disj_Dpos3⟩

/-- **Complete `P1_rich` Assembly from Grafted Base + Clean Rooms `W_h` + `env`**
(`p181s3_r3_piece1Rich_of_graftedBase_and_envs`):
Given any normal-thinned `P0'`, grafted base `base : ∀ k, CdxS1GraftedBase P0' k`, clean
pairwise-disjoint handle rooms `W_h`, and per-handle `env : ∀ h, P1BStep3UniDualHandleEnv ... (W_h h)`,
unconditionally splits every handle via `routeB_split_handleEnv_to_h3Patch_and_liveSlot` to assemble
the ENTIRE `P1BStep3P181S3_Step1Piece1RichData C1 S0 P0` (Fields A–E)! -/
theorem p181s3_r3_piece1Rich_of_graftedBase_and_envs
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1}
    (P0 P0' : P1BStep3Prop181Step0Data C1 S0)
    (hC : ∀ k i₁, (P0'.S_raw k i₁).closedCarrier ⊆ (P0.S_raw k i₁).closedCarrier)
    (hM : ∀ k i₁, (P0'.S_raw k i₁).mvfClosedCarrier ⊆ (P0.S_raw k i₁).mvfClosedCarrier)
    (hU : P0'.U_clean = P0.U_clean)
    (base : ∀ k, CdxS1GraftedBase P0' k)
    (W_h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec) → Set M)
    (env : ∀ h, P1BStep3UniDualHandleEnv (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1 (W_h h))
    (hW_open : ∀ h, IsOpen (W_h h))
    (hW_sub : ∀ h, W_h h ⊆ H5.U h.1)
    (hW_pw : Pairwise fun h₁ h₂ => Disjoint (W_h h₁) (W_h h₂))
    (hW_S : ∀ h l j₁, Disjoint (W_h h) (P0'.S_raw l j₁).closedCarrier)
    (hW_C : ∀ h l t, Disjoint (W_h h) (range ((base l).cap7_pos t).disc.disc.core))
    (hW_H : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (W_h h₁)
      ((base h₂.1).T6.Φ '' ((base h₂.1).dec.h₂ h₂.2.1 h₂.2.2.1).support)) :
    Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) := by
  classical
  let T6₁ := fun k => (base k).T6
  let dec₁ := fun k => (base k).dec
  let H := P181S3PlusHdl T6₁ dec₁
  have hCol_graft (k : OG.κ) (i₁ : (dec₁ k).r₁.Outlet) :
      Disjoint (range (T6₁ k).collar.collarMap ∪ (T6₁ k).Φ '' (T6₁ k).L)
        ((T6₁ k).Φ '' ((dec₁ k).h₁ i₁).support) := by
    have hCL : range (T6₁ k).collar.collarMap ∪ (T6₁ k).Φ '' (T6₁ k).L ⊆
        range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L :=
      union_subset ((base k).hCol_eq ▸ subset_union_left) ((base k).hL_img_sub.trans subset_union_right)
    refine Disjoint.mono hCL ((base k).h1_sub i₁)
      (Disjoint.union_right (hCol k (S0.dec k) ((base k).hr1_eq ▸ i₁)) ?_)
    have hUc : P0'.U_clean k ((base k).hr1_eq ▸ i₁) = P0.U_clean k ((base k).hr1_eq ▸ i₁) :=
      congrFun (congrFun hU k) _
    rw [hUc]
    refine (P0.U_clean_disj_r1_L_col k ((base k).hr1_eq ▸ i₁)).symm.mono ?_ subset_closure
    rintro x (hxC | hxL); exact Or.inr hxC; exact Or.inl (image_mono subset_union_right hxL)
  let sp : ∀ h : H, RouteBStep1SplitHandlePkg (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (W_h h) (env h) :=
    fun h => Classical.choice (routeB_split_handleEnv_to_h3Patch_and_liveSlot
      (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (hCol_graft h.1 h.2.1) (env h))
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
    hPlus_h2_img_eq := fun k i₁ i₂ h => (base k).hPlus_h2_img_eq i₁ i₂ h
    ePlusTerm := fun k => (base k).ePlusTerm
    cap7_pos := fun k t => (base k).cap7_pos t
    hcap7_pos_core := fun k t u => (base k).hcap7_pos_core t u
    hcap7_pos_fr := fun k t => (base k).hcap7_pos_fr t
    S_raw_thin := P0'.S_raw
    hSraw_thin_car := hC
    hSraw_thin_mvf := hM
    hSraw_thin_in_W := fun k i₁ => (base k).hSR_in_W i₁
    W_h := W_h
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
    hDpos3_core_inter_base := fun h x hxB => (sp h).hUniq0 x
      ((sp h).hVext_inter_base
        ⟨subset_closure ((sp h).hDpos3_sub_Vext ((sp h).D_pos3.disc.range_core_subset (mem_range_self x))), hxB⟩)
    hDpos3_fr_disj_otherBase := fun h => Set.disjoint_left.mpr fun _ hyD hyB =>
      hyB.2 ((sp h).hVext_inter_base ⟨subset_closure ((sp h).hDpos3_sub_Vext hyD), hyB.1⟩)
    env_r3 := env
    slot_r3 := fun h => (sp h).S_slot
    hSlot_disj_UA1 := fun h => (p181s3_r3_fieldE_of_routeBSplit (sp h)).hSlot_disj_UA1
    hSlot_disj_Dpos3 := fun h => (p181s3_r3_fieldE_of_routeBSplit (sp h)).hSlot_disj_Dpos3 }⟩

/-- **Piece-3 Subroom & On-Demand Splitting Readiness (`p181s3_r3_slot_subroom_ready`)**:
Certifies that any `pkg : P181S3R3FieldEHandlePkg T6 dec i₁ i₂ W_h U_A1 D_pos3` sits inside a
precompact open subroom `U_slot ⊆ W_h` whose closure avoids `closure U_A1`, `range D_pos3.disc.core`,
any closed obstacle `Z` disjoint from `pkg.slot_r3.closedCarrier`, AND the entire nonregular base,
supporting zero-obstruction on-demand `N`-way splitting into `P1BStep3SurfaceDualSpheres`! -/
theorem p181s3_r3_slot_subroom_ready
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    (hCol_l : Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁).support))
    {W_h U_A1 Z : Set M}
    {b_pos3 : FramedDiskBoundary M OG.obstacleWExt}
    {D_pos3 : SmoothCap4D b_pos3}
    (pkg : P181S3R3FieldEHandlePkg T6 dec i₁ i₂ W_h U_A1 D_pos3)
    (hZ_cl : IsClosed Z)
    (hSlot_disj_Z : Disjoint pkg.slot_r3.closedCarrier Z) :
    ∃ U_slot : Set M,
      IsOpen U_slot ∧
      pkg.slot_r3.closedCarrier ⊆ U_slot ∧
      IsCompact (closure U_slot) ∧
      closure U_slot ⊆ W_h ∧
      Disjoint (closure U_slot) (closure U_A1 ∪ range D_pos3.disc.core ∪ Z) ∧
      Disjoint (closure U_slot) (T6.baseCarrier \
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.regularInterior)) ∧
      (∀ N : ℕ, Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt
        (dec.r₃ i₁ i₂).surface T6.Φ U_slot (closure U_A1 ∪ range D_pos3.disc.core ∪ Z) N)) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let B := T6.baseCarrier \
    T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.regularInterior)
  have hB_cl : IsClosed B := cdxS1_base_nonReg_closed T6 dec i₁ i₂ hCol_l
  have hSB : Disjoint pkg.slot_r3.closedCarrier B :=
    p1bStep3_uniDual_03D2_slot_disj_base_nonReg pkg.slot_r3
  let Z_tot : Set M := closure U_A1 ∪ range D_pos3.disc.core ∪ Z
  have hZtot_cl : IsClosed Z_tot :=
    (isClosed_closure.union (isCompact_range D_pos3.disc.core.continuous).isClosed).union hZ_cl
  have hSlot_disj_Ztot : Disjoint pkg.slot_r3.closedCarrier Z_tot :=
    (pkg.hSlot_disj_UA1.union_right pkg.hSlot_disj_Dpos3).union_right hSlot_disj_Z
  let O : Set M := W_h \ (Z_tot ∪ B)
  have hO_open : IsOpen O := pkg.env_r3.hU_open.sdiff (hZtot_cl.union hB_cl)
  have hSlot_O : pkg.slot_r3.closedCarrier ⊆ O := fun x hx =>
    ⟨pkg.slot_r3.closedCarrier_sub_U hx, Set.disjoint_left.mp (hSlot_disj_Ztot.union_right hSB) hx⟩
  obtain ⟨U_slot, hU_open, hSlot_U, hU_cpt, hU_cl⟩ :=
    routeB_exists_open_closure_subset pkg.slot_r3.isCompact_closedCarrier hO_open hSlot_O
  have hU_cl_W : closure U_slot ⊆ W_h := hU_cl.trans sdiff_subset
  have hU_disj_Ztot : Disjoint (closure U_slot) Z_tot :=
    Set.disjoint_left.mpr fun _ hx hZ => (hU_cl hx).2 (Or.inl hZ)
  have hU_disj_B : Disjoint (closure U_slot) B :=
    Set.disjoint_left.mpr fun _ hx hB => (hU_cl hx).2 (Or.inr hB)
  exact ⟨U_slot, hU_open, hSlot_U, hU_cpt, hU_cl_W, hU_disj_Ztot, hU_disj_B, fun N =>
    cdxS1_slot_split_in_subroom pkg.slot_r3 hU_open
      (pkg.env_r3.hU_obs.mono_left (subset_closure.trans hU_cl_W))
      hSlot_U hZtot_cl (hU_disj_Ztot.mono_left subset_closure) N⟩

end BuildSlotR3

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p181s3_r3_env_of_subroomTM
#print axioms Poincare4DModern.Core.p181s3_r3_env_of_roomStep5
#print axioms Poincare4DModern.Core.p181s3_r3_shrink_slot_into_guardBall
#print axioms Poincare4DModern.Core.p181s3_r3_build_slots_in_subroom
#print axioms Poincare4DModern.Core.p181s3_r3_build_fieldE_from_subroomTM
#print axioms Poincare4DModern.Core.p181s3_r3_build_fieldE_from_UA2_Vext
#print axioms Poincare4DModern.Core.p181s3_r3_build_fieldE_from_env_avoid
#print axioms Poincare4DModern.Core.p181s3_r3_split_env_for_R2_and_R3
#print axioms Poincare4DModern.Core.p181s3_r3_fieldE_of_splitForR2
#print axioms Poincare4DModern.Core.p181s3_r3_fieldE_of_routeBSplit
#print axioms Poincare4DModern.Core.p181s3_r3_build_fieldE_and_routeBSplit_of_env
#print axioms Poincare4DModern.Core.p181s3_r3_global_fieldE_from_subroomTMs
#print axioms Poincare4DModern.Core.p181s3_r3_piece1Rich_of_graftedBase_and_envs
#print axioms Poincare4DModern.Core.p181s3_r3_slot_subroom_ready
