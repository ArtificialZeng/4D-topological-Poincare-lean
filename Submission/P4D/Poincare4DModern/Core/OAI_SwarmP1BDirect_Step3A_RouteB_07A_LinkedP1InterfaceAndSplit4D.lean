import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_02B_LocalL175AndRaise4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Linked Prop. 18.1 Step 1 Piece-1 Interface & Dual-Room Splitter
(`OAI_SwarmP1BDirect_Step3A_RouteB_07A_LinkedP1InterfaceAndSplit4D`)

Fixes both structural defects of `Close3A_04A3.P1BStep3Step1Piece1V2Data` (zero edits to any
other-lane or frozen file):
1. Replaces the obstructed `hDS_r3` / base-disjoint `U_A2` axiom (disproved by degree theory in
   `CdxS1_03_DualFactoryObstruction4D`) with the real live room-scoped exterior height-3 dual packet
   `env : P1BStep3UniDualHandleEnv (T6₁ k) (dec₁ k) i₁ i₂.1 (U_hdl k i₁ i₂)` produced by
   `UniEng_P181_04A2C2` + `CdxS1_02`.
2. Proves **`routeB_split_handleEnv_to_h3Patch_and_liveSlot`**, splitting ANY single
   `env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_hdl` unconditionally into TWO disjoint packages
   inside `U_hdl`:
   - **Live Height-2 Dual Slot `S_slot : P1BStep3UniDualHandleSlot env`** (localized inside a round
     planar ball `ball S_slot.zCenter r_z_slot ⊂ r₃.regularInterior`, supporting `.shrinkIntoBall`
     and `.split` into `N` balanced `P1BStep3SurfaceDualSpheres` with ZERO degree obstruction!),
   - **Linked Height-3 Exterior Dual & Planar Patch `(U_A1, V_ext, O_F, F_patch, z_patch, F_pos3, D_pos3)`**
     with every linking, transversality, injectivity, and `T6.baseCarrier` localization axiom
     required by `FPlus_06C2` (`fplus_singleHandle_slide_embedded_caps_into_patch`),
     `UniDrv_M2_04C1` (`p1bStep3_uniDrv_patch_disjointCarrier_h4_necks_and_gropes`), and
     `UniDrv_M2_04C2` (`p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar`)!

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

open private p181_F_transv_of_plane p181_subCap_framing_apply p181_norm_zero_s_le_one from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02B1_CollarRestoreAndPushContract4D
open private uniDual_03C2B_isOpen_rem2 uniDual_03C2B_rem2_sub_chart uniDual_03C2B_r3_sub_baseCarrier from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D
open private close3A_exists_precompact_open from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D

/-! ## Section 1 — Base-Rest Decomposition & Per-Handle Splitting Package -/

section SplitHandleEnv

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Compact complement of `r₃.surface.image` inside `T6.baseCarrier` (including `r₃.axisCircles`
via `h₃` attaching circles), disjoint from `r₃.regularInterior`. -/
lemma routeB07A_baseRest_decomp
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (hCol_l : Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁).support)) :
    ∃ K_base_rest : Set M,
      IsCompact K_base_rest ∧
      K_base_rest ⊆ T6.baseCarrier ∧
      T6.baseCarrier ⊆ K_base_rest ∪ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ∧
      Disjoint K_base_rest
        (T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.regularInterior)) := by
  classical
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {q : StandardHandle | (1 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
  let r₁ := dec.r₁
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  have ha₁ : (Tower.attach r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have hT_sub_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
  have hR3_sub_h2 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support :=
    congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ r₃.body.trans (Tower.stage _)
  have hsub_h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
    congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂
  have hR3_W : r₃.surface.image ⊆ T6.W :=
    (hR3_sub_h2.trans (hsub_h2.trans (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁))).trans hT_sub_W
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
  refine ⟨K_base_rest,
    hKcolL_cpt.union ((hSout3_cpt.union hSkids3_cpt).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((union_subset hSout3_sub hSkids3_sub).trans hT_sub_W))),
    union_subset (union_subset subset_union_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inr hz, rfl⟩))
      (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (union_subset hSout3_sub hSkids3_sub hz), rfl⟩),
    ?_, ?_⟩
  · rintro _ (⟨z, hzT | hzL, rfl⟩ | hcol)
    · rw [hT_split3] at hzT
      rcases hzT with (ho | hr) | hk
      · exact Or.inl (Or.inr ⟨z, Or.inl ho, rfl⟩)
      · exact Or.inr ⟨z, hr, rfl⟩
      · exact Or.inl (Or.inr ⟨z, Or.inr hk, rfl⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨z, hzL, rfl⟩))
    · exact Or.inl (Or.inl (Or.inl hcol))
  · have hR3_int_h2 : r₃.surface.interiorImage ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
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
    refine ⟨hCol_l.mono_right (image_mono ((image_mono (by exact fun _ hx => hx.1.1)).trans (hR3_sub_h2.trans hsub_h2))), ?_⟩
    rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨x, hx_reg, rfl⟩, hEq⟩
    have hzx := T6.injective (hT_sub_W (union_subset hSout3_sub hSkids3_sub hz))
      (hR3_W (mem_image_of_mem _ hx_reg.1.1)) hEq.symm
    rcases hz with ho | hk
    · exact disjoint_left.mp hSout3_disj_h2 ho
        (hzx ▸ hR3_int_h2 (r₃.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx_reg.1))
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hk
      have hct : z ∈ (dec.h₃ i₁ i₂ j).attachingBoundary.support :=
        ha₃.contact j ▸ ⟨r₃.body (hzx ▸ mem_image_of_mem _ hx_reg.1.1), hj⟩
      rw [(ha₃.entry j).framedCircle_image_eq, (r₃.outletCircle j).image_eq_range_circle] at hct
      obtain ⟨v, hv⟩ := hct
      have hax : r₃.surface.parametrization x =
          r₃.surface.parametrization (r₃.surface.sites.generatingCircle j.1.1.1 j.1.2 v) := by
        rw [← hzx, ← hv, TowerStage.outletCircle, r₃.surface.circle_outgoingBoundary j.1]; rfl
      have hxx := r₃.surface.embeddingOn_parametrization.injOn hx_reg.1.1
        (r₃.surface.sites.axisCircles_subset_interior (r₃.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)).1 hax
      exact hx_reg.2 (hxx ▸ r₃.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)

/-- Output of splitting a single `P1BStep3UniDualHandleEnv` into:
1. A live height-2 dual slot `S_slot` localized in a planar guard ball `ball S_slot.zCenter r_z_slot`
   (for zero-obstruction Piece 3 clearing via `S_slot.split`), and
2. A linked height-3 exterior dual `(F_pos3, D_pos3)` + embedded planar patch `(F_patch, z_patch)`
   with precompact sub-rooms `(U_A1, V_ext, O_F)` completely disjoint from `S_slot.closedCarrier`
   (for Piece 2 height-4 tubing via `FPlus_06C2` + `UniDrv_M2_04C1/C2`). -/
structure RouteBStep1SplitHandlePkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (U_hdl : Set M)
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_hdl) where
  -- (A) Live height-2 dual slot for Piece 3:
  S_slot : P1BStep3UniDualHandleSlot env
  r_z_slot : ℝ
  hrz_slot_pos : 0 < r_z_slot
  hSlot_ball_sub : closedBall S_slot.zCenter r_z_slot ⊆
    ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)
  hSlot_inter_r3 : range S_slot.D_slot.disc.framing ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
    T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
      ((dec.r₃ i₁ i₂).surface.sites.planeInclusion '' ball S_slot.zCenter r_z_slot))
  -- (B) Disjoint precompact sub-rooms inside `U_hdl` for Piece 2:
  U_A1 : Set M
  V_ext : Set M
  O_F : Set M
  hUA1_open : IsOpen U_A1
  hVext_open : IsOpen V_ext
  hOF_open : IsOpen O_F
  hUA1_cpt : IsCompact (closure U_A1)
  hVext_cpt : IsCompact (closure V_ext)
  hOF_cpt : IsCompact (closure O_F)
  hUA1_cl_sub : closure U_A1 ⊆ U_hdl \ T6.baseCarrier
  hVext_cl_sub : closure V_ext ⊆ U_hdl
  hOF_cl_sub : closure O_F ⊆ U_hdl
  hUA1_disj_OF : Disjoint U_A1 O_F
  hSlot_disj_P2 : Disjoint S_slot.closedCarrier (closure U_A1 ∪ closure V_ext ∪ closure O_F)
  -- (C) Embedded planar patch `(F_patch, z_patch)` on `(dec.r₃ i₁ i₂).surface`:
  b_F : FramedDiskBoundary M OG.obstacleWExt
  F_patch : CInfFramedDisc b_F
  z_patch : ClosedD2 → ℂ
  hF_inj : Function.Injective F_patch.framing
  hF_bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p))
  hF_sub_OF : range F_patch.framing ⊆ O_F
  hF_off_core_disj_r3 : Disjoint (range F_patch.framing \ range F_patch.core)
    (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hF_inter_base : range F_patch.framing ∩ T6.baseCarrier = range F_patch.core
  hz_cont : Continuous z_patch
  hz_inj : Function.Injective z_patch
  hz_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
  hz_props : ∀ x : ClosedD2,
    z_patch x ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2) ∧
    F_patch.core x = T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization
      ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (z_patch x)))
  hF_transv_of_plane : ∀ (α : Euc2 → M) (y x : Euc2) (hx : x ∈ OpenD2),
    α y = discCoreMap4D F_patch x →
    manifoldTransverseSign4D P.orient α
      (fun u => p1bStep2_planeChartMap (dec.r₃ i₁ i₂).surface T6.Φ (euc2ProdToEuc4 (u, 0)))
      y (complexToEuc2CLE_A8 (z_patch ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
    manifoldTransverseSign4D P.orient α (discCoreMap4D F_patch) y x ≠ 0
  -- (D) Linked height-3 exterior dual `(F_pos3, D_pos3)` hitting `F_patch` at `u₀ = 0 ∈ OpenD2`:
  b_pos3 : FramedDiskBoundary M OG.obstacleWExt
  F_pos3 : SmoothModelGrope4D b_pos3 3
  D_pos3 : SmoothCap4D b_pos3
  hFpos3_sub_UA1 : F_pos3.carrier ⊆ U_A1
  hDpos3_sub_Vext : range D_pos3.disc.framing ⊆ V_ext
  hVext_inter_base : closure V_ext ∩ T6.baseCarrier ⊆ range F_patch.core
  hFpos3_inter_D : SmoothModelGrope4D.bodyCarrier F_pos3 ∩ range D_pos3.disc.framing = range b_pos3.map
  hFpos3_open_disj_D : Disjoint (SmoothModelGrope4D.openCapsCarrier F_pos3) (range D_pos3.disc.framing)
  hDpos3_inj : InjOn D_pos3.disc.framing univ
  hHit0 : D_pos3.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
    F_patch.extMap (euc2ProdToEuc4 (0, 0))
  hUniq0 : ∀ x : ClosedD2, D_pos3.disc.core x ∈ range F_patch.core →
    x = ⟨0, mem_closedBall_self zero_le_one⟩
  hTr0 : IsManifoldTransverseAt 4 (discCoreMap4D D_pos3.disc)
    (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 0

omit [SecondCountableTopology M] in
private lemma routeB07A_openCaps_sub_caps {K_obs : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K_obs} (G : SmoothModelGrope4D b d),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _ => image_subset_range _ _
  | _ + 1, _, G => union_subset_union
      (iUnion_mono fun j => routeB07A_openCaps_sub_caps (G.childA j))
      (iUnion_mono fun j => routeB07A_openCaps_sub_caps (G.childB j))

omit [SecondCountableTopology M] in
private lemma routeB07A_openCaps_disj_body {K_obs : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K_obs} (G : SmoothModelGrope4D b d),
      Disjoint (SmoothModelGrope4D.openCapsCarrier G) (SmoothModelGrope4D.bodyCarrier G)
  | 0, _, G => G.open_disj_bdy
  | _ + 1, _, G => Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))

set_option maxHeartbeats 4800000 in
/-- **Master Single-Handle Env Splitter (`routeB_split_handleEnv_to_h3Patch_and_liveSlot`)**:
Splits ANY `env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_hdl` into a live height-2 dual slot
`S_slot` (for Piece 3) AND a completely disjoint linked height-3 exterior dual + embedded planar
patch `(U_A1, V_ext, O_F, F_patch, z_patch, F_pos3, D_pos3)` (for Piece 2)! -/
theorem routeB_split_handleEnv_to_h3Patch_and_liveSlot
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (hCol_l : Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁).support))
    {U_hdl : Set M}
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_hdl) :
    Nonempty (RouteBStep1SplitHandlePkg T6 dec i₁ i₂ U_hdl env) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let TM := env.TM
  let r₃ := dec.r₃ i₁ i₂
  let S3 := r₃.surface
  have hBase_cl : IsClosed T6.baseCarrier := (p1bStep3_t6_baseCarrier_isCompact T6).isClosed
  obtain ⟨K_base_rest, hKbr_cpt, hKbr_sub_base, hBase_sub_union, hKbr_disj_r3Reg⟩ :=
    routeB07A_baseRest_decomp T6 dec i₁ i₂ hCol_l
  -- Step 1: Split `(TM.T_ext, TM.D_ext)` into 2 pairwise full-carrier-disjoint height-2 slots!
  have hDext_inj : Function.Injective TM.D_ext.disc.framing := injOn_univ.mp TM.hDext_injOn
  have hText_UZ : TM.T_ext.carrier ⊆ U_hdl \ T6.baseCarrier := fun y hy => by
    have hc := TM.hText_car_clean hy
    refine ⟨hc.1, fun hB => ?_⟩
    by_cases hr3 : y ∈ T6.Φ '' S3.image
    · exact hc.2 (Or.inr hr3)
    · exact hc.2 (Or.inl (Or.inl (env.hBase_sub ⟨hB, hr3⟩)))
  have hDext_open_disj_Text :
      Disjoint (TM.D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) TM.T_ext.carrier := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hb | hc)
    · exact Set.disjoint_left.mp TM.D_ext.open_disj_bdy ⟨p, hp, rfl⟩ (TM.hText_inter_D ▸ ⟨hb, mem_range_self p⟩)
    · exact Set.disjoint_left.mp TM.hText_caps_disj_D hc (mem_range_self p)
  have hText_open_disj_Dext : Disjoint TM.T_ext.openCapsCarrier (Set.range TM.D_ext.disc.framing) :=
    TM.hText_caps_disj_D.mono_left (routeB07A_openCaps_sub_caps TM.T_ext)
  obtain ⟨α_h, ρ_h, hα_h, hρ_h0, hρ_h32, T_ext2, D_ext2, -, -,
      hT2_UZ, -, hD2_rng, hD2_inj, hD2_fr, -, hD2_open_T2, hT2_open_D2, hT2_pw, -⟩ :=
    p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus (ι := Empty)
      (b_out := Empty.elim)
      P.orient env.hU_open env.hU_obs hBase_cl
      TM.T_ext TM.D_ext hDext_inj hText_UZ hDext_open_disj_Text hText_open_disj_Dext
      (TM.hDext_clean.trans (sdiff_subset.trans inter_subset_right))
      (fun t => Empty.elim t) (fun t => Empty.elim t) (fun t => Empty.elim t)
      (fun t => Empty.elim t) (fun t => Empty.elim t) (fun t => Empty.elim t) 2
  -- Step 2: Package `q = 1` as live height-2 dual slot `S_slot` localized inside a round planar ball!
  let S_slot_raw : P1BStep3UniDualHandleSlot env :=
    { α_slot := α_h 1, ρ_slot := ρ_h, hα_slot := hα_h 1, hρ_slot0 := hρ_h0, hρ_slot32 := hρ_h32
      b_slot := TM.b_ext.subDisc (hα_h 1) hρ_h0 hρ_h32
      T_slot := T_ext2 1, D_slot := D_ext2 1
      hT_UZ := hT2_UZ 1, hD_inj := hD2_inj 1, hD_rng := hD2_rng 1, hD_fr := hD2_fr 1
      hD_open_disj_T := hD2_open_T2 1, hT_open_disj_D := hT2_open_D2 1 }
  have hRem_open : IsOpen (ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2)) :=
    isOpen_ball.inter (uniDual_03C2B_isOpen_rem2 S3.sites)
  obtain ⟨r_z_big, hrzbig0, hrzbig_sub⟩ :=
    Metric.isOpen_iff.mp hRem_open S_slot_raw.zCenter S_slot_raw.zCenter_props.1
  let r_z_slot : ℝ := r_z_big / 2
  have hrz_slot_pos : 0 < r_z_slot := half_pos hrzbig0
  have hSlot_ball_sub_raw : closedBall S_slot_raw.zCenter r_z_slot ⊆
      ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2) :=
    (closedBall_subset_ball (half_lt_self hrzbig0)).trans hrzbig_sub
  obtain ⟨S_slot, hSslot_α, hSslot_sub, hSslot_inter_r3_raw⟩ :=
    S_slot_raw.shrinkIntoBall hrz_slot_pos hSlot_ball_sub_raw
  have hSslot_zEq : S_slot.zCenter = S_slot_raw.zCenter := by
    simp only [P1BStep3UniDualHandleSlot.zCenter, hSslot_α]
  have hSlot_ball_sub : closedBall S_slot.zCenter r_z_slot ⊆
      ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2) := hSslot_zEq ▸ hSlot_ball_sub_raw
  have hSlot_inter_r3 : range S_slot.D_slot.disc.framing ∩ T6.Φ '' S3.image ⊆
      T6.Φ '' (S3.parametrization '' (S3.sites.planeInclusion '' ball S_slot.zCenter r_z_slot)) :=
    hSslot_zEq ▸ hSslot_inter_r3_raw
  have hSslot_disj_0 : Disjoint S_slot.closedCarrier
      ((T_ext2 0).carrier ∪ Set.range (D_ext2 0).disc.framing) :=
    (hT2_pw (show (1 : Fin 2) ≠ 0 by decide)).mono_left hSslot_sub
  -- Step 3: Build embedded planar patch `(F_patch, z_patch)` centered at `u_c` for `q = 0`!
  have hs0_le : |Real.sin (α_h 0)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_h 0)).trans (by norm_num)
  let u_c : Euc2 := extMeridHitPt TM.ε_ext TM.Λ_c TM.ρ_ext (Real.sin (α_h 0))
  have huc_hit := TM.hDext_hits (Real.sin (α_h 0)) hs0_le
  have hD0_core_eq : ∀ w : ClosedD2, (D_ext2 0).disc.core w =
      TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, Real.sin (α_h 0)],
        mem_closedBall_zero_iff.mpr (p181_norm_zero_s_le_one hs0_le)⟩) := fun w => by
    change (D_ext2 0).disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hD2_fr 0, p181_subCap_framing_apply TM.D_ext (hα_h 0) hρ_h0 hρ_h32]
    congr 1; exact Prod.ext rfl (Subtype.ext (by ext i; fin_cases i <;> simp))
  have hD0_hit0 : (D_ext2 0).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
      TM.S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) := by
    rw [hD0_core_eq]; exact huc_hit.2.2.1
  let K_avoid_patch : Set M := S_slot.closedCarrier ∪ (T_ext2 0).carrier ∪ K_base_rest
  have hT0_cpt : IsCompact (T_ext2 0).carrier :=
    (SmoothModelGrope4D.isCompact_bodyCarrier (T_ext2 0)).union
      (SmoothModelGrope4D.isCompact_capsCarrier (T_ext2 0))
  have hKavP_cl : IsClosed K_avoid_patch :=
    (S_slot.isCompact_closedCarrier.isClosed.union hT0_cpt.isClosed).union hKbr_cpt.isClosed
  have huc_mem_r3Reg : TM.S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) ∈
      T6.Φ '' (S3.parametrization '' S3.sites.regularInterior) := by
    have hcol := TM.hSB_collar_r3 u_c (by linarith [huc_hit.1, TM.hδB'4]) huc_hit.2.1.le
    rw [hcol.2.2]
    have hz_mem := hcol.2.1 huc_hit.2.1
    have hsrc := uniDual_03C2B_rem2_sub_chart S3.sites hz_mem.2
    exact ⟨_, ⟨_, (S3.sites.planeInclusion_regularInterior hsrc).mpr (mem_ball_zero_iff.mp hz_mem.1), rfl⟩, rfl⟩
  have huc_in_U : TM.S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) ∈ U_hdl \ K_avoid_patch := by
    have hD0_mem : TM.S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) ∈ Set.range (D_ext2 0).disc.framing :=
      hD0_hit0 ▸ (D_ext2 0).disc.range_core_subset (mem_range_self _)
    refine ⟨(TM.hDext_clean (hD2_rng 0 hD0_mem)).1.2, ?_⟩
    rintro ((hS | hT0) | hKbr)
    · exact Set.disjoint_left.mp hSslot_disj_0 hS (Or.inr hD0_mem)
    · have hbase : TM.S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) ∈ T6.baseCarrier :=
        uniDual_03C2B_r3_sub_baseCarrier T6 dec i₁ i₂
          (by rcases huc_mem_r3Reg with ⟨_, ⟨x, hx, rfl⟩, hEq⟩; rw [← hEq]; exact ⟨_, ⟨x, hx.1.1, rfl⟩, rfl⟩)
      exact (hT2_UZ 0 hT0).2 hbase
    · exact Set.disjoint_left.mp hKbr_disj_r3Reg hKbr huc_mem_r3Reg
  have hAnn_open : IsOpen {u : Euc2 | 1 - TM.δ_B' < ‖u‖ ∧ ‖u‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAnn_dom : ∀ u : Euc2, 1 - TM.δ_B' < ‖u‖ → ‖u‖ < 1 → euc2ProdToEuc4 (u, 0) ∈ TM.S_B.baseOpenDom := by
    intro u hlo hhi
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hhi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact TM.S_B.base_subset_dom ⟨p_u, fun l => by
      by_contra hlt; push Not at hlt
      have := punctureBall_norm_lt_quarter TM.S_B.genus_pos l hlt.le
      linarith [TM.hδB8, TM.hδB'4], rfl⟩
  let U_patch_dom : Set Euc2 :=
    {u : Euc2 | 1 - TM.δ_B' < ‖u‖ ∧ ‖u‖ < 1} ∩
      (fun u : Euc2 => TM.S_B.baseMap (euc2ProdToEuc4 (u, 0))) ⁻¹' (U_hdl \ K_avoid_patch)
  have hUpatch_o : IsOpen U_patch_dom := by
    have hcont : ContinuousOn (fun u : Euc2 => TM.S_B.baseMap (euc2ProdToEuc4 (u, 0)))
        {u : Euc2 | 1 - TM.δ_B' < ‖u‖ ∧ ‖u‖ < 1} :=
      TM.S_B.contMDiffOn_baseMap.continuousOn.comp
        (contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun u hu => hAnn_dom u hu.1 hu.2)
    exact hcont.isOpen_inter_preimage hAnn_open (env.hU_open.sdiff hKavP_cl)
  obtain ⟨r_open, hropen0, hropen_sub⟩ :=
    Metric.isOpen_iff.mp hUpatch_o u_c ⟨⟨huc_hit.1, huc_hit.2.1⟩, huc_in_U⟩
  let r_c : ℝ := r_open / 3
  have hrc0 : 0 < r_c := by dsimp [r_c]; positivity
  have hBall_sub : closedBall u_c (2 * r_c) ⊆ U_patch_dom :=
    (closedBall_subset_ball (by dsimp [r_c]; linarith)).trans hropen_sub
  have hBall_lo : ∀ u ∈ closedBall u_c (2 * r_c), 1 / 2 < ‖u‖ := fun u hu => by
    have := (hBall_sub hu).1.1; linarith [TM.hδB8, TM.hδB'4]
  have hBall_hi : ∀ u ∈ closedBall u_c (2 * r_c), ‖u‖ < 1 := fun u hu => (hBall_sub hu).1.2
  obtain ⟨b_F, F_patch, τ_F, hτF0, hτF4, hF_inj, hF_bij, hF_rng_sub, hF_fr, hF_cm, hF_core⟩ :=
    p1bStep3_sub1E_build_flatPatch_on_collar TM.S_B hrc0 hBall_lo hBall_hi
      U_hdl env.hU_open env.hU_obs K_avoid_patch hKavP_cl (fun u hu => (hBall_sub hu).2)
  let zOf : Euc2 → ℂ := fun u =>
    if hu : ‖u‖ = 0 then 0 else
    let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
    (1 - TM.ρ_tor * (1 + TM.Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle TM.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
  let z_patch : ClosedD2 → ℂ := fun x => zOf (u_c + r_c • x.1)
  have hu_in_ball : ∀ x : ClosedD2, u_c + r_c • x.1 ∈ closedBall u_c (2 * r_c) := fun x => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
    nlinarith only [mem_closedBall_zero_iff.mp x.2, hrc0]
  have hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = T6.Φ (S3.parametrization (S3.sites.planeInclusion (z_patch x))) := fun x => by
    obtain ⟨hu_lo, hu_hi⟩ := (hBall_sub (hu_in_ball x)).1
    have hu_ne : ‖u_c + r_c • x.1‖ ≠ 0 := by linarith [TM.hδB8, TM.hδB'4]
    have hcol := TM.hSB_collar_r3 (u_c + r_c • x.1) (by linarith [TM.hδB'4]) hu_hi.le
    have hzp_eq : z_patch x = (1 - TM.ρ_tor * (1 + TM.Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle TM.lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [TM.hδB8, TM.hδB'4]),
              inv_mul_cancel₀ hu_ne])⟩)).val := by
      dsimp only [z_patch, zOf]; rw [dite_eq_right hu_ne]
    rw [hzp_eq, hF_core x]
    exact ⟨hcol.2.1 hu_hi, hcol.2.2⟩
  have hz_cont : Continuous z_patch := by
    have hsub_ne : ∀ x : ClosedD2, ‖u_c + r_c • x.1‖ ≠ 0 := fun x => by linarith [hBall_lo _ (hu_in_ball x)]
    have haff : Continuous (fun x : ClosedD2 => u_c + r_c • x.1) :=
      continuous_const.add (continuous_subtype_val.const_smul r_c)
    have hdir_c : Continuous (fun x : ClosedD2 =>
        (⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
            inv_mul_cancel₀ (hsub_ne x)])⟩ : BoundaryS1)) :=
      ((haff.norm.inv₀ hsub_ne).smul haff).subtype_mk _
    have hEq : z_patch = fun x : ClosedD2 =>
        (1 - TM.ρ_tor * (1 + TM.Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle TM.lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
              inv_mul_cancel₀ (hsub_ne x)])⟩)).val := by
      funext x; dsimp only [z_patch, zOf]; rw [dite_eq_right (hsub_ne x)]
    rw [hEq]
    exact (continuous_const.sub (continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_const.sub haff.norm))))).smul
      (continuous_subtype_val.comp ((uniDual_pinchBridgeCircle_continuous TM.hlam0 TM.hlam1.le).comp
        (unitCircleEquivBoundaryS1_A9.symm.continuous.comp hdir_c)))
  have hz_inj : Function.Injective z_patch := fun x₁ x₂ hEq => by
    have h1 : F_patch.core x₁ = F_patch.core x₂ := by rw [(hz_props x₁).2, (hz_props x₂).2, hEq]
    exact (Prod.mk.inj (hF_inj h1)).1
  have hz_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
    have hEq : z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} = zOf '' ball u_c r_c := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨u_c + r_c • x.1, by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
          nlinarith only [mem_ball_zero_iff.mp hx, hrc0], rfl⟩
      · rintro ⟨u, hu, rfl⟩
        let x : Euc2 := r_c⁻¹ • (u - u_c)
        have hx1 : ‖x‖ < 1 := by
          dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrc0.le)]
          rw [inv_mul_lt_iff₀ hrc0, mul_one]; exact mem_ball.mp hu
        refine ⟨⟨x, mem_closedBall_zero_iff.mpr hx1.le⟩, mem_ball_zero_iff.mpr hx1, ?_⟩
        dsimp only [z_patch, x]; rw [smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul, add_sub_cancel]
    rw [hEq]
    exact TM.huInv_open (ball u_c r_c) isOpen_ball fun u hu => by
      have hm : u ∈ closedBall u_c (2 * r_c) := by
        rw [mem_closedBall]; exact (mem_ball.mp hu).le.trans (by linarith)
      exact ⟨by linarith [(hBall_sub hm).1.1, TM.hδB'4], (hBall_sub hm).1.2⟩
  have hF_off_core_disj_r3 : Disjoint (range F_patch.framing \ range F_patch.core) (T6.Φ '' S3.image) := by
    rw [Set.disjoint_left]; rintro y ⟨⟨p, rfl⟩, hncore⟩ hr3
    have hp2_ne : p.2.1 ≠ 0 := fun h0 => hncore ⟨p.1, by
      change F_patch.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = F_patch.framing p
      congr 1; exact Prod.ext rfl (Subtype.ext h0.symm)⟩
    rw [hF_fr p] at hr3
    have hup_bd := (hBall_sub (hu_in_ball p.1)).1
    have hvp_le : ‖τ_F • p.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hτF0.le]
      nlinarith only [mem_closedBall_zero_iff.mp p.2.2, hτF0, hτF4]
    exact TM.hOff_core (u_c + r_c • p.1.1) (τ_F • p.2.1) hup_bd.1 hup_bd.2 hvp_le (smul_ne_zero hτF0.ne' hp2_ne) hr3
  have hF_core_sub_r3 : range F_patch.core ⊆ T6.Φ '' S3.image := by
    rintro _ ⟨x, rfl⟩
    rw [(hz_props x).2]
    have hz := (hz_props x).1
    have hsrc := uniDual_03C2B_rem2_sub_chart S3.sites hz.2
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((S3.sites.planeInclusion_mem_surface_iff hsrc).mpr (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
  have hF_inter_base : range F_patch.framing ∩ T6.baseCarrier = range F_patch.core := by
    apply Subset.antisymm
    · rintro y ⟨hyF, hyB⟩
      by_contra hncore
      rcases hBase_sub_union hyB with hKbr | hr3
      · exact (hF_rng_sub hyF).2 (Or.inr hKbr)
      · exact Set.disjoint_left.mp hF_off_core_disj_r3 ⟨hyF, hncore⟩ hr3
    · exact subset_inter F_patch.range_core_subset
        (hF_core_sub_r3.trans (uniDual_03C2B_r3_sub_baseCarrier T6 dec i₁ i₂))
  -- Step 4: Shrink `(T_ext2 0, D_ext2 0)` off `K_base_rest ∪ K_r3_out` so `D_pos3` meets `T6.baseCarrier` ONLY in `F_patch.core '' OpenD2`!
  let U_zOpen : Set ℂ := z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  have hUz_src : U_zOpen ⊆ S3.sites.planeChartSource := by
    rintro _ ⟨x, -, rfl⟩; exact uniDual_03C2B_rem2_sub_chart S3.sites (hz_props x).1.2
  have hPlUz_open : IsOpen (S3.sites.planeInclusion '' U_zOpen) :=
    (S3.sites.diffeoOn_planeInclusion.mono hUz_src).image hz_open_img
  let K_r3_out : Set M := T6.Φ '' (S3.parametrization '' (S3.sites.surface \ S3.sites.planeInclusion '' U_zOpen))
  have hKr3out_cpt : IsCompact K_r3_out :=
    ((S3.sites.isCompact_surface.diff hPlUz_open).image_of_continuousOn
      (S3.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono sdiff_subset).trans env.hr₃_W))
  have hD0_core_V : range (D_ext2 0).disc.core ⊆ (K_base_rest ∪ K_r3_out)ᶜ := by
    rintro _ ⟨w, rfl⟩ (hKbr | hKr3)
    · by_cases hr3 : (D_ext2 0).disc.core w ∈ T6.Φ '' S3.image
      · have hSB := TM.hDext_r3_to_SB _ (hD2_rng 0 ((D_ext2 0).disc.range_core_subset (mem_range_self w))) hr3
        have hHit := huc_hit.2.2.2.1 w _ hSB (hD0_core_eq w).symm
        exact Set.disjoint_left.mp hKbr_disj_r3Reg hKbr (hHit.2 ▸ huc_mem_r3Reg)
      · exact (TM.hDext_clean (hD2_rng 0 ((D_ext2 0).disc.range_core_subset (mem_range_self w)))).2
          (Or.inl (env.hBase_sub ⟨hKbr_sub_base hKbr, hr3⟩))
    · rcases hKr3 with ⟨_, ⟨a, ⟨ha_s, ha_n⟩, rfl⟩, hEq⟩
      have hr3 : (D_ext2 0).disc.core w ∈ T6.Φ '' S3.image :=
        hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ ha_s)
      have hSB := TM.hDext_r3_to_SB _ (hD2_rng 0 ((D_ext2 0).disc.range_core_subset (mem_range_self w))) hr3
      have hHit := huc_hit.2.2.2.1 w _ hSB (hD0_core_eq w).symm
      let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      have hz0_eq : T6.Φ (S3.parametrization (S3.sites.planeInclusion (z_patch z0))) =
          TM.S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) := by
        rw [← (hz_props z0).2, hF_core z0]; simp only [z0, smul_zero, add_zero]
      have hz0_s : S3.sites.planeInclusion (z_patch z0) ∈ S3.sites.surface :=
        (S3.sites.planeInclusion_mem_surface_iff (uniDual_03C2B_rem2_sub_chart S3.sites (hz_props z0).1.2)).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hz_props z0).1.1).le)
      have ha_eq := S3.embeddingOn_parametrization.injOn ha_s hz0_s
        (T6.injective (env.hr₃_W (mem_image_of_mem _ ha_s)) (env.hr₃_W (mem_image_of_mem _ hz0_s))
          (hEq.trans (hHit.2.trans hz0_eq.symm)))
      have hz0_open : (z0 : Euc2) ∈ OpenD2 := by
        change (0 : Euc2) ∈ Metric.ball (0 : Euc2) 1
        exact Metric.mem_ball_self zero_lt_one
      exact ha_n ⟨z_patch z0, ⟨z0, hz0_open, rfl⟩, ha_eq.symm⟩
  obtain ⟨ρ', hρ'0, hρ'32, b_pos3, T_pos2, D_pos3, -, -, -, hTp2_open, hTp2_car,
      hDp3_rngV, hDp3_open, hDp3_inj, hDp3_fr⟩ :=
    p1bStep3_p181_slot_shrink_into_open TM.D_ext (hα_h 0) hρ_h0 hρ_h32 (T_ext2 0) (D_ext2 0)
      (hD2_inj 0) (hD2_fr 0) (hKbr_cpt.union hKr3out_cpt).isClosed.isOpen_compl hD0_core_V zero_lt_one
  have hDp3_sub_D0 : range D_pos3.disc.framing ⊆ range (D_ext2 0).disc.framing :=
    hDp3_rngV.trans inter_subset_left
  have hDp3_core_eq : ∀ w : ClosedD2, D_pos3.disc.core w =
      TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, Real.sin (α_h 0)],
        mem_closedBall_zero_iff.mpr (p181_norm_zero_s_le_one hs0_le)⟩) := fun w => by
    change D_pos3.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hDp3_fr, p181_subCap_framing_apply TM.D_ext (hα_h 0) (mul_pos hρ_h0 hρ'0)
      (by nlinarith only [hρ_h0, hρ_h32, hρ'0, hρ'32])]
    congr 1; exact Prod.ext rfl (Subtype.ext (by ext i; fin_cases i <;> simp))
  -- Step 5: Carve precompact open sub-rooms `U_A1`, `O_F`, `V_ext` inside `U_hdl`!
  have hTp2_cpt : IsCompact T_pos2.carrier :=
    (SmoothModelGrope4D.isCompact_bodyCarrier T_pos2).union (SmoothModelGrope4D.isCompact_capsCarrier T_pos2)
  have hF_cpt : IsCompact (range F_patch.framing) := isCompact_range F_patch.framing.continuous
  have hDp3_cpt : IsCompact (range D_pos3.disc.framing) := isCompact_range D_pos3.disc.framing.continuous
  have hTp2_in_U : T_pos2.carrier ⊆ U_hdl \ (T6.baseCarrier ∪ S_slot.closedCarrier ∪ range F_patch.framing) := by
    intro y hy
    have hy0 := hTp2_car hy
    refine ⟨(hT2_UZ 0 hy0).1, ?_⟩
    rintro ((hB | hS) | hF)
    · exact (hT2_UZ 0 hy0).2 hB
    · exact Set.disjoint_left.mp hSslot_disj_0 hS (Or.inl hy0)
    · exact (hF_rng_sub hF).2 (Or.inl (Or.inr hy0))
  obtain ⟨U_A1, hUA1_open, hTp2_UA1, hUA1_cpt, hUA1_cl_sub_all⟩ :=
    close3A_exists_precompact_open hTp2_cpt
      (env.hU_open.sdiff ((hBase_cl.union S_slot.isCompact_closedCarrier.isClosed).union hF_cpt.isClosed))
      hTp2_in_U
  have hF_in_U : range F_patch.framing ⊆ U_hdl \ (S_slot.closedCarrier ∪ closure U_A1 ∪ K_base_rest) := by
    intro y hy
    refine ⟨(hF_rng_sub hy).1, ?_⟩
    rintro ((hS | hU1) | hKbr)
    · exact (hF_rng_sub hy).2 (Or.inl (Or.inl hS))
    · exact (hUA1_cl_sub_all hU1).2 (Or.inr hy)
    · exact (hF_rng_sub hy).2 (Or.inr hKbr)
  obtain ⟨O_F, hOF_open, hF_sub_OF, hOF_cpt, hOF_cl_sub_all⟩ :=
    close3A_exists_precompact_open hF_cpt
      (env.hU_open.sdiff ((S_slot.isCompact_closedCarrier.isClosed.union isClosed_closure).union hKbr_cpt.isClosed))
      hF_in_U
  have hDp3_in_U : range D_pos3.disc.framing ⊆ U_hdl \ (S_slot.closedCarrier ∪ K_base_rest ∪ K_r3_out) := by
    intro y hy
    have hyV := hDp3_rngV hy
    refine ⟨(TM.hDext_clean (hD2_rng 0 hyV.1)).1.2, ?_⟩
    rintro ((hS | hKbr) | hKr3)
    · exact Set.disjoint_left.mp hSslot_disj_0 hS (Or.inr hyV.1)
    · exact hyV.2 (Or.inl hKbr)
    · exact hyV.2 (Or.inr hKr3)
  obtain ⟨V_ext, hVext_open, hDp3_Vext, hVext_cpt, hVext_cl_sub_all⟩ :=
    close3A_exists_precompact_open hDp3_cpt
      (env.hU_open.sdiff ((S_slot.isCompact_closedCarrier.isClosed.union hKbr_cpt.isClosed).union hKr3out_cpt.isClosed))
      hDp3_in_U
  have hVext_inter_base : closure V_ext ∩ T6.baseCarrier ⊆ range F_patch.core := by
    rintro y ⟨hyV, hyB⟩
    have hV := hVext_cl_sub_all hyV
    rcases hBase_sub_union hyB with hKbr | hr3
    · exact (hV.2 (Or.inl (Or.inr hKbr))).elim
    · rcases hr3 with ⟨_, ⟨a, ha_s, rfl⟩, rfl⟩
      by_contra hnotF
      have ha_in : a ∈ S3.sites.planeInclusion '' U_zOpen := by
        by_contra hna
        exact hV.2 (Or.inr ⟨_, ⟨a, ⟨ha_s, hna⟩, rfl⟩, rfl⟩)
      rcases ha_in with ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact hnotF ⟨x, (hz_props x).2⟩
  -- Step 6: Raise `T_pos2` from height `2 → 3` strictly inside `U_A1 \ range D_pos3.disc.framing`!
  have hTp2_sdiff : T_pos2.carrier \ range b_pos3.map ⊆ U_A1 \ range D_pos3.disc.framing := by
    rintro y ⟨hyT, hynb⟩
    refine ⟨hTp2_UA1 hyT, ?_⟩
    rintro ⟨p, rfl⟩
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp ((hD2_open_T2 0).mono hDp3_open hTp2_car) ⟨p, hp, rfl⟩ hyT
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      exact hynb ⟨pa, (D_pos3.disc.agrees_boundary pa).symm⟩
  obtain ⟨F_pos3, hFpos3_sdiff⟩ :=
    p1bStep3_uniEng_raise_height2_to_height3_local P.orient T_pos2 (U_A1 \ range D_pos3.disc.framing)
      (hUA1_open.sdiff hDp3_cpt.isClosed)
      (env.hU_obs.mono_left (sdiff_subset.trans (subset_closure.trans (hUA1_cl_sub_all.trans sdiff_subset))))
      hTp2_sdiff
  have hbpos3_sub_UA1 : range b_pos3.map ⊆ U_A1 :=
    (SmoothModelGrope4D.bdry_subset_bodyCarrier T_pos2).trans (subset_union_left.trans hTp2_UA1)
  have hFpos3_sub_UA1 : F_pos3.carrier ⊆ U_A1 := fun y hy => by
    by_cases hb : y ∈ range b_pos3.map
    · exact hbpos3_sub_UA1 hb
    · exact (hFpos3_sdiff ⟨hy, hb⟩).1
  have hFpos3_inter_D : SmoothModelGrope4D.bodyCarrier F_pos3 ∩ range D_pos3.disc.framing = range b_pos3.map := by
    apply Subset.antisymm
    · intro y ⟨hyB, hyD⟩
      by_contra hnb
      exact (hFpos3_sdiff ⟨Or.inl hyB, hnb⟩).2 hyD
    · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier F_pos3)
        (fun _ ⟨pa, hpa⟩ => hpa ▸ ⟨pa.1, D_pos3.disc.agrees_boundary pa⟩)
  have hFpos3_open_disj_D : Disjoint (SmoothModelGrope4D.openCapsCarrier F_pos3) (range D_pos3.disc.framing) := by
    rw [Set.disjoint_left]; intro y hyO hyD
    have hnb : y ∉ range b_pos3.map := fun hb =>
      Set.disjoint_left.mp (routeB07A_openCaps_disj_body F_pos3) hyO
        (SmoothModelGrope4D.bdry_subset_bodyCarrier F_pos3 hb)
    exact (hFpos3_sdiff ⟨Or.inr (routeB07A_openCaps_sub_caps F_pos3 hyO), hnb⟩).2 hyD
  -- Step 7: Hit equality, uniqueness, and 4D transversality at `u₀ = 0`!
  have hHit0_core : D_pos3.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
      F_patch.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
    rw [hDp3_core_eq, huc_hit.2.2.1, hF_core ⟨0, mem_closedBall_self zero_le_one⟩]
    simp only [smul_zero, add_zero]; rfl
  have hHit0 : D_pos3.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
      F_patch.extMap (euc2ProdToEuc4 (0, 0)) :=
    hHit0_core.trans (F_patch.extMap_eq (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  have hUniq0 : ∀ x : ClosedD2, D_pos3.disc.core x ∈ range F_patch.core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩ := by
    rintro x ⟨u, huEq⟩
    have hFu_core : F_patch.core u ∈ TM.S_B.toThickened.coreSurface := by
      rw [hF_core u, TM.S_B.coreSurface_eq]; left
      have hb := (hBall_sub (hu_in_ball u)).1
      let p_u : StandardHandle := (⟨u_c + r_c • u.1, mem_closedBall_zero_iff.mpr hb.2.le⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)
      exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨fun l => by
        by_contra hlt; push Not at hlt
        have hq := punctureBall_norm_lt_quarter TM.S_B.genus_pos l hlt.le
        change ‖u_c + r_c • u.1‖ < 1 / 4 at hq
        linarith [hb.1, TM.hδB8, TM.hδB'4], rfl⟩, rfl⟩, rfl⟩
    rw [hDp3_core_eq x] at huEq
    exact (huc_hit.2.2.2.1 x (F_patch.core u) hFu_core huEq.symm).1
  have hTr0 : IsManifoldTransverseAt 4 (discCoreMap4D D_pos3.disc)
      (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 0 := by
    intro _
    have htr := huc_hit.2.2.2.2
    have hHit_eq_M : TM.S₂'.torusMap TM.j' (extLinkingAnnulus4D TM.ε_ext TM.α_ext TM.ρ_ext
        (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, Real.sin (α_h 0)])))) =
        TM.S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) := by
      have hf := TM.hDext_formula (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨WithLp.toLp 2 ![0, Real.sin (α_h 0)], mem_closedBall_zero_iff.mpr (p181_norm_zero_s_le_one hs0_le)⟩)
      dsimp only [handleToEuc4] at hf
      rw [← hf]; exact huc_hit.2.2.1
    have hspan := htr hHit_eq_M
    have hEvM : discCoreMap4D D_pos3.disc =ᶠ[𝓝 (0 : Euc2)]
        fun x : Euc2 => TM.S₂'.torusMap TM.j' (extLinkingAnnulus4D TM.ε_ext TM.α_ext TM.ρ_ext
          (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, Real.sin (α_h 0)])))) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with x hx
      let xC : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
      rw [discCoreMap4D_eq_core D_pos3.disc xC, hDp3_core_eq xC, TM.hDext_formula]; rfl
    let g_aff : Euc2 → Euc2 := fun u => u_c + r_c • u
    have hEvF : (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 (0 : Euc2)]
        (fun u => TM.S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∘ g_aff := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (by rw [norm_zero]; norm_num : ‖(0 : Euc2)‖ < 6 / 5)] with u hu
      exact hF_cm u hu
    have hpt_eq : discCoreMap4D D_pos3.disc 0 =
        TM.S₂'.torusMap TM.j' (extLinkingAnnulus4D TM.ε_ext TM.α_ext TM.ρ_ext
          (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, Real.sin (α_h 0)])))) :=
      hEvM.self_of_nhds
    have hF_fd : LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D D_pos3.disc 0) ∘
          fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0).toLinearMap =
        LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D D_pos3.disc 0) ∘
          fun u => TM.S_B.baseMap (euc2ProdToEuc4 (u, 0))) u_c).toLinearMap := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (discCoreMap4D D_pos3.disc 0))
          (TM.S_B.baseMap (euc2ProdToEuc4 (u_c, 0))) := by
        rw [← hHit_eq_M, ← hpt_eq]
        exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      have hSB_dom : euc2ProdToEuc4 (u_c, 0) ∈ TM.S_B.baseOpenDom := hAnn_dom u_c huc_hit.1 huc_hit.2.1
      have hSB_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
          (fun u => TM.S_B.baseMap (euc2ProdToEuc4 (u, 0))) u_c := by
        change ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (TM.S_B.baseMap ∘ fun u => euc2ProdToEuc4 (u, 0)) u_c
        exact (TM.S_B.contMDiffOn_baseMap.contMDiffAt (TM.S_B.isOpen_baseOpenDom.mem_nhds hSB_dom)).comp u_c
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have hdiff_SB : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_pos3.disc 0) ∘
          fun u => TM.S_B.baseMap (euc2ProdToEuc4 (u, 0))) u_c :=
        (contMDiffAt_iff_contDiffAt.mp (hch.comp u_c hSB_at)).differentiableAt (by simp)
      have hg_der : HasFDerivAt g_aff (r_c • ContinuousLinearMap.id ℝ Euc2) 0 := by
        have h1 : HasFDerivAt (fun u : Euc2 => u_c + r_c • u) (0 + r_c • ContinuousLinearMap.id ℝ Euc2) 0 :=
          (hasFDerivAt_const u_c 0).add ((hasFDerivAt_id 0).const_smul r_c)
        simpa only [zero_add] using h1
      have hg0 : g_aff 0 = u_c := by simp [g_aff]
      have hcomp_eq : (chartAt Euc4 (discCoreMap4D D_pos3.disc 0) ∘
            fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 (0 : Euc2)]
          (chartAt Euc4 (discCoreMap4D D_pos3.disc 0) ∘ fun u => TM.S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∘ g_aff :=
        hEvF.fun_comp _
      rw [hcomp_eq.fderiv_eq, fderiv_comp 0 (by rw [hg0]; exact hdiff_SB) hg_der.differentiableAt,
        hg_der.fderiv, hg0]
      ext v; constructor
      · rintro ⟨w, rfl⟩; exact ⟨r_c • w, rfl⟩
      · rintro ⟨w, rfl⟩
        refine ⟨r_c⁻¹ • w, ?_⟩
        change (fderiv ℝ (chartAt Euc4 (discCoreMap4D D_pos3.disc 0) ∘
          fun u => TM.S_B.baseMap (euc2ProdToEuc4 (u, 0))) u_c)
          ((r_c • ContinuousLinearMap.id ℝ Euc2) (r_c⁻¹ • w)) = _
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul]
        rfl
    have hM_fd : fderiv ℝ (chartAt Euc4 (discCoreMap4D D_pos3.disc 0) ∘ discCoreMap4D D_pos3.disc) 0 =
        fderiv ℝ (chartAt Euc4 (discCoreMap4D D_pos3.disc 0) ∘ fun x => TM.S₂'.torusMap TM.j'
          (extLinkingAnnulus4D TM.ε_ext TM.α_ext TM.ρ_ext (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, Real.sin (α_h 0)]))))) 0 :=
      (hEvM.fun_comp _).fderiv_eq
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D D_pos3.disc 0) ∘ discCoreMap4D D_pos3.disc) 0).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D D_pos3.disc 0) ∘
          fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0).toLinearMap = ⊤
    rw [hF_fd, hM_fd, hpt_eq]
    exact hspan
  refine ⟨{
    S_slot := S_slot
    r_z_slot := r_z_slot
    hrz_slot_pos := hrz_slot_pos
    hSlot_ball_sub := hSlot_ball_sub
    hSlot_inter_r3 := hSlot_inter_r3
    U_A1 := U_A1
    V_ext := V_ext
    O_F := O_F
    hUA1_open := hUA1_open
    hVext_open := hVext_open
    hOF_open := hOF_open
    hUA1_cpt := hUA1_cpt
    hVext_cpt := hVext_cpt
    hOF_cpt := hOF_cpt
    hUA1_cl_sub := fun y hy => ⟨(hUA1_cl_sub_all hy).1, fun hB => (hUA1_cl_sub_all hy).2 (Or.inl (Or.inl hB))⟩
    hVext_cl_sub := hVext_cl_sub_all.trans sdiff_subset
    hOF_cl_sub := hOF_cl_sub_all.trans sdiff_subset
    hUA1_disj_OF := Set.disjoint_left.mpr fun _ h1 h2 => (hOF_cl_sub_all (subset_closure h2)).2 (Or.inl (Or.inr (subset_closure h1)))
    hSlot_disj_P2 := Set.disjoint_left.mpr fun _ hS hP2 => by
      rcases hP2 with (h1 | h2) | h3
      · exact (hUA1_cl_sub_all h1).2 (Or.inl (Or.inr hS))
      · exact (hVext_cl_sub_all h2).2 (Or.inl (Or.inl hS))
      · exact (hOF_cl_sub_all h3).2 (Or.inl (Or.inl hS))
    b_F := b_F
    F_patch := F_patch
    z_patch := z_patch
    hF_inj := hF_inj
    hF_bij := hF_bij
    hF_sub_OF := hF_sub_OF
    hF_off_core_disj_r3 := hF_off_core_disj_r3
    hF_inter_base := hF_inter_base
    hz_cont := hz_cont
    hz_inj := hz_inj
    hz_open_img := hz_open_img
    hz_props := hz_props
    hF_transv_of_plane := p181_F_transv_of_plane P.orient F_patch hF_bij S3
      T6.openW T6.smooth T6.injective T6.regular env.hr₃_W z_patch hz_cont hz_props
    b_pos3 := b_pos3
    F_pos3 := F_pos3
    D_pos3 := D_pos3
    hFpos3_sub_UA1 := hFpos3_sub_UA1
    hDpos3_sub_Vext := hDp3_Vext
    hVext_inter_base := hVext_inter_base
    hFpos3_inter_D := hFpos3_inter_D
    hFpos3_open_disj_D := hFpos3_open_disj_D
    hDpos3_inj := hDp3_inj.injOn
    hHit0 := hHit0
    hUniq0 := hUniq0
    hTr0 := hTr0 }⟩

end SplitHandleEnv

/-! ## Section 2 — Zero-Obstruction Linked Piece-1 Global Interface (`RouteBStep1LinkedP1Data`) -/

section LinkedP1Interface

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Zero-Obstruction Linked Piece-1 Data (`RouteBStep1LinkedP1Data`)**:
Exact output of `CdxS1_02.cdxS1_graft_base` + `UniEng_P181_04A2C2.p1bStep3_uniEng_resolve_single_handle`
across all `k : OG.κ` and all `(+)`-side Stage-2 handles `(k, i₁, i₂⁺)`.

Unlike `Close3A_04A3.P1BStep3Step1Piece1V2Data`, each handle supplies a genuine live
`P1BStep3UniDualHandleEnv` inside a precompact handle room `U_hdl k i₁ i₂ ⊆ H5.U k`
(allowed to meet `r₃.regularInterior` at the meridian hit, hence completely free of the
`CdxS1_03` degree obstruction, AND carrying full linking geometry for Piece 2!). -/
structure RouteBStep1LinkedP1Data
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0) where
  T6₁ : ∀ k, P1BDirectRerootedSixLevel D H5.U k
  dec₁ : ∀ k, SixLevelTowerDecomp (T6₁ k).tower
  hL_img_sub : ∀ k, (T6₁ k).Φ '' (T6₁ k).L ⊆ (C1.T6 k).Φ '' (C1.T6 k).L
  hΦ_eqOn_r1r2 : ∀ k, EqOn (T6₁ k).Φ (C1.T6 k).Φ
    ((S0.dec k).r₁.surface.image ∪ ⋃ i₁, ((S0.dec k).r₂ i₁).surface.image)
  hSR_in_W : ∀ k (i₁ : (S0.dec k).r₁.Outlet),
    range (P0.S_raw k i₁).F_patch.framing ∪ range (P0.S_raw k i₁).M0.disc.framing ∪
      closure (P0.S_raw k i₁).V_seam ⊆ (T6₁ k).Φ '' (T6₁ k).W
  hCol_eq : ∀ k, (T6₁ k).collar.collarMap = (C1.T6 k).collar.collarMap
  hr1_eq : ∀ k, (dec₁ k).r₁ = (S0.dec k).r₁
  hr2_eq : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
    (dec₁ k).r₂ i₁ = (S0.dec k).r₂ (hr1_eq k ▸ i₁)
  h1_sub : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
    (T6₁ k).Φ '' ((dec₁ k).h₁ i₁).support ⊆
      (C1.T6 k).Φ '' ((S0.dec k).h₁ (hr1_eq k ▸ i₁)).support ∪ P0.U_clean k (hr1_eq k ▸ i₁)
  hbase_sub : ∀ k, (T6₁ k).baseCarrier ⊆ (C1.T6 k).baseCarrier ∪ ⋃ i₁, P0.U_clean k i₁
  hminus_term_sub : ∀ k (t : {t : (T6₁ k).tower.Terminal // (dec₁ k).isPlusTerminal t = false}),
    (T6₁ k).Φ '' ((T6₁ k).tower.terminalBoundary t.1).support ⊆ ⋃ i₁, P0.U_clean k i₁
  -- Preserved `(+)`-side sub-tower images and retagged `S0.cap7_gp⁺`:
  hPlus_h2_img_eq : ∀ k (i₁ : (dec₁ k).r₁.Outlet) (i₂ : ((dec₁ k).r₂ i₁).Outlet),
    (dec₁ k).isPlus2 i₂ = true →
    (T6₁ k).Φ '' ((dec₁ k).h₂ i₁ i₂).support =
      (C1.T6 k).Φ '' ((S0.dec k).h₂ (hr1_eq k ▸ i₁) (hr2_eq k i₁ ▸ i₂)).support
  ePlusTerm : ∀ k,
    {t : (T6₁ k).tower.Terminal // (dec₁ k).isPlusTerminal t = true} ≃
      {t₀ : (C1.T6 k).tower.Terminal // (S0.dec k).isPlusTerminal t₀ = true}
  cap7_pos : ∀ k (t : {t : (T6₁ k).tower.Terminal // (dec₁ k).isPlusTerminal t = true}),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6₁ k).tower.terminalBoundary t.1) (T6₁ k).Φ ((T6₁ k).D_o t.1) ((T6₁ k).U_mod t.1)
  hcap7_pos_core : ∀ k t (u : ClosedD2),
    (cap7_pos k t).disc.disc.core u = (S0.cap7_gp k (ePlusTerm k t).1).disc.disc.core u
  hcap7_pos_fr : ∀ k t,
    range (cap7_pos k t).disc.disc.framing = range (S0.cap7_gp k (ePlusTerm k t).1).disc.disc.framing
  -- Per-`(+)`-handle precompact room `U_hdl` + live height-3 exterior dual environment `env`:
  U_hdl : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
    {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true} → Set M
  hUhdl_cpt : ∀ k i₁ i₂, IsCompact (closure (U_hdl k i₁ i₂))
  hUhdl_cl_sub_H5U : ∀ k i₁ i₂, closure (U_hdl k i₁ i₂) ⊆ H5.U k
  hUhdl_cl_pw : Pairwise fun h₁ h₂ :
      (Σ k, Σ i₁ : (dec₁ k).r₁.Outlet, {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true}) =>
    Disjoint (closure (U_hdl h₁.1 h₁.2.1 h₁.2.2)) (closure (U_hdl h₂.1 h₂.2.1 h₂.2.2))
  hUhdl_cl_disj_Sraw : ∀ k i₁ i₂ l j₁,
    Disjoint (closure (U_hdl k i₁ i₂)) (P0.S_raw l j₁).closedCarrier
  hUhdl_cl_disj_cap7 : ∀ k i₁ i₂ l t,
    Disjoint (closure (U_hdl k i₁ i₂)) (range (cap7_pos l t).disc.disc.core)
  hUhdl_cl_disj_foreign_base : ∀ k i₁ i₂ l, k ≠ l →
    Disjoint (closure (U_hdl k i₁ i₂)) (T6₁ l).baseCarrier
  env : ∀ k (i₁ : (dec₁ k).r₁.Outlet)
    (i₂ : {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true}),
    P1BStep3UniDualHandleEnv (T6₁ k) (dec₁ k) i₁ i₂.1 (U_hdl k i₁ i₂)

/-- Named zero-obstruction Prop. 18.1 Step 1 Piece-1 proposition (`RouteBStep1LinkedP1`). -/
def RouteBStep1LinkedP1 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0),
    Nonempty (RouteBStep1LinkedP1Data C1 S0 P0)

/-- Preserved `collar_L_shrunk₁` for any `P1 : RouteBStep1LinkedP1Data`. -/
lemma routeB_linkedP1_collar_L_shrunk
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : RouteBStep1LinkedP1Data C1 S0 P0)
    (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet) :
    Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L)
      ((P1.T6₁ k).Φ '' ((P1.dec₁ k).h₁ i₁).support) := by
  have hCL_sub : range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L ⊆
      range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L :=
    union_subset (P1.hCol_eq k ▸ subset_union_left) ((P1.hL_img_sub k).trans subset_union_right)
  refine Disjoint.mono hCL_sub (P1.h1_sub k i₁) (Disjoint.union_right
    (hCol k (S0.dec k) (P1.hr1_eq k ▸ i₁)) ?_)
  refine (P0.U_clean_disj_r1_L_col k (P1.hr1_eq k ▸ i₁)).symm.mono ?_ subset_closure
  rintro x (hxC | hxL); exact Or.inr hxC; exact Or.inl (image_mono subset_union_right hxL)

/-- Simultaneously splits EVERY `(+)`-handle of `P1 : RouteBStep1LinkedP1Data` into its
Piece-3 live slot `S_slot` and Piece-2 linked `(U_A1, V_ext, O_F, F_patch, F_pos3, D_pos3)`! -/
theorem routeB_linkedP1_split_all
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : RouteBStep1LinkedP1Data C1 S0 P0) :
    Nonempty (∀ k (i₁ : (P1.dec₁ k).r₁.Outlet)
      (i₂ : {i₂ : ((P1.dec₁ k).r₂ i₁).Outlet // (P1.dec₁ k).isPlus2 i₂ = true}),
      RouteBStep1SplitHandlePkg (P1.T6₁ k) (P1.dec₁ k) i₁ i₂.1 (P1.U_hdl k i₁ i₂) (P1.env k i₁ i₂)) :=
  ⟨fun k i₁ i₂ => Classical.choice (routeB_split_handleEnv_to_h3Patch_and_liveSlot
    (P1.T6₁ k) (P1.dec₁ k) i₁ i₂.1 (routeB_linkedP1_collar_L_shrunk hCol P1 k i₁) (P1.env k i₁ i₂))⟩

end LinkedP1Interface

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB07A_baseRest_decomp
#print axioms Poincare4DModern.Core.routeB_split_handleEnv_to_h3Patch_and_liveSlot
#print axioms Poincare4DModern.Core.routeB_linkedP1_split_all
