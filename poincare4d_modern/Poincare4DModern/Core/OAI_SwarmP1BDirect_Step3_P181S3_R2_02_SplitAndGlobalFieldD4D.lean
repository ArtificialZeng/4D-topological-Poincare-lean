import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_R2_01_PatchAndExtDual3_4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_14_CleanSplitAssembly4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_26_ThinExteriorDual4D

/-!
# Pillar 1B Direct V2 Step 3 — `P1_rich` Field (D) Direct Height-3, Env-Splitter, & Global Assembly (`P181S3_R2_02`)
(`OAI_SwarmP1BDirect_Step3_P181S3_R2_02_SplitAndGlobalFieldD4D`)

Completes the `P181S3_R2` Field (D) lane on top of `P181S3_R2_01`:
1. **`p181s3_r2_build_fieldD_from_envTM_in_rooms`**: direct height-3 single-handle Field (D) builder
   starting straight from `(env.TM.T_ext, env.TM.D_ext)` inside `(U_A1, V_ext, O_F)` via compiled
   `cdxUltra3A_thin_exterior_dual`.
2. **`P181S3R2FullSplitHandlePkg`**, **`p181s3_r2_split_env_full`**, &
   **`p181s3_r2_split_env_to_cleanSplit`**: given ONLY `env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h`,
   splits `(env.TM.T_ext, env.TM.D_ext)` into two disjoint height-2 slots `(S₀, slot_r3)`, carves
   precompact clean open sub-rooms `(U_A1, V_ext, O_F)` inside `W_h` avoiding `slot_r3.closedCarrier`,
   builds ALL Field (D) data inside `(U_A1, V_ext, O_F)`, and emits `CdxUltra3A_CleanSplitData` verbatim!
3. **`P181S3R2GlobalFieldDPkg`**, **`p181s3_r2_global_fieldD_from_slots_in_rooms`**,
   **`p181s3_r2_global_fieldD_from_envTMs_in_rooms`**, and **`p181s3_r2_global_piece1Rich_of_envs`**:
   global Field (D) constructors across ALL `h : P181S3PlusHdl T6₁ dec₁`, plus direct assembly of
   `Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)` from `(P0', base, W_h, env)`!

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

section SplitAndGlobalFieldD

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Direct Height-3 Single-Handle Field (D) Builder -/

set_option maxHeartbeats 2400000 in
/-- **Direct Height-3 Single-Handle Field (D) Builder (`p181s3_r2_build_fieldD_from_envTM_in_rooms`)**:
Given ANY handle `(T6, dec, i₁, i₂)`, ambient room `W_h`, `env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h`,
and ANY open sub-rooms `(U_A1, V_ext, O_F)` inside `W_h` containing `(env.TM.T_ext.carrier,
range env.TM.D_ext.disc.core, env.TM.D_ext.disc.core 0)` (plus optional closed `K_avoid_patch` avoiding
`env.TM.D_ext.disc.core 0`), constructs EVERY Field (D) object and axiom of
`P1BStep3P181S3_Step1Piece1RichData` directly at height 3 via `cdxUltra3A_thin_exterior_dual`,
preserving `F_pos3.carrier ⊆ env.TM.T_ext.carrier` and `range D_pos3.disc.framing ⊆ range env.TM.D_ext.disc.framing`! -/
theorem p181s3_r2_build_fieldD_from_envTM_in_rooms
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {W_h : Set M} (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h)
    {U_A1 V_ext O_F K_avoid_patch : Set M}
    (hVext_open : IsOpen V_ext)
    (hOF_open : IsOpen O_F) (hOF_sub : O_F ⊆ W_h)
    (hKavoid_cl : IsClosed K_avoid_patch)
    (hT_sub : env.TM.T_ext.carrier ⊆ U_A1)
    (hD_core_sub : range env.TM.D_ext.disc.core ⊆ V_ext)
    (hD_hit_OF : env.TM.D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ O_F \ K_avoid_patch) :
    ∃ pkg : P181S3R2FieldDHandlePkg T6 dec i₁ i₂ U_A1 V_ext O_F,
      pkg.F_pos3.carrier ⊆ env.TM.T_ext.carrier ∧
      range pkg.D_pos3.disc.framing ⊆ range env.TM.D_ext.disc.framing ∧
      Disjoint (range pkg.F_patch.framing) K_avoid_patch := by
  classical
  let S3 := (dec.r₃ i₁ i₂).surface
  have hs0 : |(0 : ℝ)| ≤ 1 / 8 := by norm_num
  have hv0 : (⟨WithLp.toLp 2 ![0, (0 : ℝ)],
      mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs0)⟩ : ClosedD2) =
      ⟨0, mem_closedBall_self zero_le_one⟩ :=
    Subtype.ext (by ext i; fin_cases i <;> simp)
  have hDext_core_eq : ∀ w : ClosedD2, env.TM.D_ext.disc.core w =
      env.TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, (0 : ℝ)],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs0)⟩) := fun w => by
    rw [hv0]; rfl
  obtain ⟨-, -, hhit_eq, hhit_uniq, -⟩ := env.TM.hDext_hits 0 hs0
  have hHit_in : env.TM.S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt env.TM.ε_ext env.TM.Λ_c env.TM.ρ_ext 0, 0)) ∈
      O_F \ K_avoid_patch := by
    rw [← hhit_eq, ← hDext_core_eq ⟨0, mem_closedBall_self zero_le_one⟩]; exact hD_hit_OF
  obtain ⟨Pch⟩ := p181s3_r2_build_shifted_patch T6 dec i₁ i₂ env hs0 hOF_open hOF_sub hKavoid_cl hHit_in
  let z0 : ℂ := Pch.z_patch ⟨0, mem_closedBall_self zero_le_one⟩
  let K_r3_rem : Set M := T6.Φ '' (S3.parametrization '' (S3.sites.surface \ S3.sites.planeInclusion '' ball z0 Pch.r_g))
  obtain ⟨hKr3_cl, hz0_s⟩ := p181s3_r2_guardBall_compl_closed T6 dec i₁ i₂ env Pch
  let Z_avoid : Set M := V_extᶜ ∪ K_r3_rem
  have hZ_cl : IsClosed Z_avoid := hVext_open.isClosed_compl.union hKr3_cl
  have hCore_disj : Disjoint (range env.TM.D_ext.disc.core) Z_avoid := by
    rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ (hV | ⟨_, ⟨a, ⟨ha_s, ha_n⟩, rfl⟩, hEq⟩)
    · exact hV (hD_core_sub (mem_range_self w))
    · have hSB : env.TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, (0 : ℝ)],
          mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs0)⟩) ∈
          env.TM.S_B.toThickened.coreSurface :=
        env.TM.hDext_r3_to_SB _ (mem_range_self _)
          (hDext_core_eq w ▸ hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ ha_s))
      have hw0 := (hhit_uniq w _ hSB rfl).1
      have hpt : env.TM.D_ext.disc.core w = T6.Φ (S3.parametrization (S3.sites.planeInclusion z0)) := by
        rw [hw0, hDext_core_eq, hhit_eq, ← (Pch.hz_props ⟨0, mem_closedBall_self zero_le_one⟩).2, Pch.hF_core]; simp
      have ha_eq := S3.embeddingOn_parametrization.injOn ha_s hz0_s
        (T6.injective (env.hr₃_W (mem_image_of_mem _ ha_s)) (env.hr₃_W (mem_image_of_mem _ hz0_s)) (hEq.trans hpt))
      exact ha_n ⟨z0, mem_ball_self Pch.hrg0, ha_eq.symm⟩
  obtain ⟨b_pos3, F_pos3, D_pos3, hFp3_sub_TM, hDp3_sub_TM, hDp3_inj,
      hFp3_inter_D, hFp3_open_D, hDp3_disj_Z, -, hDp3_core_TM⟩ :=
    cdxUltra3A_thin_exterior_dual env.TM.T_ext env.TM.D_ext env.TM.hDext_injOn env.TM.hText_inter_D
      (env.TM.hText_caps_disj_D.mono_left (p181s3_r2_openCaps_sub_caps env.TM.T_ext)) hZ_cl hCore_disj
  have hDp3_sub_Vext : range D_pos3.disc.framing ⊆ V_ext := fun _ hy =>
    by_contra fun hnot => Set.disjoint_left.mp hDp3_disj_Z hy (Or.inl hnot)
  have hDp3_disj_rem : Disjoint (range D_pos3.disc.framing) K_r3_rem :=
    hDp3_disj_Z.mono_right subset_union_right
  have hDp3_core_eq : ∀ w : ClosedD2, D_pos3.disc.core w =
      env.TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, (0 : ℝ)],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs0)⟩) := fun w =>
    (hDp3_core_TM w).trans (hDext_core_eq w)
  obtain ⟨hHit0, hUniq0, hTr0, hDp3_r3_in_rg, hDp3_nonR3, hCore_base, hFr_other⟩ :=
    p181s3_r2_finalize_cap_contacts T6 dec i₁ i₂ env hs0 Pch D_pos3 hDp3_sub_TM hDp3_core_eq hDp3_disj_rem
  exact ⟨{
    b_F := Pch.b_F, F_patch := Pch.F_patch, z_patch := Pch.z_patch
    hF_inj := Pch.hF_inj, hF_bij := Pch.hF_bij
    hF_sub_OF := Pch.hF_sub.trans sdiff_subset
    hz_cont := Pch.hz_cont, hz_inj := Pch.hz_inj, hz_props := Pch.hz_props
    hF_transv_of_plane := Pch.hF_transv_of_plane
    b_pos3 := b_pos3, F_pos3 := F_pos3, D_pos3 := D_pos3
    u₀ := 0, hu₀_open := mem_ball_self zero_lt_one
    hFpos3_sub := hFp3_sub_TM.trans hT_sub, hDpos3_sub_Vext := hDp3_sub_Vext
    hFpos3_inter_D := hFp3_inter_D, hFpos3_open_disj_D := hFp3_open_D
    hDpos3_inj := hDp3_inj
    hDpos3_hit0 := hHit0, hDpos3_uniq0 := hUniq0, hDpos3_tr0 := hTr0
    hDpos3_core_inter_base := hCore_base, hDpos3_fr_disj_otherBase := hFr_other
    hu₀_eq_zero := rfl, r_g := Pch.r_g, hrg_pos := Pch.hrg0
    hz_open_img := Pch.hz_open_img, hBall_rg_sub := Pch.hBall_rg_sub
    hDpos3_r3_in_rg := hDp3_r3_in_rg, hDpos3_disj_base_nonR3 := hDp3_nonR3
    hF_off_core_disj_r3 := Pch.hF_off_core_disj_r3 },
    hFp3_sub_TM, hDp3_sub_TM, Set.disjoint_left.mpr fun _ hx => (Pch.hF_sub hx).2⟩

/-! ## Section 2 — Single-Handle Env Split into Sub-Rooms, Field (D), & Live Slot -/

omit [SecondCountableTopology M] in
private lemma r2_02_exists_precompact_open
    {A U : Set M} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ V : Set M, IsOpen V ∧ IsCompact (closure V) ∧ A ⊆ V ∧ closure V ⊆ U := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  obtain ⟨V, hVo, hAV, hVcl⟩ := exists_open_between_and_isCompact_closure hA hU hAU
  exact ⟨V, hVo, hVcl.2, hAV, hVcl.1⟩

/-- Full single-handle split output from `env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h`:
carves precompact clean sub-rooms `(U_A1, V_ext, O_F) ⊆ W_h`, constructs ALL Field (D) data
`fieldD`, and simultaneously produces a completely disjoint live height-2 slot `slot_r3`! -/
structure P181S3R2FullSplitHandlePkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (W_h : Set M)
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h) where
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
  fieldD : P181S3R2FieldDHandlePkg T6 dec i₁ i₂ U_A1 V_ext O_F
  slot_r3 : P1BStep3UniDualHandleSlot env
  hSlot_disj_UA1 : Disjoint slot_r3.closedCarrier (closure U_A1)
  hSlot_disj_Vext : Disjoint slot_r3.closedCarrier (closure V_ext)
  hSlot_disj_OF : Disjoint slot_r3.closedCarrier (closure O_F)
  hSlot_disj_Dpos3_fr : Disjoint slot_r3.closedCarrier (range fieldD.D_pos3.disc.framing)
  hSlot_disj_Dpos3_core : Disjoint slot_r3.closedCarrier (range fieldD.D_pos3.disc.core)
  hSlot_disj_Fpatch : Disjoint slot_r3.closedCarrier (range fieldD.F_patch.framing)

/-- Direct conversion of `P181S3R2FullSplitHandlePkg` to `CdxUltra3A_CleanSplitData`. -/
def P181S3R2FullSplitHandlePkg.toCleanSplitData
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {W_h : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h}
    (S : P181S3R2FullSplitHandlePkg T6 dec i₁ i₂ W_h env) :
    CdxUltra3A_CleanSplitData T6 dec i₁ i₂ W_h env where
  S_A2 := S.slot_r3
  U_A1 := S.U_A1
  V_ext := S.V_ext
  O_F := S.O_F
  b_A1 := S.fieldD.b_pos3
  T_A1 := S.fieldD.F_pos3
  D_A1 := S.fieldD.D_pos3
  b_F := S.fieldD.b_F
  F_patch := S.fieldD.F_patch
  z_patch := S.fieldD.z_patch
  r_g := S.fieldD.r_g
  hUA1_open := S.hUA1_open
  hUA1_cpt := S.hUA1_cpt
  hUA1_cl_sub := S.hUA1_cl_sub
  hVext_open := S.hVext_open
  hVext_sub := subset_closure.trans S.hVext_cl_sub
  hOF_open := S.hOF_open
  hOF_sub := subset_closure.trans S.hOF_cl_sub
  hUA1_disj_OF := S.hUA1_disj_OF
  hTA1_sub_UA1 := S.fieldD.hFpos3_sub
  hDA1_sub_Vext := S.fieldD.hDpos3_sub_Vext
  hTA1_inter_D := S.fieldD.hFpos3_inter_D
  hTA1_open_disj_D := S.fieldD.hFpos3_open_disj_D
  hDA1_inj := S.fieldD.hDpos3_inj
  hF_inj := S.fieldD.hF_inj
  hF_bij := S.fieldD.hF_bij
  hF_sub_OF := S.fieldD.hF_sub_OF
  hz_cont := S.fieldD.hz_cont
  hz_inj := S.fieldD.hz_inj
  hz_props := S.fieldD.hz_props
  hHit₀ := S.fieldD.hu₀_eq_zero ▸ S.fieldD.hDpos3_hit0
  hUniq₀ := S.fieldD.hDpos3_uniq0
  hTr₀ := S.fieldD.hu₀_eq_zero ▸ S.fieldD.hDpos3_tr0
  hBall_rg_sub := S.fieldD.hBall_rg_sub
  hDA1_r3_in_rg := S.fieldD.hDpos3_r3_in_rg
  hSA2_disj_A1 := Disjoint.union_right (Disjoint.union_right S.hSlot_disj_UA1 S.hSlot_disj_Dpos3_fr)
    S.hSlot_disj_Fpatch
  hDA1_disj_base_nonR3 := S.fieldD.hDpos3_disj_base_nonR3

set_option maxHeartbeats 3200000 in
/-- **Master Single-Handle Env Splitter (`p181s3_r2_split_env_full`)**:
Given ONLY `env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h`, splits `(env.TM.T_ext, env.TM.D_ext)`
into two pairwise-disjoint height-2 slots `(S₀, slot_r3)`, carves precompact clean sub-rooms
`(U_A1, V_ext, O_F)` inside `W_h` avoiding `slot_r3.closedCarrier`, and constructs ALL Field (D)
objects `(b_F, F_patch, z_patch, b_pos3, F_pos3, D_pos3, u₀ := 0)` inside `(U_A1, V_ext, O_F)`! -/
theorem p181s3_r2_split_env_full
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {W_h : Set M}
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h) :
    Nonempty (P181S3R2FullSplitHandlePkg T6 dec i₁ i₂ W_h env) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let S3 := (dec.r₃ i₁ i₂).surface
  have hBase_cl : IsClosed T6.baseCarrier := T6.isCompact_baseCarrier.isClosed
  have hDext_inj : Function.Injective env.TM.D_ext.disc.framing := injOn_univ.mp env.TM.hDext_injOn
  have hText_UZ : env.TM.T_ext.carrier ⊆ W_h \ T6.baseCarrier := fun y hy => by
    have hc := env.TM.hText_car_clean hy
    refine ⟨hc.1, fun hB => ?_⟩
    by_cases hr3 : y ∈ T6.Φ '' S3.image
    · exact hc.2 (Or.inr hr3)
    · exact hc.2 (Or.inl (Or.inl (env.hBase_sub ⟨hB, hr3⟩)))
  have hDext_open_disj_Text :
      Disjoint (env.TM.D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) env.TM.T_ext.carrier := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hb | hc)
    · exact Set.disjoint_left.mp env.TM.D_ext.open_disj_bdy ⟨p, hp, rfl⟩ (env.TM.hText_inter_D ▸ ⟨hb, mem_range_self p⟩)
    · exact Set.disjoint_left.mp env.TM.hText_caps_disj_D hc (mem_range_self p)
  have hText_open_disj_Dext : Disjoint env.TM.T_ext.openCapsCarrier (range env.TM.D_ext.disc.framing) :=
    env.TM.hText_caps_disj_D.mono_left (p181s3_r2_openCaps_sub_caps env.TM.T_ext)
  obtain ⟨α_h, ρ_h, hα_h, hρ_h0, hρ_h32, T_ext2, D_ext2, -, -,
      hT2_UZ, -, hD2_rng, hD2_inj, hD2_fr, -, hD2_open_T2, hT2_open_D2, hT2_pw, -⟩ :=
    p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus (ι := Empty)
      P.orient env.hU_open env.hU_obs hBase_cl
      env.TM.T_ext env.TM.D_ext hDext_inj hText_UZ hDext_open_disj_Text hText_open_disj_Dext
      (env.TM.hDext_clean.trans (sdiff_subset.trans inter_subset_right))
      Empty.elim (fun t => t.elim) (fun t => t.elim) (fun t => t.elim)
      (fun t => t.elim) (fun t => t.elim) 2
  let S₀ : P1BStep3UniDualHandleSlot env :=
    { α_slot := α_h 0, ρ_slot := ρ_h, hα_slot := hα_h 0, hρ_slot0 := hρ_h0, hρ_slot32 := hρ_h32
      b_slot := env.TM.b_ext.subDisc (hα_h 0) hρ_h0 hρ_h32
      T_slot := T_ext2 0, D_slot := D_ext2 0
      hT_UZ := hT2_UZ 0, hD_inj := hD2_inj 0, hD_rng := hD2_rng 0, hD_fr := hD2_fr 0
      hD_open_disj_T := hD2_open_T2 0, hT_open_disj_D := hT2_open_D2 0 }
  let S₁ : P1BStep3UniDualHandleSlot env :=
    { α_slot := α_h 1, ρ_slot := ρ_h, hα_slot := hα_h 1, hρ_slot0 := hρ_h0, hρ_slot32 := hρ_h32
      b_slot := env.TM.b_ext.subDisc (hα_h 1) hρ_h0 hρ_h32
      T_slot := T_ext2 1, D_slot := D_ext2 1
      hT_UZ := hT2_UZ 1, hD_inj := hD2_inj 1, hD_rng := hD2_rng 1, hD_fr := hD2_fr 1
      hD_open_disj_T := hD2_open_T2 1, hT_open_disj_D := hT2_open_D2 1 }
  have hS0_disj_S1 : Disjoint S₀.closedCarrier S₁.closedCarrier :=
    hT2_pw (show (0 : Fin 2) ≠ 1 by decide)
  have hS1_cl : IsClosed S₁.closedCarrier := S₁.isCompact_closedCarrier.isClosed
  have hT0_cpt : IsCompact S₀.T_slot.carrier :=
    (SmoothModelGrope4D.isCompact_bodyCarrier S₀.T_slot).union
      (SmoothModelGrope4D.isCompact_capsCarrier S₀.T_slot)
  have hT0_sub : S₀.T_slot.carrier ⊆ W_h \ (T6.baseCarrier ∪ S₁.closedCarrier) := fun y hy =>
    ⟨(S₀.hT_UZ hy).1, fun h => h.elim (S₀.hT_UZ hy).2 (Set.disjoint_left.mp hS0_disj_S1 (Or.inl hy))⟩
  obtain ⟨U_A1, hUA1_open, hUA1_cpt, hT0_sub_UA1, hUA1_cl_sub_all⟩ :=
    r2_02_exists_precompact_open hT0_cpt (env.hU_open.sdiff (hBase_cl.union hS1_cl)) hT0_sub
  have hD0_core_cpt : IsCompact (range S₀.D_slot.disc.core) := isCompact_range S₀.D_slot.disc.core.continuous
  have hD0_core_sub : range S₀.D_slot.disc.core ⊆ W_h \ S₁.closedCarrier := fun _ hy =>
    let hyF := S₀.D_slot.disc.range_core_subset hy
    ⟨S₀.closedCarrier_sub_U (Or.inr hyF), Set.disjoint_left.mp hS0_disj_S1 (Or.inr hyF)⟩
  obtain ⟨V_ext, hVext_open, hVext_cpt, hD0_core_Vext, hVext_cl_sub_all⟩ :=
    r2_02_exists_precompact_open hD0_core_cpt (env.hU_open.sdiff hS1_cl) hD0_core_sub
  let x₀ : M := S₀.D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩
  have hx0_base : x₀ ∈ T6.baseCarrier := by
    obtain ⟨hz_rem, hx0_eq, -⟩ := S₀.zCenter_props
    have hmem_s : S3.sites.planeInclusion S₀.zCenter ∈ S3.sites.surface :=
      (S3.sites.planeInclusion_mem_surface_iff (p181s3_r2_rem2_sub_chart S3.sites hz_rem.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz_rem.1).le)
    have h1 : S3.image ⊆ (dec.h₂ i₁ i₂).support :=
      congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ (dec.r₃ i₁ i₂).body.trans (Tower.stage _)
    have h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
      congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
    have h3 : (dec.h₁ i₁).support ⊆ T6.tower.support :=
      congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁
    rw [hx0_eq]
    exact Or.inl ⟨_, Or.inl (h3 (h2 (h1 (mem_image_of_mem _ hmem_s)))), rfl⟩
  have hx0_in : ({x₀} : Set M) ⊆ W_h \ (closure U_A1 ∪ S₁.closedCarrier) := by
    rintro y rfl
    refine ⟨(hD0_core_sub (mem_range_self _)).1, fun h => h.elim
      (fun hU1 => (hUA1_cl_sub_all hU1).2 (Or.inl hx0_base))
      (hD0_core_sub (mem_range_self _)).2⟩
  obtain ⟨O_F, hOF_open, hOF_cpt, hx0_OF, hOF_cl_sub_all⟩ :=
    r2_02_exists_precompact_open isCompact_singleton (env.hU_open.sdiff (isClosed_closure.union hS1_cl)) hx0_in
  obtain ⟨fieldD, hDp3_sub_S0, -⟩ :=
    p181s3_r2_build_fieldD_from_slot_in_rooms T6 dec i₁ i₂ env S₀
      hUA1_open (subset_closure.trans (hUA1_cl_sub_all.trans sdiff_subset))
      hVext_open hOF_open (subset_closure.trans (hOF_cl_sub_all.trans sdiff_subset))
      isClosed_empty hT0_sub_UA1 hD0_core_Vext ⟨hx0_OF rfl, notMem_empty _⟩
  have hS1_disj_UA1 : Disjoint S₁.closedCarrier (closure U_A1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => (hUA1_cl_sub_all h2).2 (Or.inr h1)
  have hS1_disj_Vext : Disjoint S₁.closedCarrier (closure V_ext) :=
    Set.disjoint_left.mpr fun _ h1 h2 => (hVext_cl_sub_all h2).2 h1
  have hS1_disj_OF : Disjoint S₁.closedCarrier (closure O_F) :=
    Set.disjoint_left.mpr fun _ h1 h2 => (hOF_cl_sub_all h2).2 (Or.inr h1)
  have hS1_disj_Dfr : Disjoint S₁.closedCarrier (range fieldD.D_pos3.disc.framing) :=
    hS0_disj_S1.symm.mono_right (hDp3_sub_S0.trans subset_union_right)
  exact ⟨{
    U_A1 := U_A1, V_ext := V_ext, O_F := O_F
    hUA1_open := hUA1_open, hUA1_cpt := hUA1_cpt
    hUA1_cl_sub := hUA1_cl_sub_all.trans (sdiff_subset_sdiff Subset.rfl subset_union_left)
    hVext_open := hVext_open, hVext_cpt := hVext_cpt
    hVext_cl_sub := hVext_cl_sub_all.trans sdiff_subset
    hOF_open := hOF_open, hOF_cpt := hOF_cpt
    hOF_cl_sub := hOF_cl_sub_all.trans sdiff_subset
    hUA1_disj_OF := Set.disjoint_left.mpr fun _ h1 h2 =>
      (hOF_cl_sub_all (subset_closure h2)).2 (Or.inl (subset_closure h1))
    fieldD := fieldD
    slot_r3 := S₁
    hSlot_disj_UA1 := hS1_disj_UA1
    hSlot_disj_Vext := hS1_disj_Vext
    hSlot_disj_OF := hS1_disj_OF
    hSlot_disj_Dpos3_fr := hS1_disj_Dfr
    hSlot_disj_Dpos3_core := hS1_disj_Dfr.mono_right fieldD.D_pos3.disc.range_core_subset
    hSlot_disj_Fpatch := hS1_disj_OF.mono_right (fieldD.hF_sub_OF.trans subset_closure) }⟩

/-- Direct single-handle bridge into compiled `CdxUltra3A_CleanSplitData`! -/
theorem p181s3_r2_split_env_to_cleanSplit
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {W_h : Set M}
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h) :
    Nonempty (CdxUltra3A_CleanSplitData T6 dec i₁ i₂ W_h env) :=
  let ⟨S⟩ := p181s3_r2_split_env_full T6 dec i₁ i₂ env
  ⟨S.toCleanSplitData⟩

/-! ## Section 3 — Global Field (D) Family & Direct `P1_rich` Assembly Bridge -/

/-- Exact global Field (D) bundle matching lines 144–183 of `P1BStep3P181S3_Step1Piece1RichData`
verbatim across ALL `(+)`-handles `h : P181S3PlusHdl T6₁ dec₁`. -/
structure P181S3R2GlobalFieldDPkg
    (T6₁ : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (dec₁ : ∀ k, SixLevelTowerDecomp (T6₁ k).tower)
    (U_A1 V_ext O_F : P181S3PlusHdl T6₁ dec₁ → Set M) where
  b_F : P181S3PlusHdl T6₁ dec₁ → FramedDiskBoundary M OG.obstacleWExt
  F_patch : ∀ h, CInfFramedDisc (b_F h)
  z_patch : P181S3PlusHdl T6₁ dec₁ → ClosedD2 → ℂ
  hF_inj : ∀ h, Function.Injective (F_patch h).framing
  hF_bij : ∀ h (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((F_patch h).extMap (handleToEuc4 p)) ∘ (F_patch h).extMap) (handleToEuc4 p))
  hF_sub_OF : ∀ h, range (F_patch h).framing ⊆ O_F h
  hz_cont : ∀ h, Continuous (z_patch h)
  hz_inj : ∀ h, Function.Injective (z_patch h)
  hz_props : ∀ h (x : ClosedD2),
    let r₃ := (dec₁ h.1).r₃ h.2.1 h.2.2.1
    z_patch h x ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) ∧
    (F_patch h).core x = (T6₁ h.1).Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch h x)))
  hF_transv_of_plane : ∀ h (α : Euc 2 → M) (y x : Euc 2) (hx : x ∈ OpenD2),
    let r₃ := (dec₁ h.1).r₃ h.2.1 h.2.2.1
    α y = discCoreMap4D (F_patch h) x →
    manifoldTransverseSign4D P.orient α
      (fun u => p1bStep2_planeChartMap r₃.surface (T6₁ h.1).Φ (euc2ProdToEuc4 (u, 0)))
      y (complexToEuc2CLE_A8 (z_patch h ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
    manifoldTransverseSign4D P.orient α (discCoreMap4D (F_patch h)) y x ≠ 0
  b_pos3 : P181S3PlusHdl T6₁ dec₁ → FramedDiskBoundary M OG.obstacleWExt
  F_pos3 : ∀ h, SmoothModelGrope4D (b_pos3 h) 3
  D_pos3 : ∀ h, SmoothCap4D (b_pos3 h)
  u₀ : P181S3PlusHdl T6₁ dec₁ → Euc2
  hu₀_open : ∀ h, u₀ h ∈ OpenD2
  hFpos3_sub : ∀ h, (F_pos3 h).carrier ⊆ U_A1 h
  hDpos3_sub_Vext : ∀ h, range (D_pos3 h).disc.framing ⊆ V_ext h
  hFpos3_inter_D : ∀ h, (F_pos3 h).bodyCarrier ∩ range (D_pos3 h).disc.framing = range (b_pos3 h).map
  hFpos3_open_disj_D : ∀ h, Disjoint (F_pos3 h).openCapsCarrier (range (D_pos3 h).disc.framing)
  hDpos3_inj : ∀ h, InjOn (D_pos3 h).disc.framing univ
  hDpos3_hit0 : ∀ h, (D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
    (F_patch h).extMap (euc2ProdToEuc4 (u₀ h, 0))
  hDpos3_uniq0 : ∀ h (x : ClosedD2), (D_pos3 h).disc.core x ∈ range (F_patch h).core →
    x = ⟨0, mem_closedBall_self zero_le_one⟩
  hDpos3_tr0 : ∀ h, IsManifoldTransverseAt 4 (discCoreMap4D (D_pos3 h).disc)
    (fun u : Euc2 => (F_patch h).extMap (euc2ProdToEuc4 (u, 0))) 0 (u₀ h)
  hDpos3_core_inter_base : ∀ h (x : ClosedD2), (D_pos3 h).disc.core x ∈ (T6₁ h.1).baseCarrier →
    x = ⟨0, mem_closedBall_self zero_le_one⟩
  hDpos3_fr_disj_otherBase : ∀ h,
    Disjoint (range (D_pos3 h).disc.framing) ((T6₁ h.1).baseCarrier \ range (F_patch h).core)

/-- Assemble `P181S3R2GlobalFieldDPkg` from a per-handle family of `P181S3R2FieldDHandlePkg`. -/
def p181s3_r2_globalFieldD_of_handlePkgs
    {T6₁ : ∀ k, P1BDirectRerootedSixLevel D H5.U k}
    {dec₁ : ∀ k, SixLevelTowerDecomp (T6₁ k).tower}
    {U_A1 V_ext O_F : P181S3PlusHdl T6₁ dec₁ → Set M}
    (pkg : ∀ h : P181S3PlusHdl T6₁ dec₁,
      P181S3R2FieldDHandlePkg (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (U_A1 h) (V_ext h) (O_F h)) :
    P181S3R2GlobalFieldDPkg T6₁ dec₁ U_A1 V_ext O_F where
  b_F := fun h => (pkg h).b_F
  F_patch := fun h => (pkg h).F_patch
  z_patch := fun h => (pkg h).z_patch
  hF_inj := fun h => (pkg h).hF_inj
  hF_bij := fun h => (pkg h).hF_bij
  hF_sub_OF := fun h => (pkg h).hF_sub_OF
  hz_cont := fun h => (pkg h).hz_cont
  hz_inj := fun h => (pkg h).hz_inj
  hz_props := fun h => (pkg h).hz_props
  hF_transv_of_plane := fun h => (pkg h).hF_transv_of_plane
  b_pos3 := fun h => (pkg h).b_pos3
  F_pos3 := fun h => (pkg h).F_pos3
  D_pos3 := fun h => (pkg h).D_pos3
  u₀ := fun h => (pkg h).u₀
  hu₀_open := fun h => (pkg h).hu₀_open
  hFpos3_sub := fun h => (pkg h).hFpos3_sub
  hDpos3_sub_Vext := fun h => (pkg h).hDpos3_sub_Vext
  hFpos3_inter_D := fun h => (pkg h).hFpos3_inter_D
  hFpos3_open_disj_D := fun h => (pkg h).hFpos3_open_disj_D
  hDpos3_inj := fun h => (pkg h).hDpos3_inj
  hDpos3_hit0 := fun h => (pkg h).hDpos3_hit0
  hDpos3_uniq0 := fun h => (pkg h).hDpos3_uniq0
  hDpos3_tr0 := fun h => (pkg h).hDpos3_tr0
  hDpos3_core_inter_base := fun h => (pkg h).hDpos3_core_inter_base
  hDpos3_fr_disj_otherBase := fun h => (pkg h).hDpos3_fr_disj_otherBase

/-- **Global Field (D) Builder from Height-2 Slots in Pre-Given Rooms
(`p181s3_r2_global_fieldD_from_slots_in_rooms`)**:
Simultaneously builds EVERY Field (D) component and axiom of `P1BStep3P181S3_Step1Piece1RichData`
across all `h : P181S3PlusHdl T6₁ dec₁` inside pre-given clean open rooms `(W_h, U_A1, V_ext, O_F)`,
preserving `range (D_pos3 h).disc.framing ⊆ range (S₀ h).D_slot.disc.framing` and patch avoidance
of `K_avoid_patch h`! -/
theorem p181s3_r2_global_fieldD_from_slots_in_rooms
    {T6₁ : ∀ k, P1BDirectRerootedSixLevel D H5.U k}
    {dec₁ : ∀ k, SixLevelTowerDecomp (T6₁ k).tower}
    {W_h U_A1 V_ext O_F K_avoid_patch : P181S3PlusHdl T6₁ dec₁ → Set M}
    (env : ∀ h : P181S3PlusHdl T6₁ dec₁,
      P1BStep3UniDualHandleEnv (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (W_h h))
    (S₀ : ∀ h : P181S3PlusHdl T6₁ dec₁, P1BStep3UniDualHandleSlot (env h))
    (hUA1_open : ∀ h, IsOpen (U_A1 h)) (hUA1_sub : ∀ h, U_A1 h ⊆ W_h h)
    (hVext_open : ∀ h, IsOpen (V_ext h))
    (hOF_open : ∀ h, IsOpen (O_F h)) (hOF_sub : ∀ h, O_F h ⊆ W_h h)
    (hKavoid_cl : ∀ h, IsClosed (K_avoid_patch h))
    (hS0_T_sub : ∀ h, (S₀ h).T_slot.carrier ⊆ U_A1 h)
    (hS0_D_core_sub : ∀ h, range (S₀ h).D_slot.disc.core ⊆ V_ext h)
    (hS0_hit_OF : ∀ h, (S₀ h).D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ O_F h \ K_avoid_patch h) :
    ∃ G : P181S3R2GlobalFieldDPkg T6₁ dec₁ U_A1 V_ext O_F,
      (∀ h, range (G.D_pos3 h).disc.framing ⊆ range (S₀ h).D_slot.disc.framing) ∧
      (∀ h, Disjoint (range (G.F_patch h).framing) (K_avoid_patch h)) := by
  classical
  have hex : ∀ h : P181S3PlusHdl T6₁ dec₁,
      ∃ pkg : P181S3R2FieldDHandlePkg (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (U_A1 h) (V_ext h) (O_F h),
        range pkg.D_pos3.disc.framing ⊆ range (S₀ h).D_slot.disc.framing ∧
        Disjoint (range pkg.F_patch.framing) (K_avoid_patch h) := fun h =>
    p181s3_r2_build_fieldD_from_slot_in_rooms (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (env h) (S₀ h)
      (hUA1_open h) (hUA1_sub h) (hVext_open h) (hOF_open h) (hOF_sub h) (hKavoid_cl h)
      (hS0_T_sub h) (hS0_D_core_sub h) (hS0_hit_OF h)
  choose pkg hDsub hFdisj using hex
  exact ⟨p181s3_r2_globalFieldD_of_handlePkgs pkg, hDsub, hFdisj⟩

/-- **Direct Height-3 Global Field (D) Builder (`p181s3_r2_global_fieldD_from_envTMs_in_rooms`)**:
Simultaneously builds EVERY Field (D) component and axiom across all handles directly from
`(env h).TM` inside pre-given clean open rooms `(W_h, U_A1, V_ext, O_F)`. -/
theorem p181s3_r2_global_fieldD_from_envTMs_in_rooms
    {T6₁ : ∀ k, P1BDirectRerootedSixLevel D H5.U k}
    {dec₁ : ∀ k, SixLevelTowerDecomp (T6₁ k).tower}
    {W_h U_A1 V_ext O_F K_avoid_patch : P181S3PlusHdl T6₁ dec₁ → Set M}
    (env : ∀ h : P181S3PlusHdl T6₁ dec₁,
      P1BStep3UniDualHandleEnv (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (W_h h))
    (hVext_open : ∀ h, IsOpen (V_ext h))
    (hOF_open : ∀ h, IsOpen (O_F h)) (hOF_sub : ∀ h, O_F h ⊆ W_h h)
    (hKavoid_cl : ∀ h, IsClosed (K_avoid_patch h))
    (hT_sub : ∀ h, (env h).TM.T_ext.carrier ⊆ U_A1 h)
    (hD_core_sub : ∀ h, range (env h).TM.D_ext.disc.core ⊆ V_ext h)
    (hD_hit_OF : ∀ h, (env h).TM.D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ O_F h \ K_avoid_patch h) :
    ∃ G : P181S3R2GlobalFieldDPkg T6₁ dec₁ U_A1 V_ext O_F,
      (∀ h, (G.F_pos3 h).carrier ⊆ (env h).TM.T_ext.carrier) ∧
      (∀ h, range (G.D_pos3 h).disc.framing ⊆ range (env h).TM.D_ext.disc.framing) ∧
      (∀ h, Disjoint (range (G.F_patch h).framing) (K_avoid_patch h)) := by
  classical
  have hex : ∀ h : P181S3PlusHdl T6₁ dec₁,
      ∃ pkg : P181S3R2FieldDHandlePkg (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (U_A1 h) (V_ext h) (O_F h),
        pkg.F_pos3.carrier ⊆ (env h).TM.T_ext.carrier ∧
        range pkg.D_pos3.disc.framing ⊆ range (env h).TM.D_ext.disc.framing ∧
        Disjoint (range pkg.F_patch.framing) (K_avoid_patch h) := fun h =>
    p181s3_r2_build_fieldD_from_envTM_in_rooms (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (env h)
      (hVext_open h) (hOF_open h) (hOF_sub h) (hKavoid_cl h)
      (hT_sub h) (hD_core_sub h) (hD_hit_OF h)
  choose pkg hFsub hDsub hFdisj using hex
  exact ⟨p181s3_r2_globalFieldD_of_handlePkgs pkg, hFsub, hDsub, hFdisj⟩

/-- **Direct Global `P1_rich` Assembly Bridge (`p181s3_r2_global_piece1Rich_of_envs`)**:
Given normal-thinned `P0'`, grafted bases `base`, clean pairwise-disjoint outer handle rooms `W_h`,
and per-handle exterior dual environments `env`, unconditionally splits every handle via
`p181s3_r2_split_env_to_cleanSplit` and discharges `Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)`
via compiled `cdxUltra3A_piece1Rich_of_cleanSplit`! -/
theorem p181s3_r2_global_piece1Rich_of_envs
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1}
    (P0 P0' : P1BStep3Prop181Step0Data C1 S0)
    (hC : ∀ k i₁, (P0'.S_raw k i₁).closedCarrier ⊆ (P0.S_raw k i₁).closedCarrier)
    (hM : ∀ k i₁, (P0'.S_raw k i₁).mvfClosedCarrier ⊆ (P0.S_raw k i₁).mvfClosedCarrier)
    (hU : P0'.U_clean = P0.U_clean)
    (base : ∀ k, CdxS1GraftedBase P0' k)
    (W : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec) → Set M)
    (env : ∀ h, P1BStep3UniDualHandleEnv (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1 (W h))
    (hW_open : ∀ h, IsOpen (W h))
    (hW_sub : ∀ h, W h ⊆ H5.U h.1)
    (hW_pw : Pairwise fun h₁ h₂ => Disjoint (W h₁) (W h₂))
    (hW_S : ∀ h l j₁, Disjoint (W h) (P0'.S_raw l j₁).closedCarrier)
    (hW_C : ∀ h l t, Disjoint (W h) (range ((base l).cap7_pos t).disc.disc.core))
    (hW_H : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (W h₁)
        ((base h₂.1).T6.Φ '' ((base h₂.1).dec.h₂ h₂.2.1 h₂.2.2.1).support)) :
    Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :=
  cdxUltra3A_piece1Rich_of_cleanSplit P0 P0' hC hM hU base W env
    (fun h => Classical.choice (p181s3_r2_split_env_to_cleanSplit (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1 (env h)))
    hW_open hW_sub hW_pw hW_S hW_C hW_H

end SplitAndGlobalFieldD

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p181s3_r2_build_fieldD_from_envTM_in_rooms
#print axioms Poincare4DModern.Core.p181s3_r2_split_env_full
#print axioms Poincare4DModern.Core.p181s3_r2_split_env_to_cleanSplit
#print axioms Poincare4DModern.Core.p181s3_r2_global_fieldD_from_slots_in_rooms
#print axioms Poincare4DModern.Core.p181s3_r2_global_fieldD_from_envTMs_in_rooms
#print axioms Poincare4DModern.Core.p181s3_r2_global_piece1Rich_of_envs
