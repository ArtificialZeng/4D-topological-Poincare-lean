import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_04A2b_ClearHandleGuardBall4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_33_RichSlotProtection4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_10_SlotSubroom4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3A — Unconditional Closure of `P3_pre_rich` (`FillTwist_04A3`)
(`OAI_SwarmP1BDirect_Step3_FillTwist_04A3_CloseP3PreRich4D`)

Unconditionally closes **`P1BStep3P181S3_S1_ClearSrawRich`** (`P3_pre_rich`) on the bug-free,
obstruction-free rich Step 1 interface (`P181S3_S1_01_RichStep1Assembly4D`), dropping BKKPR
Proposition 18.1 Step 1 and frozen **`Poincare4DModern.Core.hP1B_v3`** to **`k = 2`**
(`P1_rich` + `P2_rich` ONLY!):

1. **`fillTwist_04a3_slot_room_data`**: for every `(+)`-handle `h : P181S3PlusHdl P1.T6₁ P1.dec₁`:
   - Shrinks the live slot `P1.slot_r3 h` via `P1BStep3UniDualHandleSlot.shrinkIntoBall` into a
     small planar disk around `zCenter`,
   - Carves a planar guard ball `closedBall (z_guard h) (r_guard h)` around the unique
     `D_pos3 h ∩ baseCarrier` intersection point `z_guard h = cdxUltra3A_richDpos3Center P1 h`
     disjoint from `S'.closedCarrier`,
   - Carves a precompact open room `U_A2 h ⊆ closure (U_A2 h) ⊆ P1.W_h h` containing
     `S'.closedCarrier`, avoiding `closure (P1.U_A1 h)`, `range (P1.D_pos3 h).disc.core`,
     `(P1.T6₁ h.1).baseCarrier \ T6₁.Φ '' r₃_reg`, and the guard ball,
   - Supplies the obstruction-free Stage-3 dual-sphere factory `hDS_r3` inside `U_A2 h` directly
     from `p1bStep3_p181_slot_split_surfaceDualSpheres` (`UniDual_P181_02B1`)!
2. **`p1bStep3_fillTwist_clearSrawRich_uncond : P1BStep3P181S3_S1_ClearSrawRich`**:
   iterates `FillTwist_04A2b.p1bStep3_fillTwist_clear_cap_off_handle_cap7Pos_guardBall` over the
   finitely many hit `(+)`-handles `H_hit` (protecting `K_unhit_caps`, `K_UA1_near`, `K_Dpos3_near`,
   foreign `L_near` bases, done caps, and future `closure (U_A2 q)`), then feeds the cleared core
   directly into `CdxUltra3A_32.cdxUltra3A_richCleanCap_of_core` + `CdxUltra3A_31.cdxUltra3A_richClear_of_clearCaps`!
3. **`p1bStep3_fillTwist_step1_of_P1Rich_P2Rich`** & **`p1bStep3_fillTwist_hP1B_v3_of_P1Rich_P2Rich`**.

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

open private p181_03a2_planeInclusion_mem_regInt p181_03a2_rem2_sub_rem34
  p181_03a2_rem34_sub_chart p181_03a2_isOpen_rem2 from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D
open private close3A_t6_collar_disj_foreign_H5U close3A_exists_precompact_open
  close3A_locallyFinite_finite_inter_compact from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D

section CloseP3PreRich

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Per-Handle Guard Ball & Precompact Live-Slot Room `U_A2 h` -/

private lemma fillTwist_04a3_exists_closedBall_in_open {X : Type*} [PseudoMetricSpace X]
    {U : Set X} {x : X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall x ρ ⊆ U := by
  obtain ⟨δ, hδ0, hδU⟩ := Metric.isOpen_iff.mp hU x hx
  exact ⟨δ / 2, half_pos hδ0, (closedBall_subset_ball (half_lt_self hδ0)).trans hδU⟩

set_option maxHeartbeats 1200000 in
/-- For every `(+)`-handle `h`, carves a planar guard ball around `cdxUltra3A_richDpos3Center P1 h`
and a precompact live-slot subroom `U_A2 ⊆ closure U_A2 ⊆ P1.W_h h` via compiled
`CdxS1_10.cdxS1_rich_slot_subroom` + `cdxS1_slot_split_in_subroom`! -/
private lemma fillTwist_04a3_slot_room_data
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1}
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    ∃ (r_guard : ℝ) (U_A2 : Set M),
      0 < r_guard ∧
      closedBall (cdxUltra3A_richDpos3Center P1 h) r_guard ⊆
        ball (0 : ℂ) 1 ∩ ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.remainingPlane (closedDisk 2) ∧
      IsOpen U_A2 ∧
      IsCompact (closure U_A2) ∧
      closure U_A2 ⊆ P1.W_h h ∧
      Disjoint (closure U_A2) (closure (P1.U_A1 h)) ∧
      Disjoint (closure U_A2) (range (P1.D_pos3 h).disc.core) ∧
      Disjoint (closure U_A2)
        ((P1.T6₁ h.1).baseCarrier \
          (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
            ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.regularInterior)) ∧
      Disjoint (closure U_A2)
        ((P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
          (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion ''
            closedBall (cdxUltra3A_richDpos3Center P1 h) r_guard))) ∧
      (∀ (K_avoid : Set M), IsClosed K_avoid → Disjoint K_avoid U_A2 → ∀ N : ℕ,
        Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt
          ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface (P1.T6₁ h.1).Φ U_A2 K_avoid N)) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let T6 := P1.T6₁ h.1
  let dec := P1.dec₁ h.1
  let i₁ := h.2.1
  let i₂ := h.2.2.1
  let r₃ := (dec.r₃ i₁ i₂).surface
  let z_guard := cdxUltra3A_richDpos3Center P1 h
  let S := P1.slot_r3 h
  let env := P1.env_r3 h
  have hOrem2 : IsOpen (ball (0 : ℂ) 1 ∩ r₃.sites.remainingPlane (closedDisk 2)) :=
    isOpen_ball.inter (p181_03a2_isOpen_rem2 r₃.sites)
  obtain ⟨hzg_rem2, hzg_hit⟩ := cdxUltra3A_richDpos3_center_props P1 h
  let φ : ℂ → M := fun z => T6.Φ (r₃.parametrization (r₃.sites.planeInclusion z))
  have hOrem2_src : ball (0 : ℂ) 1 ∩ r₃.sites.remainingPlane (closedDisk 2) ⊆ r₃.sites.planeChartSource :=
    fun z hz => p181_03a2_rem34_sub_chart r₃.sites (p181_03a2_rem2_sub_rem34 r₃.sites hz.2)
  have hφ_contOn : ContinuousOn φ (ball (0 : ℂ) 1 ∩ r₃.sites.remainingPlane (closedDisk 2)) := by
    have h1 : ContinuousOn r₃.sites.planeInclusion (ball (0 : ℂ) 1 ∩ r₃.sites.remainingPlane (closedDisk 2)) :=
      r₃.sites.diffeoOn_planeInclusion.cont.mono hOrem2_src
    have h2 : MapsTo r₃.sites.planeInclusion (ball (0 : ℂ) 1 ∩ r₃.sites.remainingPlane (closedDisk 2)) r₃.sites.surface :=
      fun z hz => (p181_03a2_planeInclusion_mem_regInt r₃ ⟨hz.1, p181_03a2_rem2_sub_rem34 r₃.sites hz.2⟩).1.1
    have h3 : ContinuousOn (r₃.parametrization ∘ r₃.sites.planeInclusion)
        (ball (0 : ℂ) 1 ∩ r₃.sites.remainingPlane (closedDisk 2)) :=
      r₃.continuousOn_parametrization.comp h1 h2
    have h4 : MapsTo (r₃.parametrization ∘ r₃.sites.planeInclusion)
        (ball (0 : ℂ) 1 ∩ r₃.sites.remainingPlane (closedDisk 2)) T6.W :=
      fun z hz => env.hr₃_W (mem_image_of_mem _ (h2 hz))
    exact T6.smooth.continuousOn.comp h3 h4
  have hzg_not_S : φ z_guard ∉ S.closedCarrier := fun hmem =>
    disjoint_left.mp (P1.hSlot_disj_Dpos3 h) hmem ⟨⟨0, mem_closedBall_self zero_le_one⟩, hzg_hit⟩
  have hPre_open : IsOpen ((ball (0 : ℂ) 1 ∩ r₃.sites.remainingPlane (closedDisk 2)) ∩ φ ⁻¹' S.closedCarrierᶜ) :=
    hφ_contOn.isOpen_inter_preimage hOrem2 S.isCompact_closedCarrier.isClosed.isOpen_compl
  obtain ⟨r_guard, hrg0, hBg_both⟩ :=
    fillTwist_04a3_exists_closedBall_in_open hPre_open ⟨hzg_rem2, hzg_not_S⟩
  have hBg_rem2 : closedBall z_guard r_guard ⊆ ball (0 : ℂ) 1 ∩ r₃.sites.remainingPlane (closedDisk 2) :=
    hBg_both.trans inter_subset_left
  let K_guard : Set M := T6.Φ '' (r₃.parametrization '' (r₃.sites.planeInclusion '' closedBall z_guard r_guard))
  have hKguard_eq : K_guard = φ '' closedBall z_guard r_guard := by ext y; simp [K_guard, φ]
  have hKguard_cpt : IsCompact K_guard := by
    rw [hKguard_eq]
    exact (isCompact_closedBall z_guard r_guard).image_of_continuousOn (hφ_contOn.mono hBg_rem2)
  have hS_disj_Kguard : Disjoint S.closedCarrier K_guard := by
    rw [hKguard_eq, disjoint_right]; rintro _ ⟨z, hz, rfl⟩; exact (hBg_both hz).2
  let Z_h : Set M := closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core ∪ K_guard
  have hZh_cl : IsClosed Z_h :=
    (isClosed_closure.union (isCompact_range (P1.D_pos3 h).disc.core.continuous).isClosed).union hKguard_cpt.isClosed
  have hS_disj_Zh : Disjoint S.closedCarrier Z_h :=
    ((P1.hSlot_disj_UA1 h).union_right (P1.hSlot_disj_Dpos3 h)).union_right hS_disj_Kguard
  obtain ⟨U_A2, hUA2_open, hS_UA2, hUA2_cpt, hUA2_cl_sub, hUA2_cl_Z, hUA2_cl_base⟩ :=
    cdxS1_rich_slot_subroom P1 h hCol hZh_cl isOpen_univ hS_disj_Zh (subset_univ _)
  have hUA2_cl_W : closure U_A2 ⊆ P1.W_h h := hUA2_cl_sub.trans inter_subset_left
  refine ⟨r_guard, U_A2, hrg0, hBg_rem2, hUA2_open, hUA2_cpt, hUA2_cl_W,
    hUA2_cl_Z.mono_right (subset_union_left.trans subset_union_left),
    hUA2_cl_Z.mono_right (subset_union_right.trans subset_union_left),
    hUA2_cl_base,
    hUA2_cl_Z.mono_right subset_union_right,
    fun K_avoid hKav_cl hKav_disj N =>
      cdxS1_slot_split_in_subroom S hUA2_open
        (env.hU_obs.mono_left (subset_closure.trans hUA2_cl_W)) hS_UA2 hKav_cl hKav_disj.symm N⟩

/-! ## Section 2 — Unconditional Closure of `P1BStep3P181S3_S1_ClearSrawRich` (`P3_pre_rich`) -/

set_option maxHeartbeats 3200000 in
/-- **Unconditional Closure of Rich Piece 3-Pre (`p1bStep3_fillTwist_clearSrawRich_uncond`)**:
Clears every `(P1.S_raw_thin k i₁').Δ0` off ALL `(P1.T6₁ l).baseCarrier`, ALL `P1.cap7_pos l t`,
ALL `closure (P1.U_A1 h)`, AND ALL `range (P1.D_pos3 h).disc.core` at `(4, 6)`! -/
theorem p1bStep3_fillTwist_clearSrawRich_uncond : P1BStep3P181S3_S1_ClearSrawRich := by
  refine cdxUltra3A_richClear_of_clearCaps ?_
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1 k i₁
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let PlusHdl := P181S3PlusHdl P1.T6₁ P1.dec₁
  let PlusTermIdx := CdxUltra3APlusTerm P1
  -- Step A: Basic global clearances and local finiteness on `P1`.
  have hColShrunk₁ : ∀ l (j₁ : (P1.dec₁ l).r₁.Outlet),
      Disjoint (range (P1.T6₁ l).collar.collarMap ∪ (P1.T6₁ l).Φ '' (P1.T6₁ l).L)
        ((P1.T6₁ l).Φ '' ((P1.dec₁ l).h₁ j₁).support) := fun l j₁ => by
    have hCL_sub : range (P1.T6₁ l).collar.collarMap ∪ (P1.T6₁ l).Φ '' (P1.T6₁ l).L ⊆
        range (C1.T6 l).collar.collarMap ∪ (C1.T6 l).Φ '' (C1.T6 l).L :=
      union_subset (P1.hCol_eq l ▸ subset_union_left) ((P1.hL_img_sub l).trans subset_union_right)
    refine Disjoint.mono hCL_sub (P1.h1_sub l j₁) (Disjoint.union_right
      (hCol l (S0.dec l) (P1.hr1_eq l ▸ j₁)) ?_)
    refine (P0.U_clean_disj_r1_L_col l (P1.hr1_eq l ▸ j₁)).symm.mono ?_ subset_closure
    rintro x (hxC | hxL); exact Or.inr hxC; exact Or.inl (image_mono subset_union_right hxL)
  have hCap7_open_own : ∀ l (t : {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true})
      (u : Euc2), ‖u‖ < 1 → (P1.cap7_pos l t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P1.T6₁ l).baseCarrier := by
    intro l t u hu hB
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have hcore : (P1.cap7_pos l t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (P1.cap7_pos l t).disc.disc.core uD :=
      (P1.cap7_pos l t).disc.disc.extMap_eq (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hcore, P1.hcap7_pos_core l t uD] at hB
    rcases P1.hbase_sub l hB with hOld | hU
    · exact disjoint_left.mp (S0.cap7_open_base l (P1.ePlusTerm l t).1 l)
        ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩ hOld
    · rcases mem_iUnion.mp hU with ⟨j₁', hj₁'⟩
      exact disjoint_left.mp (P0.U_clean_disj_own_plus_cap7 l j₁' (P1.ePlusTerm l t).1 (P1.ePlusTerm l t).2)
        (subset_closure hj₁') (mem_range_self uD)
  have hCap7_foreign_base : ∀ l t l', l ≠ l' →
      Disjoint (range (P1.cap7_pos l t).disc.disc.core) (P1.T6₁ l').baseCarrier := fun l t l' hne => by
    have hEq : range (P1.cap7_pos l t).disc.disc.core = range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.core := by
      ext y; simp [P1.hcap7_pos_core l t]
    rw [hEq]
    refine Disjoint.mono_right (P1.hbase_sub l') (Disjoint.union_right
      ((S0.cap7_foreign_base l (P1.ePlusTerm l t).1 l' hne).mono_left (S0.cap7_gp l _).disc.disc.range_core_subset)
      (disjoint_iUnion_right.mpr fun j₁ =>
        (P0.U_clean_disj_for_cap7 l' j₁ l hne.symm (P1.ePlusTerm l t).1).symm.mono_right subset_closure))
  have hCap7_obs : ∀ l t, Disjoint (range (P1.cap7_pos l t).disc.disc.core) OG.obstacleWExt := fun l t =>
    (P1.cap7_pos l t).disc.disc.disjoint_K.mono_left (P1.cap7_pos l t).disc.disc.range_core_subset
  have hLF_cap7 : LocallyFinite (fun a : PlusTermIdx => range (P1.cap7_pos a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 1) (m_del := 1) (by omega) (by omega)
      _ (cdxUltra3A_richCap7_mixed P1)
  have hLF_base : LocallyFinite (fun l : OG.κ => (P1.T6₁ l).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      _ (fun l x hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx)
  have hLF_UA1 : LocallyFinite (fun h : PlusHdl => closure (P1.U_A1 h)) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁
      (I := fun l => Σ j₁ : (P1.dec₁ l).r₁.Outlet, {j₂ : ((P1.dec₁ l).r₂ j₁).Outlet // (P1.dec₁ l).isPlus2 j₂ = true})
      (m_eps := 0) (m_del := 1) (by omega) (by omega) (fun l p => closure (P1.U_A1 ⟨l, p⟩))
      (fun l p x hx => p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
        (P1.hWh_sub_H5U ⟨l, p⟩ (P1.hUA1_cl_sub ⟨l, p⟩ hx).1))
  have hLF_Dpos3 : LocallyFinite (fun h : PlusHdl => range (P1.D_pos3 h).disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁
      (I := fun l => Σ j₁ : (P1.dec₁ l).r₁.Outlet, {j₂ : ((P1.dec₁ l).r₂ j₁).Outlet // (P1.dec₁ l).isPlus2 j₂ = true})
      (m_eps := 0) (m_del := 1) (by omega) (by omega) (fun l p => range (P1.D_pos3 ⟨l, p⟩).disc.core)
      (fun l p x hx => p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
        (P1.hWh_sub_H5U ⟨l, p⟩ (P1.hVext_sub_W ⟨l, p⟩
          (P1.hDpos3_sub_Vext ⟨l, p⟩ ((P1.D_pos3 ⟨l, p⟩).disc.range_core_subset hx)))))
  -- Step B: Choose per-handle guard balls `(z_guard h, r_guard h)` and live-slot rooms `U_A2 h`!
  have hSlotRoom_ex : ∀ h : PlusHdl,
      ∃ (r_guard : ℝ) (U_A2 : Set M),
        0 < r_guard ∧
        closedBall (cdxUltra3A_richDpos3Center P1 h) r_guard ⊆
          ball (0 : ℂ) 1 ∩ ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.remainingPlane (closedDisk 2) ∧
        IsOpen U_A2 ∧
        IsCompact (closure U_A2) ∧
        closure U_A2 ⊆ P1.W_h h ∧
        Disjoint (closure U_A2) (closure (P1.U_A1 h)) ∧
        Disjoint (closure U_A2) (range (P1.D_pos3 h).disc.core) ∧
        Disjoint (closure U_A2)
          ((P1.T6₁ h.1).baseCarrier \
            (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
              ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.regularInterior)) ∧
        Disjoint (closure U_A2)
          ((P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
            (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion ''
              closedBall (cdxUltra3A_richDpos3Center P1 h) r_guard))) ∧
        (∀ (K_avoid : Set M), IsClosed K_avoid → Disjoint K_avoid U_A2 → ∀ N : ℕ,
          Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt
            ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface (P1.T6₁ h.1).Φ U_A2 K_avoid N)) :=
    fun h => fillTwist_04a3_slot_room_data hCol P1 h
  choose r_guard U_A2 hrg_pos hBg_rem2 hUA2_open hUA2_cpt hUA2_cl_subW hUA2_cl_disj_UA1
    hUA2_cl_disj_Dpos3 hUA2_cl_disj_base_sdiff hUA2_cl_disj_Bg hDS_r3 using hSlotRoom_ex
  -- Step C: Local setup for fixed `(k, i₁)`.
  let i₁' : (S0.dec k).r₁.Outlet := P1.hr1_eq k ▸ i₁
  let SR := P1.S_raw_thin k i₁'
  let anchor_k : M := (P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt
  let termHandle (l : OG.κ) (t : {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true}) : PlusHdl :=
    ⟨l, ((P1.dec₁ l).terminalToSigma t.1).1.1, ⟨((P1.dec₁ l).terminalToSigma t.1).1.2.1, t.2⟩⟩
  have hSR_mixed : ∀ x ∈ SR.closedCarrier, P1BStep3MixedChain r ε 1 4 x anchor_k := fun x hx => by
    dsimp only [anchor_k]; rw [P1.hCol_eq k]
    exact P0.S_raw_mixed k i₁' x (P1.hSraw_thin_car k i₁' hx)
  have hΔ0_fr_sub_SR : range SR.Δ0.disc.framing ⊆ SR.closedCarrier :=
    subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hM0_fr_sub_MVF : range SR.M0.disc.framing ⊆ SR.mvfClosedCarrier :=
    subset_union_left.trans subset_union_left
  have hMVF_sub_SR : SR.mvfClosedCarrier ⊆ SR.closedCarrier := by
    rintro x ((hM | hV) | hF)
    · exact Or.inl (Or.inl (Or.inr hM))
    · exact Or.inl (Or.inr hV)
    · exact Or.inr hF
  have hbm_sub_MVF : range SR.b_m.map ⊆ SR.mvfClosedCarrier :=
    SR.V_seam_bdy.trans (subset_closure.trans (subset_union_right.trans subset_union_left))
  have hb_sub_Δ0fr : range SR.b_m.map ⊆ range SR.Δ0.disc.framing := by
    rintro _ ⟨pa, rfl⟩; exact ⟨pa.1, SR.Δ0.disc.agrees_boundary pa⟩
  obtain ⟨hΔ0_disj_base_all, hΔ0_disj_UA1_all, hΔ0_disj_Dpos3_all⟩ :=
    cdxUltra3A_richThin_initial_clear_except_caps P1 k i₁'
  have hMVF_disj_cap7 : ∀ l t, Disjoint SR.mvfClosedCarrier (range (P1.cap7_pos l t).disc.disc.core) := fun l t => by
    have hEq : range (P1.cap7_pos l t).disc.disc.core = range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.core := by
      ext y; simp [P1.hcap7_pos_core l t]
    rw [hEq]; exact (P0.S_raw_MVF_disj_cap7 k i₁' l (P1.ePlusTerm l t).1).mono_left (P1.hSraw_thin_mvf k i₁')
  have hMVF_disj_h2 : ∀ h : PlusHdl, Disjoint SR.mvfClosedCarrier ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support) := by
    rintro ⟨l, j₁, j₂⟩; dsimp only
    rw [P1.hPlus_h2_img_eq l j₁ j₂.1 j₂.2]
    by_cases hkl : l = k
    · subst hkl; exact (P0.S_raw_MVF_disj_h2 l i₁' _ _).mono_left (P1.hSraw_thin_mvf l i₁')
    · refine ((P0.S_raw_foreign_base k i₁' l (Ne.symm hkl)).mono_left
        ((hMVF_sub_SR.trans (P1.hSraw_thin_car k i₁')))).mono_right ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz1 : z ∈ ((S0.dec l).h₁ (P1.hr1_eq l ▸ j₁)).support :=
        congrArg Tower.support ((S0.dec l).eq₂ (P1.hr1_eq l ▸ j₁)) ▸ Tower.child_subset _ (P1.hr2_eq l j₁ ▸ j₂.1) hz
      have hzT : z ∈ (C1.T6 l).tower.support :=
        congrArg Tower.support (S0.dec l).eq₁ ▸ Tower.child_subset _ (P1.hr1_eq l ▸ j₁) hz1
      exact Or.inl ⟨z, Or.inl hzT, rfl⟩
  have hSR_disj_UA1 : ∀ h : PlusHdl, Disjoint SR.closedCarrier (closure (P1.U_A1 h)) := fun h =>
    (P1.hWh_disj_Sraw h k i₁').symm.mono_right ((P1.hUA1_cl_sub h).trans sdiff_subset)
  have hSR_disj_Dpos3 : ∀ h : PlusHdl, Disjoint SR.closedCarrier (range (P1.D_pos3 h).disc.core) := fun h =>
    (P1.hWh_disj_Sraw h k i₁').symm.mono_right
      ((P1.D_pos3 h).disc.range_core_subset.trans ((P1.hDpos3_sub_Vext h).trans (P1.hVext_sub_W h)))
  have hSR_disj_UA2 : ∀ h : PlusHdl, Disjoint SR.closedCarrier (closure (U_A2 h)) := fun h =>
    (P1.hWh_disj_Sraw h k i₁').symm.mono_right (hUA2_cl_subW h)
  have hΔ0_gen : P1BStep2GenericCap P.orient SR.Δ0 :=
    { dp_open := fun u hu v hv hne hEq => by
        have hcore : SR.Δ0.disc.core ⟨u, hu⟩ = SR.Δ0.disc.core ⟨v, hv⟩ := by
          rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
        have hnot1 : ∀ a (ha : a ∈ ClosedD2) b (hb : b ∈ ClosedD2), a ≠ b →
            SR.Δ0.disc.core ⟨a, ha⟩ = SR.Δ0.disc.core ⟨b, hb⟩ → ‖a‖ < 1 := by
          intro a ha b hb hab hEq'
          refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp ha) fun ha1 => ?_
          let pa : attachingRegion := ⟨(⟨a, ha⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩
          have hba : SR.Δ0.disc.core ⟨a, ha⟩ = SR.b_m.map pa := SR.Δ0.disc.agrees_boundary pa
          by_cases hb1 : ‖b‖ < 1
          · exact disjoint_left.mp SR.Δ0.open_disj_bdy
              ⟨(⟨b, hb⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hb1, rfl⟩
              ⟨pa, (hEq'.symm.trans hba).symm⟩
          · have hb_eq1 : ‖b‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hb) (not_lt.mp hb1)
            let pb : attachingRegion := ⟨(⟨b, hb⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hb_eq1⟩
            have hpa_pb := SR.b_m.isEmbedding.injective (hba.symm.trans (hEq'.trans (SR.Δ0.disc.agrees_boundary pb)))
            exact hab (congrArg (fun q : attachingRegion => (q.1.1 : Euc2)) hpa_pb)
        exact ⟨hnot1 u hu v hv hne hcore, hnot1 v hv u hu hne.symm hcore.symm⟩
      transverse := fun u hu v hv hne hEq =>
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
          (SR.Δ_sign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]))
      no_triple := fun u hu v hv w hw h12 h13 => by
        by_contra hnot; push Not at hnot
        exact SR.Δ_nt ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
          (fun h => hnot.1 (congrArg Subtype.val h))
          (fun h => hnot.2.1 (congrArg Subtype.val h))
          (fun h => hnot.2.2 (congrArg Subtype.val h))
          (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
          (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
      dp_fin := SR.Δ_fin }
  -- Step D: Finite hit handle set `H_hit` & compact `(4, 6)` envelope `K_env ⊆ Ω_pre`.
  have hHitTerm_fin : {a : PlusTermIdx |
      (range (P1.cap7_pos a.1 a.2).disc.disc.core ∩ range SR.Δ0.disc.framing).Nonempty}.Finite :=
    close3A_locallyFinite_finite_inter_compact hLF_cap7 (isCompact_range SR.Δ0.disc.framing.continuous)
  let H_hit_set : Set PlusHdl := (fun a : PlusTermIdx => termHandle a.1 a.2) ''
    {a : PlusTermIdx | (range (P1.cap7_pos a.1 a.2).disc.disc.core ∩ range SR.Δ0.disc.framing).Nonempty}
  have hHhit_fin : H_hit_set.Finite := hHitTerm_fin.image _
  let H_hit : Finset PlusHdl := hHhit_fin.toFinset
  have hHhit_anchor : ∀ h ∈ H_hit,
      P1BStep3MixedChain r ε 2 5 ((P1.T6₁ h.1).collar.collarMap p1bStep3_t6_anchorCollarPt) anchor_k := by
    intro h hh
    obtain ⟨⟨l, t⟩, ⟨x, hxC, hxΔ⟩, rfl⟩ := hHhit_fin.mem_toFinset.mp hh
    exact p1bStep3_mixedChain_trans (p1bStep3_mixedChain_symm (cdxUltra3A_richCap7_mixed P1 l t x hxC))
      (hSR_mixed x (hΔ0_fr_sub_SR hxΔ))
  let K_hdl_caps (h : PlusHdl) : Set M :=
    ⋃ (t : {t : (P1.T6₁ h.1).tower.Terminal // (P1.dec₁ h.1).isPlusTerminal t = true})
      (_ : termHandle h.1 t = h), range (P1.cap7_pos h.1 t).disc.disc.core
  have hKhdl_caps_cpt (h : PlusHdl) : IsCompact (K_hdl_caps h) :=
    isCompact_iUnion fun t => isCompact_iUnion fun _ => isCompact_range (P1.cap7_pos h.1 t).disc.disc.core.continuous
  let K_hdl_h2 (h : PlusHdl) : Set M := (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support
  have hKhdl_h2_W (h : PlusHdl) : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).W := by
    have h1 : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ ((P1.dec₁ h.1).h₁ h.2.1).support :=
      congrArg Tower.support ((P1.dec₁ h.1).eq₂ h.2.1) ▸ Tower.child_subset _ h.2.2.1
    have h2 : ((P1.dec₁ h.1).h₁ h.2.1).support ⊆ (P1.T6₁ h.1).tower.support :=
      congrArg Tower.support (P1.dec₁ h.1).eq₁ ▸ Tower.child_subset _ h.2.1
    exact (h1.trans h2).trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)
  have hKhdl_h2_sub_base (h : PlusHdl) : K_hdl_h2 h ⊆ (P1.T6₁ h.1).baseCarrier := by
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : z ∈ ((P1.dec₁ h.1).h₁ h.2.1).support :=
      congrArg Tower.support ((P1.dec₁ h.1).eq₂ h.2.1) ▸ Tower.child_subset _ h.2.2.1 hz
    have hzT : z ∈ (P1.T6₁ h.1).tower.support :=
      congrArg Tower.support (P1.dec₁ h.1).eq₁ ▸ Tower.child_subset _ h.2.1 hz1
    exact Or.inl ⟨z, Or.inl hzT, rfl⟩
  have hKhdl_h2_cpt (h : PlusHdl) : IsCompact (K_hdl_h2 h) :=
    ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).compact_support.image_of_continuousOn
      ((P1.T6₁ h.1).smooth.continuousOn.mono (hKhdl_h2_W h))
  let K_env : Set M :=
    range SR.Δ0.disc.framing ∪ ⋃ h ∈ H_hit, (K_hdl_h2 h ∪ closure (U_A2 h) ∪ K_hdl_caps h)
  have hKenv_cpt : IsCompact K_env :=
    (isCompact_range SR.Δ0.disc.framing.continuous).union
      (H_hit.finite_toSet.isCompact_biUnion fun h _ =>
        ((hKhdl_h2_cpt h).union (hUA2_cpt h)).union (hKhdl_caps_cpt h))
  let Ω_46 : Set M := {x : M | P1BStep3MixedChain r ε 4 6 x anchor_k} ∩ OG.obstacleWExtᶜ
  have hΩ46_open : IsOpen Ω_46 :=
    (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) anchor_k).inter
      OG.isClosed_obstacleWExt.isOpen_compl
  have hKenv_Ω46 : K_env ⊆ Ω_46 := by
    rintro x (hxΔ | hxH)
    · exact ⟨p1bStep3_mixedChain_mono (by omega) (by omega) (hSR_mixed x (hΔ0_fr_sub_SR hxΔ)),
        disjoint_left.mp SR.Δ_obs hxΔ⟩
    · obtain ⟨h, hh, (hx2 | hxU) | hxC⟩ := mem_iUnion₂.mp hxH
      · have hxU' : x ∈ H5.U h.1 := (P1.T6₁ h.1).image_sub (image_mono (hKhdl_h2_W h) hx2)
        exact ⟨p1bStep3_mixedChain_mono (by omega) (by omega)
          (p1bStep3_mixedChain_trans (p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ h.1) hxU') (hHhit_anchor h hh)),
          H5.U_sub_ext h.1 hxU'⟩
      · have hxU' : x ∈ H5.U h.1 := P1.hWh_sub_H5U h (hUA2_cl_subW h hxU)
        exact ⟨p1bStep3_mixedChain_mono (by omega) (by omega)
          (p1bStep3_mixedChain_trans (p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ h.1) hxU') (hHhit_anchor h hh)),
          H5.U_sub_ext h.1 hxU'⟩
      · obtain ⟨t, -, hxt⟩ := mem_iUnion₂.mp hxC
        exact ⟨p1bStep3_mixedChain_mono (by omega) (by omega)
          (p1bStep3_mixedChain_trans (cdxUltra3A_richCap7_mixed P1 h.1 t x hxt) (hHhit_anchor h hh)),
          disjoint_left.mp (hCap7_obs h.1 t) hxt⟩
  obtain ⟨Ω_pre, hΩpre_o, hKenv_Ωpre, hΩpre_cpt, hΩpre_sub46⟩ :=
    close3A_exists_precompact_open hKenv_cpt hΩ46_open hKenv_Ω46
  let Ω_all : Set M := Ω_pre \ range SR.M0.disc.framing
  have hΩall_open : IsOpen Ω_all := hΩpre_o.sdiff (isCompact_range SR.M0.disc.framing.continuous).isClosed
  have hΔ0_open_Ωall : SR.Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨hKenv_Ωpre (Or.inl ⟨p, rfl⟩), ?_⟩
    rintro ⟨q, hqEq⟩
    by_cases hqo : (q.1 : Euc2) ∈ OpenD2
    · exact disjoint_left.mp SR.Δ_open_disj_M ⟨p, hp, rfl⟩ ⟨q, hqo, hqEq⟩
    · have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
      let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
      exact disjoint_left.mp SR.Δ0.open_disj_bdy ⟨p, hp, rfl⟩ ⟨qa, (hqEq.symm.trans (SR.M0.disc.agrees_boundary qa)).symm⟩
  -- Compact near-`closure Ω_pre` static obstacles:
  have hLnear_fin : {l : OG.κ | ((P1.T6₁ l).baseCarrier ∩ closure Ω_pre).Nonempty}.Finite :=
    close3A_locallyFinite_finite_inter_compact hLF_base hΩpre_cpt
  let L_near : Finset OG.κ := hLnear_fin.toFinset
  have hTnear_fin : {a : PlusTermIdx |
      (range (P1.cap7_pos a.1 a.2).disc.disc.core ∩ closure Ω_pre).Nonempty}.Finite :=
    close3A_locallyFinite_finite_inter_compact hLF_cap7 hΩpre_cpt
  let T_near : Finset PlusTermIdx := hTnear_fin.toFinset
  let T_unhit : Finset PlusTermIdx := T_near.filter fun a => termHandle a.1 a.2 ∉ H_hit
  have hUA1near_fin : {h : PlusHdl | (closure (P1.U_A1 h) ∩ closure Ω_pre).Nonempty}.Finite :=
    close3A_locallyFinite_finite_inter_compact hLF_UA1 hΩpre_cpt
  let UA1_near : Finset PlusHdl := hUA1near_fin.toFinset
  have hDpos3near_fin : {h : PlusHdl | (range (P1.D_pos3 h).disc.core ∩ closure Ω_pre).Nonempty}.Finite :=
    close3A_locallyFinite_finite_inter_compact hLF_Dpos3 hΩpre_cpt
  let Dpos3_near : Finset PlusHdl := hDpos3near_fin.toFinset
  let K_unhit_caps : Set M := ⋃ a ∈ T_unhit, range (P1.cap7_pos a.1 a.2).disc.disc.core
  let K_UA1_near : Set M := ⋃ h ∈ UA1_near, closure (P1.U_A1 h)
  let K_Dpos3_near : Set M := ⋃ h ∈ Dpos3_near, range (P1.D_pos3 h).disc.core
  have hKunhit_cpt : IsCompact K_unhit_caps :=
    T_unhit.finite_toSet.isCompact_biUnion fun a _ => isCompact_range (P1.cap7_pos a.1 a.2).disc.disc.core.continuous
  have hKUA1_cpt : IsCompact K_UA1_near :=
    UA1_near.finite_toSet.isCompact_biUnion fun h _ => P1.hUA1_cpt h
  have hKDpos3_cpt : IsCompact K_Dpos3_near :=
    Dpos3_near.finite_toSet.isCompact_biUnion fun h _ => isCompact_range (P1.D_pos3 h).disc.core.continuous
  -- Helper: any `cap7_pos` whose `termHandle ≠ h` is disjoint from `K_hdl_h2 h`.
  have hCap7_diffHdl_disj_h2 : ∀ (a : PlusTermIdx) (h : PlusHdl),
      termHandle a.1 a.2 ≠ h →
      Disjoint (range (P1.cap7_pos a.1 a.2).disc.disc.core) (K_hdl_h2 h) := by
    rintro ⟨l', t'⟩ ⟨l, j₁, j₂⟩ hne
    by_cases hll : l' = l
    · subst hll
      rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
      have hz1 : z ∈ ((P1.dec₁ l').h₁ j₁).support :=
        (congrArg Tower.support ((P1.dec₁ l').eq₂ j₁) ▸ Tower.child_subset _ j₂.1) hz
      have hzT : z ∈ (P1.T6₁ l').tower.support :=
        (congrArg Tower.support (P1.dec₁ l').eq₁ ▸ Tower.child_subset _ j₁) hz1
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : (P1.cap7_pos l' t').disc.disc.core u =
            (P1.cap7_pos l' t').disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          ((P1.cap7_pos l' t').disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hCap7_open_own l' t' u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl hzT, rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : (P1.T6₁ l').Φ z ∈ (P1.T6₁ l').Φ '' ((P1.T6₁ l').tower.terminalBoundary t'.1).support := by
          rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos l' t')]; exact hEq ▸ ⟨u, hu1, rfl⟩
        obtain ⟨w, hw, hwEq⟩ := hmem
        have hwz := (P1.T6₁ l').injective
          ((subset_union_left.trans (P1.T6₁ l').base_sub) ((P1.T6₁ l').tower.outlet_subset t'.1 hw))
          ((subset_union_left.trans (P1.T6₁ l').base_sub) hzT) hwEq
        have ha₁ : (Tower.attach (P1.dec₁ l').r₁ (P1.dec₁ l').h₁).Admissible := (P1.dec₁ l').eq₁ ▸ (P1.T6₁ l').admissible
        have hterm_int : ∀ s : (P1.T6₁ l').tower.Terminal,
            let σ := (P1.dec₁ l').terminalToSigma s
            ((P1.T6₁ l').tower.terminalBoundary s).support ⊆ ((P1.dec₁ l').h₂ σ.1.1 σ.1.2.1).interiorSupport := by
          intro s; dsimp only
          have hs_eq : s = (P1.dec₁ l').terminalToSigma.symm ((P1.dec₁ l').terminalToSigma s) :=
            ((P1.dec₁ l').terminalToSigma.symm_apply_apply s).symm
          conv_lhs => rw [hs_eq, (P1.dec₁ l').terminalBoundary_symm]
          rcases (P1.dec₁ l').terminalToSigma s with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
          have ha₂' : (Tower.attach ((P1.dec₁ l').r₂ a₁) ((P1.dec₁ l').h₂ a₁)).Admissible := (P1.dec₁ l').eq₂ a₁ ▸ ha₁.sub a₁
          have ha₃' : (Tower.attach ((P1.dec₁ l').r₃ a₁ a₂) ((P1.dec₁ l').h₃ a₁ a₂)).Admissible := (P1.dec₁ l').eq₃ a₁ a₂ ▸ ha₂'.sub a₂
          have ha₄' : (Tower.attach ((P1.dec₁ l').r₄ a₁ a₂ a₃) ((P1.dec₁ l').h₄ a₁ a₂ a₃)).Admissible := (P1.dec₁ l').eq₄ a₁ a₂ a₃ ▸ ha₃'.sub a₃
          have ha₅' : (Tower.attach ((P1.dec₁ l').r₅ a₁ a₂ a₃ a₄) ((P1.dec₁ l').h₅ a₁ a₂ a₃ a₄)).Admissible := (P1.dec₁ l').eq₅ a₁ a₂ a₃ a₄ ▸ ha₄'.sub a₄
          have ha₆' : (Tower.attach ((P1.dec₁ l').r₆ a₁ a₂ a₃ a₄ a₅) ((P1.dec₁ l').h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := (P1.dec₁ l').eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha₅'.sub a₅
          rw [(ha₆'.entry ao).framedCircle_image_eq]
          have h6 : (((P1.dec₁ l').r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ ((P1.dec₁ l').h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
            (((P1.dec₁ l').r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
              (subset_union_left.trans (congrArg Tower.interiorSupport ((P1.dec₁ l').eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
          have h5 : ((P1.dec₁ l').h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ ((P1.dec₁ l').h₄ a₁ a₂ a₃ a₄).interiorSupport :=
            congrArg Tower.interiorSupport ((P1.dec₁ l').eq₅ a₁ a₂ a₃ a₄) ▸ (((P1.dec₁ l').h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha₅'.inside a₅))
          have h4 : ((P1.dec₁ l').h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ ((P1.dec₁ l').h₃ a₁ a₂ a₃).interiorSupport :=
            congrArg Tower.interiorSupport ((P1.dec₁ l').eq₄ a₁ a₂ a₃) ▸ (((P1.dec₁ l').h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha₄'.inside a₄))
          have h3 : ((P1.dec₁ l').h₃ a₁ a₂ a₃).interiorSupport ⊆ ((P1.dec₁ l').h₂ a₁ a₂).interiorSupport :=
            congrArg Tower.interiorSupport ((P1.dec₁ l').eq₃ a₁ a₂) ▸ (((P1.dec₁ l').h₃ a₁ a₂ a₃).nostrict.trans (ha₃'.inside a₃))
          exact ((h6.trans h5).trans h4).trans h3
        have hw2 := hterm_int t'.1 hw
        dsimp only [termHandle] at hne
        by_cases h1 : ((P1.dec₁ l').terminalToSigma t'.1).1.1 = j₁
        · subst h1
          have h2ne : ((P1.dec₁ l').terminalToSigma t'.1).1.2.1 ≠ j₂.1 := by
            intro h2; apply hne
            exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext h2))))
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
          exact disjoint_left.mp (ha₁.sibling_interior_disjoint h1) hw1 (hwz ▸ hz1)
    · exact (hCap7_foreign_base l' t' l hll).mono_right (hKhdl_h2_sub_base ⟨l, j₁, j₂⟩)
  -- Step E: Enumerate `H_hit` and iterate `p1bStep3_fillTwist_clear_cap_off_handle_cap7Pos_guardBall`!
  let r_hit : ℕ := H_hit.card
  let eH : Fin r_hit ≃ H_hit := (Fintype.equivFinOfCardEq (by simp [r_hit])).symm
  let hSeq : Fin r_hit → PlusHdl := fun p => (eH p).1
  have hhSeq_inj : Injective hSeq := fun p₁ p₂ hEq => eH.injective (Subtype.ext hEq)
  have hhSeq_mem : ∀ p : Fin r_hit, hSeq p ∈ H_hit := fun p => (eH p).2
  have hLoop : ∀ n : ℕ, n ≤ r_hit →
      ∃ C_n : SmoothCap4D SR.b_m,
        C_n.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all ∧
        P1BStep2GenericCap P.orient C_n ∧
        discSelfInterSignSum P.orient C_n.disc = 0 ∧
        Disjoint (range C_n.disc.core) K_unhit_caps ∧
        Disjoint (range C_n.disc.core) K_UA1_near ∧
        Disjoint (range C_n.disc.core) K_Dpos3_near ∧
        (∀ l ∈ L_near, Disjoint (range C_n.disc.core) (P1.T6₁ l).baseCarrier) ∧
        (∀ p : Fin r_hit, p.1 < n → Disjoint (range C_n.disc.core) (K_hdl_caps (hSeq p))) ∧
        (∀ q : Fin r_hit, n ≤ q.1 → Disjoint (range C_n.disc.core) (closure (U_A2 (hSeq q)))) := by
    intro n; induction n with
    | zero =>
      intro _
      refine ⟨SR.Δ0, hΔ0_open_Ωall, hΔ0_gen, SR.Δ_bal, ?_, ?_, ?_,
        fun l _ => (hΔ0_disj_base_all l).mono_left SR.Δ0.disc.range_core_subset,
        fun _ h => (Nat.not_lt_zero _ h).elim,
        fun q _ => (hSR_disj_UA2 (hSeq q)).mono_left (SR.Δ0.disc.range_core_subset.trans hΔ0_fr_sub_SR)⟩
      · refine disjoint_iUnion₂_right.mpr fun a ha => Set.disjoint_left.mpr fun x hxC hxA => ?_
        exact (Finset.mem_filter.mp ha).2
          (hHhit_fin.mem_toFinset.mpr ⟨a, ⟨x, hxA, SR.Δ0.disc.range_core_subset hxC⟩, rfl⟩)
      · exact disjoint_iUnion₂_right.mpr fun h _ => (hΔ0_disj_UA1_all h).mono_left SR.Δ0.disc.range_core_subset
      · exact disjoint_iUnion₂_right.mpr fun h _ => (hΔ0_disj_Dpos3_all h).mono_left SR.Δ0.disc.range_core_subset
    | succ n ih =>
      intro hnle
      obtain ⟨C_n, hCn_open, hCn_gen, hCn_bal, hCn_unhit, hCn_UA1, hCn_Dpos3, hCn_base, hCn_done, hCn_futUA2⟩ :=
        ih (Nat.le_of_succ_le hnle)
      let p₀ : Fin r_hit := ⟨n, hnle⟩
      let h₀ : PlusHdl := hSeq p₀
      let l₀ : OG.κ := h₀.1
      let j₁₀ : (P1.dec₁ l₀).r₁.Outlet := h₀.2.1
      let j₂₀ : {i₂ : ((P1.dec₁ l₀).r₂ j₁₀).Outlet // (P1.dec₁ l₀).isPlus2 i₂ = true} := h₀.2.2
      let T_p0_set : Set {t : (P1.T6₁ l₀).tower.Terminal // (P1.dec₁ l₀).isPlusTerminal t = true} :=
        {t | termHandle l₀ t = h₀}
      let T_p0_fin : Finset {t : (P1.T6₁ l₀).tower.Terminal // (P1.dec₁ l₀).isPlusTerminal t = true} :=
        (Set.toFinite T_p0_set).toFinset
      let m₀ : ℕ := T_p0_fin.card
      let eT : Fin m₀ ≃ T_p0_fin := (Fintype.equivFinOfCardEq (by simp [m₀])).symm
      let tSeq : Fin m₀ → {t : (P1.T6₁ l₀).tower.Terminal // (P1.dec₁ l₀).isPlusTerminal t = true} := fun j => (eT j).1
      let sSeq : Fin m₀ → (P1.T6₁ l₀).tower.Terminal := fun j => (tSeq j).1
      have hs_inj : Injective sSeq := fun a b hEq => eT.injective (Subtype.ext (Subtype.ext hEq))
      have hs_hdl_eq : ∀ j : Fin m₀, termHandle l₀ (tSeq j) = h₀ := fun j =>
        (Set.toFinite T_p0_set).mem_toFinset.mp (eT j).2
      have hs_handle : ∀ j : Fin m₀,
          (⟨((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.1, ((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.2.1⟩ :
            Σ a₁ : (P1.dec₁ l₀).r₁.Outlet, ((P1.dec₁ l₀).r₂ a₁).Outlet) = ⟨j₁₀, j₂₀.1⟩ := by
        intro j
        have hh := hs_hdl_eq j
        have h1 : (⟨((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.1,
            ⟨((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.2.1, (tSeq j).2⟩⟩ :
            Σ a₁ : (P1.dec₁ l₀).r₁.Outlet, {i₂ : ((P1.dec₁ l₀).r₂ a₁).Outlet // (P1.dec₁ l₀).isPlus2 i₂ = true}) =
            ⟨j₁₀, j₂₀⟩ := eq_of_heq (Sigma.mk.inj hh).2
        exact congrArg
          (fun q : Σ a₁ : (P1.dec₁ l₀).r₁.Outlet,
              {i₂ : ((P1.dec₁ l₀).r₂ a₁).Outlet // (P1.dec₁ l₀).isPlus2 i₂ = true} =>
            (⟨q.1, q.2.1⟩ : Σ a₁ : (P1.dec₁ l₀).r₁.Outlet, ((P1.dec₁ l₀).r₂ a₁).Outlet)) h1
      let GSeq : ∀ j : Fin m₀, SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((P1.T6₁ l₀).tower.terminalBoundary (sSeq j)) (P1.T6₁ l₀).Φ ((P1.T6₁ l₀).D_o (sSeq j)) ((P1.T6₁ l₀).U_mod (sSeq j)) :=
        fun j => P1.cap7_pos l₀ (tSeq j)
      let K_for_base : Set M := ⋃ (l ∈ L_near) (_ : l ≠ l₀), (P1.T6₁ l).baseCarrier
      let K_done_caps : Set M := ⋃ (p : Fin r_hit) (_ : p.1 < n), K_hdl_caps (hSeq p)
      let K_fut_UA2 : Set M := ⋃ (q : Fin r_hit) (_ : n + 1 ≤ q.1), closure (U_A2 (hSeq q))
      let K_keep_n : Set M := K_unhit_caps ∪ K_UA1_near ∪ K_Dpos3_near ∪ K_for_base ∪ K_done_caps ∪ K_fut_UA2
      have hKkeep_cpt : IsCompact K_keep_n :=
        ((((hKunhit_cpt.union hKUA1_cpt).union hKDpos3_cpt).union
          (L_near.finite_toSet.isCompact_biUnion fun l _ => isCompact_iUnion fun _ => p1bStep3_t6_baseCarrier_isCompact (P1.T6₁ l))).union
          (isCompact_iUnion fun p => isCompact_iUnion fun _ => hKhdl_caps_cpt (hSeq p))).union
          (isCompact_iUnion fun q => isCompact_iUnion fun _ => hUA2_cpt (hSeq q))
      have hl0_near : l₀ ∈ L_near := by
        rw [hLnear_fin.mem_toFinset]
        have hmem_h0 : h₀ ∈ H_hit := hhSeq_mem p₀
        obtain ⟨⟨l', t'⟩, ⟨_, _, _⟩, hEqH⟩ := hHhit_fin.mem_toFinset.mp hmem_h0
        have hll : l' = l₀ := congrArg Sigma.fst hEqH
        subst hll
        let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
        let y0 : M := (P1.cap7_pos l₀ t').disc.disc.core (boundaryS1ToD2 z1)
        have hy0_bdy : y0 ∈ (P1.T6₁ l₀).Φ '' ((P1.T6₁ l₀).tower.terminalBoundary t'.1).support := by
          rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos l₀ t')]
          exact ⟨boundaryS1ToD2 z1, by simp [boundaryS1ToD2, z1, EuclideanSpace.norm_eq], rfl⟩
        have hy0_base : y0 ∈ (P1.T6₁ l₀).baseCarrier := by
          rcases hy0_bdy with ⟨z, hz, hzEq⟩
          rw [← hzEq]
          exact Or.inl ⟨z, Or.inl ((P1.T6₁ l₀).tower.outlet_subset t'.1 hz), rfl⟩
        have hy0_caps : y0 ∈ K_hdl_caps h₀ :=
          mem_iUnion₂.mpr ⟨t', hEqH, ⟨boundaryS1ToD2 z1, rfl⟩⟩
        exact ⟨y0, hy0_base, subset_closure (hKenv_Ωpre (Or.inr (mem_iUnion₂.mpr ⟨h₀, hmem_h0, Or.inr hy0_caps⟩)))⟩
      have hCn_disj_Kkeep : Disjoint (range C_n.disc.core) K_keep_n := by
        dsimp only [K_keep_n]
        simp only [disjoint_union_right]
        exact ⟨⟨⟨⟨⟨hCn_unhit, hCn_UA1⟩, hCn_Dpos3⟩,
          disjoint_iUnion₂_right.mpr fun l hl => disjoint_iUnion_right.mpr fun _ => hCn_base l hl⟩,
          disjoint_iUnion₂_right.mpr fun p hp => hCn_done p hp⟩,
          disjoint_iUnion₂_right.mpr fun q hq => hCn_futUA2 q (Nat.le_of_succ_le hq)⟩
      have hb_disj_Kkeep : Disjoint (range SR.b_m.map) K_keep_n := by
        dsimp only [K_keep_n]
        simp only [disjoint_union_right]
        exact ⟨⟨⟨⟨⟨disjoint_iUnion₂_right.mpr fun a _ => (hMVF_disj_cap7 a.1 a.2).mono_left hbm_sub_MVF,
          disjoint_iUnion₂_right.mpr fun h _ => (hSR_disj_UA1 h).mono_left (hbm_sub_MVF.trans hMVF_sub_SR)⟩,
          disjoint_iUnion₂_right.mpr fun h _ => (hSR_disj_Dpos3 h).mono_left (hbm_sub_MVF.trans hMVF_sub_SR)⟩,
          disjoint_iUnion₂_right.mpr fun l _ => disjoint_iUnion_right.mpr fun _ =>
            (hΔ0_disj_base_all l).mono_left hb_sub_Δ0fr⟩,
          disjoint_iUnion₂_right.mpr fun p _ => disjoint_iUnion₂_right.mpr fun t _ =>
            (hMVF_disj_cap7 (hSeq p).1 t).mono_left hbm_sub_MVF⟩,
          disjoint_iUnion₂_right.mpr fun q _ => (hSR_disj_UA2 (hSeq q)).mono_left (hbm_sub_MVF.trans hMVF_sub_SR)⟩
      have hG_fin_m0 : ∀ j₁ j₂ : Fin m₀,
          {p : ClosedD2 × ClosedD2 | (j₁, p.1) ≠ (j₂, p.2) ∧
            (GSeq j₁).disc.disc.core p.1 = (GSeq j₂).disc.disc.core p.2}.Finite := fun j₁ j₂ => by
        have hfin := S0.cap7_fin ⟨l₀, (P1.ePlusTerm l₀ (tSeq j₁)).1⟩ ⟨l₀, (P1.ePlusTerm l₀ (tSeq j₂)).1⟩
        refine hfin.subset fun p ⟨hne, hEq⟩ => ⟨?_, ?_⟩
        · intro hEq'
          apply hne
          have h1 := Prod.mk.inj hEq'
          have ht : tSeq j₁ = tSeq j₂ := (P1.ePlusTerm l₀).injective (Subtype.ext (eq_of_heq (Sigma.mk.inj h1.1).2))
          exact Prod.ext (hs_inj (congrArg Subtype.val ht)) h1.2
        · simpa only [GSeq, P1.hcap7_pos_core] using hEq
      have hKkeep_G_fin : ∀ j : Fin m₀, {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ K_keep_n}.Finite := by
        intro j
        have hsub_u : {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ K_keep_n} ⊆
            (⋃ a ∈ T_unhit, {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ range (P1.cap7_pos a.1 a.2).disc.disc.core}) ∪
            (⋃ (p : Fin r_hit) (_ : p.1 < n),
              ⋃ (t : {t : (P1.T6₁ (hSeq p).1).tower.Terminal // (P1.dec₁ (hSeq p).1).isPlusTerminal t = true})
                (_ : termHandle (hSeq p).1 t = hSeq p),
                {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ range (P1.cap7_pos (hSeq p).1 t).disc.disc.core}) := by
          intro u hu
          rcases hu with ((((h1 | h2) | h2b) | h3) | h4) | h5
          · obtain ⟨a, ha, hmem⟩ := mem_iUnion₂.mp h1
            exact Or.inl (mem_iUnion₂.mpr ⟨a, ha, hmem⟩)
          · exfalso
            obtain ⟨h, _, hU1⟩ := mem_iUnion₂.mp h2
            exact disjoint_left.mp (P1.hWh_disj_cap7 h l₀ (tSeq j)) ((P1.hUA1_cl_sub h hU1).1) ⟨u, rfl⟩
          · exfalso
            obtain ⟨h, _, hD3⟩ := mem_iUnion₂.mp h2b
            exact disjoint_left.mp (P1.hWh_disj_cap7 h l₀ (tSeq j))
              (P1.hVext_sub_W h (P1.hDpos3_sub_Vext h ((P1.D_pos3 h).disc.range_core_subset hD3))) ⟨u, rfl⟩
          · exfalso
            obtain ⟨l, _, hB1⟩ := mem_iUnion₂.mp h3
            obtain ⟨hne, hB⟩ := mem_iUnion.mp hB1
            exact disjoint_left.mp (hCap7_foreign_base l₀ (tSeq j) l hne.symm) ⟨u, rfl⟩ hB
          · obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h4
            obtain ⟨t, ht, hmt⟩ := mem_iUnion₂.mp hmem
            exact Or.inr (mem_iUnion₂.mpr ⟨p, hp, mem_iUnion₂.mpr ⟨t, ht, hmt⟩⟩)
          · exfalso
            obtain ⟨q, _, hU2⟩ := mem_iUnion₂.mp h5
            exact disjoint_left.mp (P1.hWh_disj_cap7 (hSeq q) l₀ (tSeq j)) (hUA2_cl_subW (hSeq q) hU2) ⟨u, rfl⟩
        have hfin_pair : ∀ (a : PlusTermIdx), termHandle a.1 a.2 ≠ h₀ →
            {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ range (P1.cap7_pos a.1 a.2).disc.disc.core}.Finite := by
          rintro ⟨la, ta⟩ hne
          have hne_idx : (⟨l₀, (P1.ePlusTerm l₀ (tSeq j)).1⟩ : Σ m, (C1.T6 m).tower.Terminal) ≠
              ⟨la, (P1.ePlusTerm la ta).1⟩ := by
            intro hEq
            have hll : la = l₀ := (congrArg Sigma.fst hEq).symm
            subst hll
            have ht : tSeq j = ta := (P1.ePlusTerm l₀).injective (Subtype.ext (eq_of_heq (Sigma.mk.inj hEq).2))
            exact hne (ht ▸ hs_hdl_eq j)
          refine ((S0.cap7_fin ⟨l₀, (P1.ePlusTerm l₀ (tSeq j)).1⟩ ⟨la, (P1.ePlusTerm la ta).1⟩).image Prod.fst).subset ?_
          rintro u ⟨w, hw⟩
          refine ⟨(u, w), ⟨fun h => hne_idx (Prod.mk.inj h).1, ?_⟩, rfl⟩
          rw [← P1.hcap7_pos_core l₀ (tSeq j) u, ← P1.hcap7_pos_core la ta w]; exact hw.symm
        refine ((T_unhit.finite_toSet.biUnion fun a ha => hfin_pair a (fun h => (Finset.mem_filter.mp ha).2 (h ▸ hhSeq_mem p₀))).union
          (finite_iUnion fun p => finite_iUnion fun hp => finite_iUnion fun t => finite_iUnion fun ht =>
            hfin_pair ⟨(hSeq p).1, t⟩ (fun h => by
              have := congrArg Fin.val (hhSeq_inj (ht.symm.trans h)); dsimp only [p₀] at this; omega))).subset hsub_u
      have hKkeep_disj_h2_sdiff : Disjoint K_keep_n
          ((P1.T6₁ l₀).Φ '' ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).support \
            (P1.T6₁ l₀).Φ '' (((P1.dec₁ l₀).r₃ j₁₀ j₂₀.1).surface.parametrization ''
              (((P1.dec₁ l₀).r₃ j₁₀ j₂₀.1).surface.sites.planeInclusion ''
                ball (cdxUltra3A_richDpos3Center P1 h₀) (r_guard h₀)))) := by
        dsimp only [K_keep_n]
        simp only [disjoint_union_left]
        refine ⟨⟨⟨⟨⟨disjoint_iUnion₂_left.mpr fun a ha =>
            (hCap7_diffHdl_disj_h2 a h₀ (fun h => (Finset.mem_filter.mp ha).2 (h ▸ hhSeq_mem p₀))).mono_right sdiff_subset,
          disjoint_iUnion₂_left.mpr fun h _ => ?_⟩,
          disjoint_iUnion₂_left.mpr fun h _ => ?_⟩,
          disjoint_iUnion₂_left.mpr fun l _ => disjoint_iUnion_left.mpr fun hne => ?_⟩,
          disjoint_iUnion₂_left.mpr fun p hp => disjoint_iUnion₂_left.mpr fun t ht =>
            (hCap7_diffHdl_disj_h2 ⟨(hSeq p).1, t⟩ h₀ (fun h => by
              have := congrArg Fin.val (hhSeq_inj (ht.symm.trans h)); dsimp only [p₀] at this; omega)).mono_right sdiff_subset⟩,
          disjoint_iUnion₂_left.mpr fun q hq => ?_⟩
        · by_cases hll : h.1 = l₀
          · refine Set.disjoint_left.mpr fun x hxU hx2 => ?_
            have hxB : x ∈ (P1.T6₁ h.1).baseCarrier := hll.symm ▸ hKhdl_h2_sub_base h₀ hx2.1
            exact (P1.hUA1_cl_sub h hxU).2 hxB
          · exact ((H5.U_pw hll).mono ((P1.hUA1_cl_sub h).trans (sdiff_subset.trans (P1.hWh_sub_H5U h)))
              ((image_mono (hKhdl_h2_W h₀)).trans (P1.T6₁ l₀).image_sub)).mono_right sdiff_subset
        · by_cases hh : h = h₀
          · subst hh
            rw [disjoint_left]; rintro y hyD ⟨hy2, hyNotB⟩
            have hyEq := cdxUltra3A_richDpos3_base_inter P1 h₀ ⟨hyD, hKhdl_h2_sub_base h₀ hy2⟩
            rw [mem_singleton_iff] at hyEq
            exact hyNotB (hyEq ▸ ⟨_, ⟨_, ⟨cdxUltra3A_richDpos3Center P1 h₀, mem_ball_self (hrg_pos h₀), rfl⟩, rfl⟩, rfl⟩)
          · exact ((P1.hWh_disj_other_h2 h h₀ hh).mono_left
              ((P1.D_pos3 h).disc.range_core_subset.trans ((P1.hDpos3_sub_Vext h).trans (P1.hVext_sub_W h)))).mono_right sdiff_subset
        · refine (Set.disjoint_left.mpr fun x hxB hx2 => ?_).mono_right sdiff_subset
          rcases hxB with hxC | hxCol
          · exact disjoint_left.mp (H5.U_pw hne) (p1bStep3_t6_chart_sub_U (P1.T6₁ l) hxC)
              ((P1.T6₁ l₀).image_sub (image_mono (hKhdl_h2_W h₀) hx2))
          · exact disjoint_left.mp (close3A_t6_collar_disj_foreign_H5U (P1.T6₁ l) hne) hxCol
              ((P1.T6₁ l₀).image_sub (image_mono (hKhdl_h2_W h₀) hx2))
        · have hne_q : hSeq q ≠ h₀ := fun h => by
            have := congrArg Fin.val (hhSeq_inj h); dsimp only [p₀] at this; omega
          exact ((P1.hWh_disj_other_h2 (hSeq q) h₀ hne_q).mono_left (hUA2_cl_subW (hSeq q))).mono_right sdiff_subset
      have hUA2_cl_disj_G : ∀ j : Fin m₀, Disjoint (closure (U_A2 h₀)) (range (GSeq j).disc.disc.core) := fun j =>
        (P1.hWh_disj_cap7 h₀ l₀ (tSeq j)).mono_left (hUA2_cl_subW h₀)
      have hUA2_disj_Kkeep : Disjoint (U_A2 h₀) K_keep_n := by
        dsimp only [K_keep_n]
        simp only [disjoint_union_right]
        refine ⟨⟨⟨⟨⟨disjoint_iUnion₂_right.mpr fun a _ =>
            (P1.hWh_disj_cap7 h₀ a.1 a.2).mono_left (subset_closure.trans (hUA2_cl_subW h₀)),
          disjoint_iUnion₂_right.mpr fun h _ => ?_⟩,
          disjoint_iUnion₂_right.mpr fun h _ => ?_⟩,
          disjoint_iUnion₂_right.mpr fun l _ => disjoint_iUnion_right.mpr fun hne => ?_⟩,
          disjoint_iUnion₂_right.mpr fun p _ => disjoint_iUnion₂_right.mpr fun t _ =>
            (P1.hWh_disj_cap7 h₀ (hSeq p).1 t).mono_left (subset_closure.trans (hUA2_cl_subW h₀))⟩,
          disjoint_iUnion₂_right.mpr fun q hq =>
            (P1.hWh_pw (show h₀ ≠ hSeq q from fun h => by
              have := congrArg Fin.val (hhSeq_inj h); dsimp only [p₀] at this; omega)).mono
              (subset_closure.trans (hUA2_cl_subW h₀)) (hUA2_cl_subW (hSeq q))⟩
        · by_cases hh : h = h₀
          · subst hh; exact (hUA2_cl_disj_UA1 h₀).mono_left subset_closure
          · exact (P1.hWh_pw (Ne.symm hh)).mono (subset_closure.trans (hUA2_cl_subW h₀))
              ((P1.hUA1_cl_sub h).trans sdiff_subset)
        · by_cases hh : h = h₀
          · subst hh; exact (hUA2_cl_disj_Dpos3 h₀).mono_left subset_closure
          · exact (P1.hWh_pw (Ne.symm hh)).mono (subset_closure.trans (hUA2_cl_subW h₀))
              ((P1.D_pos3 h).disc.range_core_subset.trans ((P1.hDpos3_sub_Vext h).trans (P1.hVext_sub_W h)))
        · have hU_H5 : U_A2 h₀ ⊆ H5.U l₀ := (subset_closure.trans (hUA2_cl_subW h₀)).trans (P1.hWh_sub_H5U h₀)
          exact Set.disjoint_left.mpr fun x hxU hxB => by
            rcases hxB with hxC | hxCol
            · exact disjoint_left.mp (H5.U_pw hne.symm) (hU_H5 hxU) (p1bStep3_t6_chart_sub_U (P1.T6₁ l) hxC)
            · exact disjoint_left.mp (close3A_t6_collar_disj_foreign_H5U (P1.T6₁ l) hne) hxCol (hU_H5 hxU)
      let Ω_W : Set M := ((P1.T6₁ l₀).Φ '' (P1.T6₁ l₀).W) ∩ Ω_all
      have hΩW_open : IsOpen Ω_W := (P1.T6₁ l₀).openV.inter hΩall_open
      have hΩW_h2 : (P1.T6₁ l₀).Φ '' ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).support ⊆ Ω_W := fun x hx =>
        ⟨image_mono (hKhdl_h2_W h₀) hx,
         hKenv_Ωpre (Or.inr (mem_iUnion₂.mpr ⟨h₀, hhSeq_mem p₀, Or.inl (Or.inl hx)⟩)),
         fun hM => disjoint_left.mp (hMVF_disj_h2 h₀) (hM0_fr_sub_MVF hM) hx⟩
      have hG_Ωall : ∀ j : Fin m₀, range (GSeq j).disc.disc.core ⊆ Ω_all := fun j x hx =>
        ⟨hKenv_Ωpre (Or.inr (mem_iUnion₂.mpr ⟨h₀, hhSeq_mem p₀, Or.inr (mem_iUnion₂.mpr ⟨tSeq j, hs_hdl_eq j, hx⟩)⟩)),
         fun hM => disjoint_left.mp (hMVF_disj_cap7 l₀ (tSeq j)) (hM0_fr_sub_MVF hM) hx⟩
      have hUA2_Ωall : U_A2 h₀ ⊆ Ω_all := fun x hx =>
        ⟨hKenv_Ωpre (Or.inr (mem_iUnion₂.mpr ⟨h₀, hhSeq_mem p₀, Or.inl (Or.inr (subset_closure hx))⟩)),
         fun hM => disjoint_left.mp (hSR_disj_UA2 h₀) (hMVF_sub_SR (hM0_fr_sub_MVF hM)) (subset_closure hx)⟩
      -- Call `p1bStep3_fillTwist_clear_cap_off_handle_cap7Pos_guardBall` (`FillTwist_04A2b`)!
      obtain ⟨C_next, hNext_open, _, hNext_gen, hNext_si, _, hNext_disj_G, hNext_disj_base0, hNext_disj_Kkeep⟩ :=
        p1bStep3_fillTwist_clear_cap_off_handle_cap7Pos_guardBall (P1.T6₁ l₀) (P1.dec₁ l₀) (hColShrunk₁ l₀)
          j₁₀ j₂₀.1 sSeq hs_inj hs_handle GSeq hG_fin_m0 (fun j => hCap7_open_own l₀ (tSeq j))
          C_n hCn_gen (hCn_base l₀ hl0_near) ((hΔ0_disj_base_all l₀).mono_left hb_sub_Δ0fr)
          (fun j => (hMVF_disj_cap7 l₀ (tSeq j)).mono_left hbm_sub_MVF)
          (hrg_pos h₀) (hBg_rem2 h₀)
          hKkeep_cpt hCn_disj_Kkeep hb_disj_Kkeep hKkeep_G_fin hKkeep_disj_h2_sdiff
          hΩall_open hG_Ωall hΩW_open hΩW_h2 (hUA2_open h₀)
          (hUA2_cl_disj_base_sdiff h₀) ((hUA2_cl_disj_Bg h₀).mono_left subset_closure)
          hUA2_cl_disj_G (hCn_futUA2 p₀ le_rfl).symm
          ((hSR_disj_UA2 h₀).symm.mono_right (hbm_sub_MVF.trans hMVF_sub_SR))
          hUA2_disj_Kkeep hΩall_open hCn_open Subset.rfl inter_subset_right hUA2_Ωall (hDS_r3 h₀)
      refine ⟨C_next, hNext_open, hNext_gen, hNext_si.trans hCn_bal,
        hNext_disj_Kkeep.mono_right (subset_union_left.trans (subset_union_left.trans
          (subset_union_left.trans (subset_union_left.trans subset_union_left)))),
        hNext_disj_Kkeep.mono_right (subset_union_right.trans (subset_union_left.trans
          (subset_union_left.trans (subset_union_left.trans subset_union_left)))),
        hNext_disj_Kkeep.mono_right (subset_union_right.trans (subset_union_left.trans
          (subset_union_left.trans subset_union_left))),
        fun l hl => ?_, fun p hp => ?_, fun q hq => ?_⟩
      · by_cases hll : l = l₀
        · subst hll; exact hNext_disj_base0
        · exact hNext_disj_Kkeep.mono_right (fun x hx =>
            Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨l, hl, mem_iUnion.mpr ⟨hll, hx⟩⟩))))
      · by_cases hlt : p.1 < n
        · exact hNext_disj_Kkeep.mono_right (fun x hx =>
            Or.inl (Or.inr (mem_iUnion₂.mpr ⟨p, hlt, hx⟩)))
        · have hpEq : p = p₀ := Fin.ext (by dsimp only [p₀]; omega)
          subst hpEq
          refine disjoint_iUnion₂_right.mpr fun t ht => ?_
          have ht_mem : t ∈ T_p0_fin := (Set.toFinite T_p0_set).mem_toFinset.mpr ht
          let j : Fin m₀ := eT.symm ⟨t, ht_mem⟩
          have hj_eq : tSeq j = t := by simp [tSeq, j]
          have hGj := hNext_disj_G j
          have hRg : range (P1.cap7_pos (hSeq p₀).1 t).disc.disc.core = range (GSeq j).disc.disc.core := by
            have h1 : ∀ a b : { t // (P1.dec₁ (hSeq p₀).1).isPlusTerminal t = true }, a = b →
                range (P1.cap7_pos (hSeq p₀).1 a).disc.disc.core = range (P1.cap7_pos (hSeq p₀).1 b).disc.disc.core := by
              rintro _ _ rfl; rfl
            exact h1 t (tSeq j) hj_eq.symm
          exact hRg.symm ▸ hGj
      · exact hNext_disj_Kkeep.mono_right (fun x hx =>
          Or.inr (mem_iUnion₂.mpr ⟨q, hq, hx⟩))
  -- Step F: Instantiate `n = r_hit` and pass `C_fin` to `cdxUltra3A_richCleanCap_of_core`!
  obtain ⟨C_fin, hCfin_open, hCfin_gen, hCfin_bal, hCfin_unhit, hCfin_UA1, hCfin_Dpos3, hCfin_base, hCfin_done, _⟩ :=
    hLoop r_hit le_rfl
  have hCfin_core_sub_clΩ : range C_fin.disc.core ⊆ closure Ω_pre := by
    rintro _ ⟨u, rfl⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · exact subset_closure (hCfin_open ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩).1
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hEq : C_fin.disc.core u = SR.b_m.map pa := C_fin.disc.agrees_boundary pa
      exact subset_closure (hKenv_Ωpre (Or.inl (hb_sub_Δ0fr ⟨pa, hEq.symm⟩)))
  have hCfin_clear : Disjoint (range C_fin.disc.core) (cdxUltra3A_richClearObstacle P1) := by
    rw [cdxUltra3A_richClearObstacle, disjoint_union_right, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨⟨disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun x hxC hxB => ?_,
      disjoint_iUnion_right.mpr fun a => Set.disjoint_left.mpr fun x hxC hxA => ?_⟩,
      disjoint_iUnion_right.mpr fun h => Set.disjoint_left.mpr fun x hxC hxU => ?_⟩,
      disjoint_iUnion_right.mpr fun h => Set.disjoint_left.mpr fun x hxC hxD => ?_⟩
    · have hl : l ∈ L_near := hLnear_fin.mem_toFinset.mpr ⟨x, hxB, hCfin_core_sub_clΩ hxC⟩
      exact disjoint_left.mp (hCfin_base l hl) hxC hxB
    · have ha : a ∈ T_near := hTnear_fin.mem_toFinset.mpr ⟨x, hxA, hCfin_core_sub_clΩ hxC⟩
      by_cases hH : termHandle a.1 a.2 ∈ H_hit
      · let p : Fin r_hit := eH.symm ⟨termHandle a.1 a.2, hH⟩
        have hp_eq : hSeq p = termHandle a.1 a.2 := by simp [hSeq, p]
        have hdp := hCfin_done p p.2
        rw [hp_eq] at hdp
        exact disjoint_left.mp hdp hxC (mem_iUnion₂.mpr ⟨a.2, rfl, hxA⟩)
      · exact disjoint_left.mp hCfin_unhit hxC
          (mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hH⟩, hxA⟩)
    · have hh : h ∈ UA1_near := hUA1near_fin.mem_toFinset.mpr ⟨x, hxU, hCfin_core_sub_clΩ hxC⟩
      exact disjoint_left.mp hCfin_UA1 hxC (mem_iUnion₂.mpr ⟨h, hh, hxU⟩)
    · have hh : h ∈ Dpos3_near := hDpos3near_fin.mem_toFinset.mpr ⟨x, hxD, hCfin_core_sub_clΩ hxC⟩
      exact disjoint_left.mp hCfin_Dpos3 hxC (mem_iUnion₂.mpr ⟨h, hh, hxD⟩)
  exact cdxUltra3A_richCleanCap_of_core P1 k i₁ C_fin hCfin_gen hCfin_bal hCfin_clear
    (hCfin_open.trans fun x hx => ⟨(hΩpre_sub46 (subset_closure hx.1)).1, hx.2⟩)

/-! ## Section 3 — `k = 2` Bug-Free Rich Step 1 & `hP1B_v3` Assembly -/

/-- **Prop. 18.1 Step 1 from `P1_rich` + `P2_rich` ONLY (`k = 2`)**! -/
theorem p1bStep3_fillTwist_step1_of_P1Rich_P2Rich
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_p181s3_step1_of_rich_pieces hP1 p1bStep3_fillTwist_clearSrawRich_uncond hP2

/-- **Frozen Pillar B `Poincare4DModern.Core.hP1B_v3` from `P1_rich` + `P2_rich` ONLY (`k = 2`)**! -/
theorem p1bStep3_fillTwist_hP1B_v3_of_P1Rich_P2Rich
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_rich_pieces hP1 p1bStep3_fillTwist_clearSrawRich_uncond hP2

end CloseP3PreRich

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_clearSrawRich_uncond
#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_step1_of_P1Rich_P2Rich
#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_hP1B_v3_of_P1Rich_P2Rich
