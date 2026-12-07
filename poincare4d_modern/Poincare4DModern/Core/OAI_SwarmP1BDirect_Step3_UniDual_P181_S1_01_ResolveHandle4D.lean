import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2C1_Stage2LiftAndConeRooms4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2B2_ResolveSingleR3Outlet4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2A_ExtSubGropeFactory4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_02B_LocalL175AndRaise4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C1B_RoomTMinus4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 1) — Part S1.01:
# Single-Handle Half-1 Resolution (`(-)`-Side Stage-6 Replacement + Height-3 Exterior `(+)`-Dual)
(`OAI_SwarmP1BDirect_Step3_UniDual_P181_S1_01_ResolveHandle4D`)

Executes literal BKKPR Proposition 18.1 Half-1 resolution on ONE Stage-2 `(+)`-handle `(i₁, i₂)`
(dual `i₂d = p1bStep3_dualStage2Outlet dec i₂`) inside open rooms `U_minus ⊆ U_room`:
1. Calls `UniEng_P181_04A2C1.p1bStep3_uniEng_build_stage2_baseLift` → `(S₂', S_B, G_A)` and
   pairwise-disjoint `r₃⁻`-outlet cone rooms `V_room x ⊆ U_minus` avoiding `r₃d, S₂', S_B, r₂, r₃⁺`;
2. Resolves every `r₃⁻`-outlet `x` via `UniEng_P181_04A2B2.p1bStep3_uniEng_resolve_single_r3_outlet`
   → mutually carrier-disjoint height-1 children `(chNeg_h1 x, chPos_h1 x)` and replacement balanced
   `(-)`-side Stage-6 stages `(V_priv_raw, stage_new, W_new, Φ_new, D_st)` inside `U_minus`;
3. Reassembles `(G_subNeg, G_subPos)` via `UniEng_P181_04A2B1.p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2`
   and builds height-2 exterior `(+)`-dual `(T_ext2, D_ext)` via
   `UniEng_P181_04A2A.p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory` avoiding the TRUE
   post-replacement core `Z_core_new := Z_Sraw_core ∪ H2d_body5 ∪ T6.Φ '' r₂.surface.image ∪ Z_newStage6`;
4. Raises `T_ext2` (`2 → 3`) via `UniEng_P181_02B.p1bStep3_uniEng_raise_height2_to_height3_local`
   producing height-3 `(T_ext, D_ext)` matching EVERY field of `P1BStep3UniDualRoomTMinusPkg` once
   `T6₁` is grafted via `CdxS1_02.cdxS1_graft_base`, while shrinking `V_priv q` off
   `T_ext.carrier ∪ range D_ext.disc.framing ∪ S₂'.toThickened.thickening`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private roomT_norm_gt_mem_planeChartSource roomT_norm_gt_mem_puncturedDisk
  roomT_extRadUnitProj_mem_torusPunctured2D roomT_Kproj_disj_r3Dual_of_torEq from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C1B_RoomTMinus4D

section S1ResolveHandle

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Small Algebraic & Grope Helpers -/

omit [SecondCountableTopology M] in
private lemma s1_01_height1_caps_sub_open_union_body
    {obs : Set M} {b : FramedDiskBoundary M obs} (H : SmoothModelGrope4D b 1) :
    H.capsCarrier ⊆ H.openCapsCarrier ∪ H.bodyCarrier := by
  intro z hz
  rcases hz with h1 | h2
  · rcases mem_iUnion.mp h1 with ⟨l, p, rfl⟩
    by_cases hp : ‖(p.1 : Euc2)‖ < 1
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, p, mem_ball_zero_iff.mpr hp, rfl⟩))
    · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
      have hb' : (H.childA l).disc.framing p ∈ Set.range (H.stage.toThickened.basisA l).map :=
        ⟨pa, ((H.childA l).disc.agrees_boundary pa).symm⟩
      exact Or.inr (Or.inl (Or.inl (H.stage.toThickened.basisA_subset l hb')))
  · rcases mem_iUnion.mp h2 with ⟨l, p, rfl⟩
    by_cases hp : ‖(p.1 : Euc2)‖ < 1
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, p, mem_ball_zero_iff.mpr hp, rfl⟩))
    · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
      have hb' : (H.childB l).disc.framing p ∈ Set.range (H.stage.toThickened.basisB l).map :=
        ⟨pa, ((H.childB l).disc.agrees_boundary pa).symm⟩
      exact Or.inr (Or.inl (Or.inl (H.stage.toThickened.basisB_subset l hb')))

omit [SecondCountableTopology M] in
private lemma s1_01_height2_caps_sub_open_union_body
    {obs : Set M} {b : FramedDiskBoundary M obs} (H : SmoothModelGrope4D b 2) :
    H.capsCarrier ⊆ H.openCapsCarrier ∪ H.bodyCarrier := by
  intro z hz
  rcases hz with h1 | h2
  · rcases mem_iUnion.mp h1 with ⟨l, hL⟩
    rcases s1_01_height1_caps_sub_open_union_body (H.childA l) hL with ho | hb
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, ho⟩))
    · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hb⟩)))
  · rcases mem_iUnion.mp h2 with ⟨l, hR⟩
    rcases s1_01_height1_caps_sub_open_union_body (H.childB l) hR with ho | hb
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, ho⟩))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, hb⟩))

omit [SecondCountableTopology M] in
private lemma s1_01_height2_caps_disj_bdy
    {obs : Set M} {b : FramedDiskBoundary M obs} (C : SmoothModelGrope4D b 2) :
    Disjoint C.capsCarrier (Set.range b.map) := by
  rw [Set.disjoint_left]; intro z hzC hmem
  rcases hzC with h1 | h2
  · rcases mem_iUnion.mp h1 with ⟨l, hL⟩
    rcases s1_01_height1_caps_sub_open_union_body (C.childA l) hL with ho | hb
    · exact Set.disjoint_left.mp (C.child_openCaps_disj_body (Sum.inl l)) ho
        (SmoothModelGrope4D.bdry_subset_bodyCarrier C hmem)
    · have h0 : z ∈ SmoothModelGrope4D.bodyCarrier (C.childA l) ∩ C.stage.toThickened.thickening :=
        ⟨hb, C.stage.toThickened.bdry_subset hmem⟩
      rw [C.childA_inter_stage l] at h0
      exact Set.disjoint_left.mp
        ((C.stage.torus_disjoint_bdry l).mono_left ((C.stage.basisA_subset_bdry l).trans sdiff_subset)) h0 hmem
  · rcases mem_iUnion.mp h2 with ⟨l, hR⟩
    rcases s1_01_height1_caps_sub_open_union_body (C.childB l) hR with ho | hb
    · exact Set.disjoint_left.mp (C.child_openCaps_disj_body (Sum.inr l)) ho
        (SmoothModelGrope4D.bdry_subset_bodyCarrier C hmem)
    · have h0 : z ∈ SmoothModelGrope4D.bodyCarrier (C.childB l) ∩ C.stage.toThickened.thickening :=
        ⟨hb, C.stage.toThickened.bdry_subset hmem⟩
      rw [C.childB_inter_stage l] at h0
      exact Set.disjoint_left.mp
        ((C.stage.torus_disjoint_bdry l).mono_left ((C.stage.basisB_subset_bdry l).trans sdiff_subset)) h0 hmem

omit [SecondCountableTopology M] in
private lemma s1_01_height3_caps_disj_bdy
    {obs : Set M} {b : FramedDiskBoundary M obs} (G : SmoothModelGrope4D b 3) :
    Disjoint G.capsCarrier (Set.range b.map) := by
  rw [Set.disjoint_left]; intro z hzC hmem
  rcases hzC with h1 | h2
  · rcases mem_iUnion.mp h1 with ⟨l, hL⟩
    rcases s1_01_height2_caps_sub_open_union_body (G.childA l) hL with ho | hb
    · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inl l)) ho
        (SmoothModelGrope4D.bdry_subset_bodyCarrier G hmem)
    · have h0 : z ∈ SmoothModelGrope4D.bodyCarrier (G.childA l) ∩ G.stage.toThickened.thickening :=
        ⟨hb, G.stage.toThickened.bdry_subset hmem⟩
      rw [G.childA_inter_stage l] at h0
      exact Set.disjoint_left.mp
        ((G.stage.torus_disjoint_bdry l).mono_left ((G.stage.basisA_subset_bdry l).trans sdiff_subset)) h0 hmem
  · rcases mem_iUnion.mp h2 with ⟨l, hR⟩
    rcases s1_01_height2_caps_sub_open_union_body (G.childB l) hR with ho | hb
    · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr l)) ho
        (SmoothModelGrope4D.bdry_subset_bodyCarrier G hmem)
    · have h0 : z ∈ SmoothModelGrope4D.bodyCarrier (G.childB l) ∩ G.stage.toThickened.thickening :=
        ⟨hb, G.stage.toThickened.bdry_subset hmem⟩
      rw [G.childB_inter_stage l] at h0
      exact Set.disjoint_left.mp
        ((G.stage.torus_disjoint_bdry l).mono_left ((G.stage.basisB_subset_bdry l).trans sdiff_subset)) h0 hmem

omit [SecondCountableTopology M] in
private lemma s1_01_child_subGrope_inter_stage
    {obs : Set M} {b : FramedDiskBoundary M obs} (G : SmoothModelGrope4D b 3)
    (x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus)
    {α ρ : ℝ} (hα : |α| ≤ gropeShiftBound 2) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) :
    have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 2)).trans (by norm_num)
    ((uniEngStageChild G x).subGrope hα hρ0 hρ32).1.carrier ∩ G.stage.toThickened.thickening ⊆
      Set.range ((Sum.elim G.stage.toThickened.basisA G.stage.toThickened.basisB x).subDisc hα16 hρ0 hρ32).map := by
  intro hα16 y ⟨hyC, hyS⟩
  let C := uniEngStageChild G x
  let bC := Sum.elim G.stage.toThickened.basisA G.stage.toThickened.basisB x
  have hC_inter : C.bodyCarrier ∩ G.stage.toThickened.thickening = Set.range bC.map := by
    cases x with
    | inl j => exact G.childA_inter_stage j
    | inr j => exact G.childB_inter_stage j
  have hC_caps_disj_S : Disjoint C.capsCarrier G.stage.toThickened.thickening := by
    rw [Set.disjoint_left]; intro z hzC hzS
    rcases s1_01_height2_caps_sub_open_union_body C hzC with ho | hb
    · cases x with
      | inl j => exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inl j)) ho (Or.inl (Or.inl hzS))
      | inr j => exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) ho (Or.inl (Or.inl hzS))
    · exact Set.disjoint_left.mp (s1_01_height2_caps_disj_bdy C) hzC (hC_inter ▸ ⟨hb, hzS⟩)
  rcases hyC with hyB | hyCaps
  · have hybC : y ∈ Set.range bC.map := hC_inter ▸ ⟨(C.subGrope hα hρ0 hρ32).2.1 hyB, hyS⟩
    exact (C.subGrope hα hρ0 hρ32).2.2.2.2 ▸ ⟨hyB, hybC⟩
  · exact (Set.disjoint_left.mp hC_caps_disj_S ((C.subGrope hα hρ0 hρ32).2.2.1 hyCaps) hyS).elim

/-- The Stage 3–5 body support inside `dec.h₂ i₁ i₂d` (everything in `h₂d` except old Stage-6). -/
def s1_01_h2dBody5Support {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂d : (dec.r₂ i₁).Outlet) : Set complexTwoSpace :=
  (dec.r₃ i₁ i₂d).support ∪
    ⋃ i₃ : (dec.r₃ i₁ i₂d).Outlet,
      ((dec.r₄ i₁ i₂d i₃).support ∪ ⋃ i₄ : (dec.r₄ i₁ i₂d i₃).Outlet, (dec.r₅ i₁ i₂d i₃ i₄).support)

private lemma s1_01_h2dBody5_sub_h2d {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂d : (dec.r₂ i₁).Outlet) :
    s1_01_h2dBody5Support dec i₁ i₂d ⊆ (dec.h₂ i₁ i₂d).support := by
  refine union_subset (dec.eq₃ i₁ i₂d ▸ Tower.stage _) (iUnion_subset fun i₃ => ?_)
  have hh3 : (dec.h₃ i₁ i₂d i₃).support ⊆ (dec.h₂ i₁ i₂d).support := dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ i₃
  refine union_subset ((dec.eq₄ i₁ i₂d i₃ ▸ Tower.stage _).trans hh3) (iUnion_subset fun i₄ => ?_)
  exact ((dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.stage _).trans (dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄)).trans hh3

private lemma s1_01_h2dBody5_isCompact {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂d : (dec.r₂ i₁).Outlet) :
    IsCompact (s1_01_h2dBody5Support dec i₁ i₂d) := by
  have : Finite (dec.r₃ i₁ i₂d).Outlet := inferInstance
  have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
  exact (dec.r₃ i₁ i₂d).compact_support.union (isCompact_iUnion fun i₃ =>
    (dec.r₄ i₁ i₂d i₃).compact_support.union (isCompact_iUnion fun i₄ => (dec.r₅ i₁ i₂d i₃ i₄).compact_support))

/-! ## Section 2 — Modular Collar, Partition, Projection, and `hOff_core` Helpers -/

private structure S1CollarGeomPkg
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv) where
  hρtor4 : B.ρ_tor < 1 / 4
  R3_in : Set M
  hR3in_cl : IsClosed R3_in
  hR3in_disj_tor : Disjoint R3_in (B.S₂'.torusMap B.j' '' modelPuncturedTorus4D)
  hr3_partition : T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
    R3_in ∪ B.S₂'.toThickened.thickening ∪ B.S_B.toThickened.coreSurface
  hSB_collar_r3 : ∀ (u : Euc2) (hu_lo : 1 - B.δ_B / 4 ≤ ‖u‖), ‖u‖ ≤ 1 →
    have hu_pos : 0 < ‖u‖ := by linarith [B.hδB8, hu_lo]
    have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    let z_u : ℂ := (1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
    z_u ∈ (dec.r₃ i₁ i₂).surface.sites.puncturedDisk ∧
    (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
    B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z_u))
  huInv_open : ∀ O : Set Euc2, IsOpen O → (∀ u ∈ O, 1 - B.δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
    IsOpen ((fun u : Euc2 =>
      if hu : ‖u‖ = 0 then (0 : ℂ) else
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
      (1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' O)
  hSB_core_clean_base : ∀ u : Euc2, 1 - B.δ_B / 4 ≤ ‖u‖ → ‖u‖ < 1 →
    B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W ∩ U_room) \
      (K_avoid_tor ∪ Z_Sraw_core ∪ T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        T6.Φ '' (dec.r₂ i₁).surface.image) ∧
    B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image
  hOff_core : ∀ (u_p v_p : Euc2), 1 - B.δ_B / 4 < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
    B.S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' (dec.r₃ i₁ i₂).surface.image

set_option maxHeartbeats 2400000 in
private lemma s1_01_build_collar_geom
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv) :
    Nonempty (S1CollarGeomPkg B) := by
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  have hi₂_ne : i₂d ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach r₂ (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  have hρtor4 : B.ρ_tor < 1 / 4 := lt_of_le_of_lt B.hρtor_le (by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hSB_collar_r3 : ∀ (u : Euc2) (hu_lo : 1 - B.δ_B / 4 ≤ ‖u‖), ‖u‖ ≤ 1 →
      have hu_pos : 0 < ‖u‖ := by linarith [B.hδB8, hu_lo]
      have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let z_u : ℂ := (1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ r₃.surface.sites.puncturedDisk ∧
      (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2)) ∧
      B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u)) := by
    intro u hu_lo hu_hi hu_pos hdir z_u
    have hrout_hi : 1 + B.Λ_c * (1 - ‖u‖) ≤ 2 := by nlinarith [B.hΛc0, B.hΛc2, B.hδB8]
    have hrout_lo : 1 ≤ 1 + B.Λ_c * (1 - ‖u‖) := by nlinarith [B.hΛc0]
    have h1m_pos : 0 < 1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖)) := by nlinarith [B.hρtor_pos, hρtor4]
    have hz_norm : ‖z_u‖ = 1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - B.ε_far < ‖z_u‖ := by rw [hz_norm]; nlinarith [B.hρtor_eq, B.hρ_far_lt, B.hρtor_pos]
    have hz_le1 : ‖z_u‖ ≤ 1 := by rw [hz_norm]; nlinarith [B.hρtor_pos]
    obtain ⟨hz_pd, hz_rem, hz_chart⟩ := B.hr3_band_sub_chart z_u hz_gt_far hz_le1
    refine ⟨hz_pd, fun hlt => hz_rem (by rw [hz_norm]; nlinarith [B.hρtor_pos]), ?_⟩
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcol := B.hSB_col p_u hu_lo
    change B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      B.S₂'.torusMap B.j' (extBasisModel4D true (collarLinMap B.Λ_c (euc2ProdToEuc4 (u, 0)))) at hcol
    rw [hcol, hz_chart]
    have hcore := p1bStep3_sub1E_oaiTorusPinched_extBasis_core B.hρtor_pos B.hρtor_le B.hΛc0 B.hΛc2 i₂.1.2 (by linarith [B.hδB8]) hu_hi
    have htor : B.S₂'.torusMap B.j' (extBasisModel4D true (collarLinMap B.Λ_c (euc2ProdToEuc4 (u, 0)))) =
        T6.Φ (r₂.surface.chart (Prod.map (r₂.surface.sites.torusInclusion i₂.1.1.1) id
          (p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1
            (match i₂.1.2 with
              | .second => extBasisModel4D true (collarLinMap B.Λ_c (euc2ProdToEuc4 (u, 0)))
              | .first => torusSwapAB4D (extBasisModel4D true (collarLinMap B.Λ_c (euc2ProdToEuc4 (u, 0)))))))) := by
      have hcl_n : ‖(euc4ToEuc2Prod (collarLinMap B.Λ_c (euc2ProdToEuc4 (u, 0)))).1‖ = 1 - B.Λ_c * (1 - ‖u‖) := by
        rw [collarLinMap_norm_fst (by simpa using hu_pos)
            (by simpa using show (0 : ℝ) < 1 - B.Λ_c * (1 - ‖u‖) by nlinarith [B.hΛc0, B.hΛc2, B.hδB8]),
          euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [B.hS2'_tor_ext true _ (by rw [hcl_n]; nlinarith [B.hΛc0, B.hΛc2, B.hδB8])
          (by rw [hcl_n]; nlinarith [B.hΛc0, B.hΛc2])]
      cases hf : i₂.1.2
      · dsimp only; simp only [Bool.not_true]
        rw [← p1bStep3_sub1E_torusSwapAB4D_extBasisTrue_core B.hΛc0 B.hΛc2 (by linarith [B.hδB8]) hu_hi, B.hS2_torEq]
      · dsimp only; rw [B.hS2_torEq]
    rw [htor, B.hlam_eq]
    cases hf : i₂.1.2 <;> (simp only [hf] at hcore ⊢; rw [hcore]; simp [HandleSites.outletChart, rotateNormal_one, z_u, B.hlam_eq]; rfl)
  obtain ⟨uInv, _, _, huInv_surj, huInv_open_raw⟩ :=
    p1bStep3A_polarCollar_homeo_props B.hρtor_pos B.hρtor_le B.hΛc0 B.hΛc2 B.hδB0 B.hδB8
  let δ_band : ℝ := B.ρ_tor * (1 + B.Λ_c * (B.δ_B / 4))
  have hδb_lt_far : δ_band < B.ε_far := by
    have hamp : 1 + B.Λ_c * (B.δ_B / 4) ≤ 2 := by nlinarith [B.hΛc0, B.hΛc2, B.hδB0, B.hδB8]
    dsimp [δ_band]; nlinarith [B.hρtor_eq, B.hρ_far_lt, B.hρtor_pos, hamp]
  let O_band_in : Set r₃.surface.sites.ambientSurface :=
    r₃.surface.sites.planeInclusion '' {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + B.ε_far}
  have hObi_open : IsOpen O_band_in := by
    have hsub_ch : {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + B.ε_far} ⊆ r₃.surface.sites.planeChartSource :=
      fun _ ⟨hz_lo, _⟩ => roomT_norm_gt_mem_planeChartSource r₃.surface.sites B.hη₃_sites (by linarith [B.hεfar_η3])
    exact (r₃.surface.sites.diffeoOn_planeInclusion.mono hsub_ch).image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  let R3_in_c : Set complexTwoSpace := r₃.surface.parametrization '' (r₃.surface.sites.surface \ O_band_in)
  have hR3in_cpt_c : IsCompact R3_in_c :=
    (r₃.surface.sites.isCompact_surface.diff hObi_open).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)
  let R3_in : Set M := T6.Φ '' R3_in_c
  have hR3in_cl : IsClosed R3_in :=
    (hR3in_cpt_c.image_of_continuousOn (T6.smooth.continuousOn.mono (by rintro _ ⟨x, hx, rfl⟩; exact hr₃_W ⟨x, hx.1, rfl⟩))).isClosed
  have hR3in_disj_tor : Disjoint R3_in (B.S₂'.torusMap B.j' '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩, rfl⟩ hy_tor
    have hy_S2 : T6.Φ (r₃.surface.parametrization x) ∈ B.S₂.toThickened.thickening := by
      rw [← B.hS2'_thick, B.S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨B.j', hy_tor⟩)
    by_cases hx_far : x ∈ B.O_band_far
    · rw [B.hObf_eq] at hx_far; rcases hx_far with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp ((r₃.surface.sites.planeInclusion_mem_surface_iff
        (roomT_norm_gt_mem_planeChartSource r₃.surface.sites B.hη₃_sites (by linarith [B.hεfar_η3]))).mp hx_s)
      have hz_n_in : ‖z‖ ≤ 1 - δ_band := by
        by_contra hgt; push Not at hgt; exact hx_nO ⟨z, ⟨hgt, by linarith [B.hεfar_pos]⟩, rfl⟩
      have hch := (B.hr3_band_sub_chart z hz_lo hz_le1).2.2
      rw [hch, HandleSites.outletChart_base] at hy_S2
      have hgen_pt : i₂.1.2.coordinateCircle (radialDirection z) ∈ puncturedTorus :=
        axes_subset_puncturedTorus (coordinateCircle_axes i₂.1.2 (radialDirection z))
      have hnorm_w : ‖((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ = 1 - ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        cases i₂.1.2
        · simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z‖)]
        · simp only [TorusFactor.signedDistance, neg_sub]
          rw [abs_of_nonpos (by linarith : ‖z‖ - 1 ≤ 0)]; ring
      have hle_tor := B.hS2_torNorm _ _ hgen_pt (by simpa [HandleSites.generatingCircle] using hy_S2)
        (by rw [hnorm_w]; linarith [B.hεfar_pos, B.hεfar_t2])
      rw [hnorm_w] at hle_tor
      have hpos : 0 < B.Λ_c * (B.δ_B / 4) := by have := B.hΛc0; have := B.hδB0; positivity
      dsimp [δ_band] at hz_n_in; nlinarith [B.hρtor_pos, hpos]
    · have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * B.ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * B.ρ_r3far)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [B.hρ_r3far_lt])))
      rcases B.hS2_tube hy_S2 with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (B.htube2_sub ⟨B.hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw, B.hρ_tube0])⟩).2
      have hzx := T6.injective (hr₃_W ⟨x, hx_s, rfl⟩) hz'W hEq'.symm
      exact Set.disjoint_left.mp B.hSep_r3far ⟨x, ⟨hx_s, hx_far⟩, rfl⟩ (hzx ▸ hsub hz')
  have hr3_partition : T6.Φ '' r₃.surface.image ⊆ R3_in ∪ B.S₂'.toThickened.thickening ∪ B.S_B.toThickened.coreSurface := by
    rintro _ ⟨_, ⟨x, hx_s, rfl⟩, rfl⟩
    by_cases hx_in : x ∈ O_band_in
    · rcases hx_in with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp ((r₃.surface.sites.planeInclusion_mem_surface_iff
        (roomT_norm_gt_mem_planeChartSource r₃.surface.sites B.hη₃_sites (by linarith [B.hεfar_η3]))).mp hx_s)
      by_cases hz_tor : 1 - B.ρ_tor ≤ ‖z‖
      · left; right; rw [B.hS2'_thick, B.S₂.thickening_eq]; right; refine mem_iUnion.mpr ⟨B.j, ?_⟩
        obtain ⟨z_m, hz_m, hz_eq⟩ := p1bStep3_sub1E_outlet_innerBand_mem_modelTorus B.hρtor_pos B.hρtor_le i₂.1.2 hz_tor hz_le1
        refine ⟨z_m, hz_m, ?_⟩
        rw [B.hS2_torEq, B.hlam_eq, (B.hr3_band_sub_chart z (by linarith) hz_le1).2.2]
        simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq, hz_eq]
      · push Not at hz_tor; right
        obtain ⟨hu_lo, hu_hi, hu_eq⟩ := huInv_surj z hz_lo hz_tor
        set u := uInv z
        have hu_ne : ‖u‖ ≠ 0 := by linarith [B.hδB8]
        have hu_ne_z : u ≠ 0 := norm_ne_zero_iff.mp hu_ne
        have hcol := (hSB_collar_r3 u hu_lo.le hu_hi.le).2.2
        have hzu : (1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖))) •
            (p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm
              ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [B.hδB8]), inv_mul_cancel₀ hu_ne])⟩)).val = z := by
          rw [B.hlam_eq]; simpa [dite_eq_right hu_ne_z, Complex.real_smul] using hu_eq
        rw [hzu] at hcol; rw [← hcol, B.S_B.coreSurface_eq]; left
        let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hp_punc : p_u ∈ puncturedDiscBase B.S_B.toThickened.genus B.S_B.genus_pos := fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter B.S_B.genus_pos l hlt.le; linarith [B.hδB8]
        exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨hp_punc, rfl⟩, rfl⟩, rfl⟩
    · left; left; exact ⟨_, ⟨x, ⟨hx_s, hx_in⟩, rfl⟩, rfl⟩
  have hSB_core_clean_base : ∀ u : Euc2, 1 - B.δ_B / 4 ≤ ‖u‖ → ‖u‖ < 1 →
      B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W ∩ U_room) \
        (K_avoid_tor ∪ Z_Sraw_core ∪ T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' r₂.surface.image) ∧
      B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ T6.Φ '' r₃.surface.image := fun u hu_lo hu_hi => by
    obtain ⟨hz_pd, _, hcol⟩ := hSB_collar_r3 u hu_lo hu_hi.le
    rw [hcol]
    set z_u : ℂ := (1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [B.hδB8]),
            inv_mul_cancel₀ (by linarith [B.hδB8])])⟩)).val
    have hamp_le2 : 1 + B.Λ_c * (1 - ‖u‖) ≤ 2 := by nlinarith [B.hΛc0, B.hΛc2, B.hδB8]
    have h1m_pos : 0 < 1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖)) := by nlinarith [B.hρtor_pos, hρtor4]
    have hz_norm : ‖z_u‖ = 1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - B.ε_far < ‖z_u‖ := by rw [hz_norm]; nlinarith [B.hρtor_eq, B.hρ_far_lt, B.hρtor_pos]
    have hz_lt1 : ‖z_u‖ < 1 := by
      have hpos : 0 < 1 + B.Λ_c * (1 - ‖u‖) := by nlinarith [B.hΛc0, hu_hi]
      rw [hz_norm]; nlinarith [B.hρtor_pos, hpos]
    have hch := (B.hr3_band_sub_chart z_u hz_gt_far hz_lt1.le).2.2
    have hwn : ‖((i₂.1.2.signedDistance (1 - ‖z_u‖) : ℝ) : ℂ)‖ ≤ 2 * B.ρ_tor := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have : |i₂.1.2.signedDistance (1 - ‖z_u‖)| = 1 - ‖z_u‖ := by
        cases i₂.1.2
        · simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z_u‖)]
        · simp only [TorusFactor.signedDistance, neg_sub]
          rw [abs_of_nonpos (by linarith : ‖z_u‖ - 1 ≤ 0)]; ring
      rw [this, hz_norm]; nlinarith [B.hρtor_pos, hamp_le2]
    have hmem_nK := B.hρnK_sub ⟨(r₂.surface.sites.generatingCircle i₂.1.1.1 i₂.1.2 (radialDirection z_u), _),
      ⟨⟨i₂.1.2.coordinateCircle (radialDirection z_u),
        axes_subset_puncturedTorus (coordinateCircle_axes _ _), rfl⟩, mem_closedBall_zero_iff.mpr hwn⟩, rfl⟩
    have hcoord_core : i₂.1.2.coordinateCircle (radialDirection z_u) ∈ (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ := by
      have h0 := p1bStep3_uniEng_outletCoord_mem_Tcore i₂.1.2 (radialDirection z_u) (s := 0) (by norm_num)
      simpa [TorusFactor.outletCoordinates, TorusFactor.coordinateCircle, circleParam_zero, radialDirection_at] using h0
    have hmem_sraw := B.hρsraw_sub ⟨(r₂.surface.sites.generatingCircle i₂.1.1.1 i₂.1.2 (radialDirection z_u), _),
      ⟨⟨i₂.1.2.coordinateCircle (radialDirection z_u), hcoord_core, rfl⟩, mem_closedBall_zero_iff.mpr hwn⟩, rfl⟩
    have hpt_r3 : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ r₃.surface.image :=
      ⟨r₃.surface.sites.planeInclusion z_u, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩
    have hpt_W : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ T6.W := hr₃_W hpt_r3
    refine ⟨⟨⟨⟨_, hpt_W, rfl⟩, by rw [hch, HandleSites.outletChart_base]; exact hmem_nK.2.1⟩, ?_⟩, ⟨_, hpt_r3, rfl⟩⟩
    rintro (((hK | hSr) | hH2d) | hR2)
    · rw [hch, HandleSites.outletChart_base] at hK; exact hmem_nK.2.2 hK
    · rw [hch, HandleSites.outletChart_base] at hSr; exact hmem_sraw.2 hSr
    · have hint : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ (dec.h₂ i₁ i₂).interiorSupport := by
        refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body hpt_r3), fun hb => ?_⟩
        rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb
        rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
        have hpl : r₃.surface.parametrization (r₃.surface.sites.planeInclusion w.1) =
            r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) := by
          have h0 : r₃.surface.chart (r₃.surface.sites.planeInclusion w.1, w.2) = _ := hEq; rwa [hw2] at h0
        have heq_p := r₃.surface.embeddingOn_parametrization.injOn
          (r₃.surface.sites.plane_mem_surface (B.hr3_band_sub_chart w.1 (by linarith [B.hεfar_pos]) hw1.le).1)
          (r₃.surface.sites.plane_mem_surface hz_pd) hpl
        have heq_z := r₃.surface.sites.diffeoOn_planeInclusion.injOn
          (r₃.surface.sites.puncturedDisk_subset_chart (B.hr3_band_sub_chart w.1 (by linarith [B.hεfar_pos]) hw1.le).1)
          (r₃.surface.sites.puncturedDisk_subset_chart hz_pd) heq_p
        rw [← heq_z, hw1] at hz_lt1; exact lt_irrefl _ hz_lt1
      rcases hH2d with ⟨x, hx, hEq⟩
      exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂_ne.symm) hint (T6.injective (hh2d_W hx) hpt_W hEq ▸ hx)
    · have hint : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ (dec.h₂ i₁ i₂).interiorSupport := by
        refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body hpt_r3), fun hb => ?_⟩
        rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb
        rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
        have hpl : r₃.surface.parametrization (r₃.surface.sites.planeInclusion w.1) =
            r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) := by
          have h0 : r₃.surface.chart (r₃.surface.sites.planeInclusion w.1, w.2) = _ := hEq; rwa [hw2] at h0
        have heq_p := r₃.surface.embeddingOn_parametrization.injOn
          (r₃.surface.sites.plane_mem_surface (B.hr3_band_sub_chart w.1 (by linarith [B.hεfar_pos]) hw1.le).1)
          (r₃.surface.sites.plane_mem_surface hz_pd) hpl
        have heq_z := r₃.surface.sites.diffeoOn_planeInclusion.injOn
          (r₃.surface.sites.puncturedDisk_subset_chart (B.hr3_band_sub_chart w.1 (by linarith [B.hεfar_pos]) hw1.le).1)
          (r₃.surface.sites.puncturedDisk_subset_chart hz_pd) heq_p
        rw [← heq_z, hw1] at hz_lt1; exact lt_irrefl _ hz_lt1
      rcases hR2 with ⟨x, hx, hEq⟩
      exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hint (T6.injective (hr₂_W hx) hpt_W hEq ▸ r₂.body hx)
  have hOff_core : ∀ (u_p v_p : Euc2), 1 - B.δ_B / 4 < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
      B.S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' r₃.surface.image := by
    rintro u_p v_p hup_lo hup_hi hvp_le hvp_ne ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
    let p_in : StandardHandle := (⟨u_p, mem_closedBall_zero_iff.mpr hup_hi.le⟩, ⟨v_p, mem_closedBall_zero_iff.mpr hvp_le⟩)
    have hcol_p := B.hSB_col p_in (by dsimp [p_in]; exact hup_lo.le)
    change B.S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) =
      B.S₂'.torusMap B.j' (extBasisModel4D true (collarLinMap B.Λ_c (euc2ProdToEuc4 (u_p, v_p)))) at hcol_p
    rw [hcol_p] at hEq_s
    have hup_pos : 0 < ‖u_p‖ := by linarith only [hup_lo, B.hδB8]
    let dir : Euc2 := ‖u_p‖⁻¹ • u_p
    have hdir1 : ‖dir‖ = 1 := by
      dsimp only [dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hup_pos, inv_mul_cancel₀ hup_pos.ne']
    let r_cl : ℝ := 1 - B.Λ_c * (1 - ‖u_p‖)
    have hrcl_pos : 0 < r_cl := by dsimp [r_cl]; nlinarith only [B.hΛc0, B.hΛc2, hup_lo, hup_hi, B.hδB8]
    have hrcl_lt2 : r_cl < 2 := by dsimp [r_cl]; nlinarith only [B.hΛc0, hup_hi]
    have hcl_eq : collarLinMap B.Λ_c (euc2ProdToEuc4 (u_p, v_p)) = euc2ProdToEuc4 (r_cl • dir, v_p) := by
      unfold collarLinMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only [r_cl, dir]; rw [smul_smul]
    have hcl_n : ‖(euc4ToEuc2Prod (collarLinMap B.Λ_c (euc2ProdToEuc4 (u_p, v_p)))).1‖ = r_cl := by
      rw [hcl_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrcl_pos.le, hdir1, mul_one]
    let amp : ℝ := 2 - r_cl
    have hamp_pos : 0 < amp := by dsimp [amp, r_cl]; nlinarith only [B.hΛc0, hup_hi]
    have hamp_lt2 : amp < 2 := by dsimp [amp, r_cl]; nlinarith only [B.hΛc0, B.hΛc2, hup_lo, B.hδB8]
    let cross : Euc2 := rotAngle2D (v_p 0 / 8) torusAntiE0
    have hcross1 : ‖cross‖ = 1 := by dsimp [cross]; rw [norm_rotAngle2D, p1bStep3_norm_torusAntiE0]
    have hv0_le : |v_p 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_p 0).trans hvp_le
    have hv1_le : |v_p 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_p 1).trans hvp_le
    have hcross_dist : (1 / 16 : ℝ) ≤ ‖cross - torusBaseE0‖ ^ 2 := by
      have hcos_pos : 0 < Real.cos (v_p 0 / 8) := Real.cos_pos_of_mem_Ioo (abs_lt.mp (by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.two_le_pi]))
      have hsq : ‖cross - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos (v_p 0 / 8) := by
        rw [euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, cross, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsc := Real.sin_sq_add_cos_sq (v_p 0 / 8); nlinarith
      linarith
    let side : Bool := match i₂.1.2 with | .first => false | .second => true
    have htor_step : B.S₂'.torusMap B.j' (extBasisModel4D true (collarLinMap B.Λ_c (euc2ProdToEuc4 (u_p, v_p)))) =
        T6.Φ (r₂.surface.chart (Prod.map (r₂.surface.sites.torusInclusion i₂.1.1.1) id
          (p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1
            (extBasisModel4D side (collarLinMap B.Λ_c (euc2ProdToEuc4 (u_p, v_p))))))) := by
      rw [B.hS2'_tor_ext true _ (by rw [hcl_n]; exact hrcl_pos) (by rw [hcl_n]; exact hrcl_lt2)]
      cases hf : i₂.1.2 <;> simp [side, hf, B.hS2_torEq, r₂]
    rw [htor_step] at hEq_s
    set outp := p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1
      (extBasisModel4D side (collarLinMap B.Λ_c (euc2ProdToEuc4 (u_p, v_p))))
    have hout_props : outp.1 ∈ puncturedTorus ∧ ‖outp.2‖ ≤ 2 * B.ρ_tor ∧
        (outp.2.im = 0 → v_p 1 = 0) ∧
        (∀ ζ : unitCircle, outp.1 = i₂.1.2.coordinateCircle ζ → v_p 0 = 0) := by
      have hpinch_cross : ∀ (h1 : p1bStep3_pinchBridgeCircle B.lam_tor
            (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) = 1), v_p 0 = 0 := by
        intro h1
        have h1' : p1bStep3_pinchBridgeCircle B.lam_tor
            (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) = circleParam 0 := by
          rwa [circleParam_zero]
        have hbr := congrArg oaiCircleBridge_A9 (h1'.trans (p1bStep3_sub1E_pinchBridgeCircle_antiE0 B.lam_tor).symm)
        rw [p1bStep3_oaiCircleBridge_apply_pinchBridge, p1bStep3_oaiCircleBridge_apply_pinchBridge] at hbr
        have hbr_eq : circlePinchMap B.lam_tor cross = circlePinchMap B.lam_tor torusAntiE0 := by simpa using hbr
        have hcp : (circlePinchMap B.lam_tor cross) 1 = (circlePinchMap B.lam_tor torusAntiE0) 1 :=
          congrArg (fun q : Euc2 => q 1) hbr_eq
        have hv0_bd : |(1 / 8 : ℝ) * v_p 0| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
        have hcp_lhs : (circlePinchMap B.lam_tor cross) 1 = -Real.sin (B.lam_tor * ((1 / 8 : ℝ) * v_p 0)) := by
          have hcr : cross = rotAngle2D ((1 / 8 : ℝ) * v_p 0) torusAntiE0 := by dsimp [cross]; ring_nf
          rw [hcr, circlePinchMap_rotAntiE0 B.lam_tor hv0_bd, rotAngle2D_torusAntiE0]; simp [Matrix.cons_val_one]
        have hcp_rhs : (circlePinchMap B.lam_tor torusAntiE0) 1 = 0 := by
          have h0 : torusAntiE0 = rotAngle2D 0 torusAntiE0 := by simp [rotAngle2D_zero]
          rw [h0, circlePinchMap_rotAntiE0 B.lam_tor (by norm_num : |(0 : ℝ)| ≤ 1 / 4), mul_zero, rotAngle2D_zero]
          simp [torusAntiE0, Matrix.cons_val_one]
        rw [hcp_lhs, hcp_rhs] at hcp
        have hsin0 : Real.sin (B.lam_tor * ((1 / 8 : ℝ) * v_p 0)) = 0 := by linarith
        have harg_lt : |B.lam_tor * ((1 / 8 : ℝ) * v_p 0)| < Real.pi := by
          rw [abs_mul, abs_of_pos B.hlam0]
          have h1 := mul_le_mul B.hlam1.le hv0_bd (abs_nonneg _) zero_le_one
          linarith [Real.two_le_pi]
        have harg0 : B.lam_tor * ((1 / 8 : ℝ) * v_p 0) = 0 := by
          rcases lt_trichotomy (B.lam_tor * ((1 / 8 : ℝ) * v_p 0)) 0 with hlt | heq | hgt
          · exfalso; have := Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [(abs_lt.mp harg_lt).1]); linarith
          · exact heq
          · exfalso; have := Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp harg_lt).2; linarith
        have h8 : (1 / 8 : ℝ) * v_p 0 = 0 := (mul_eq_zero.mp harg0).resolve_left B.hlam0.ne'
        linarith
      have hsin8_zero : Real.sin (v_p 1 / 8) = 0 → v_p 1 = 0 := fun hs0 => by
        have hlt_pi : |v_p 1 / 8| < Real.pi := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.two_le_pi]
        have h8 : v_p 1 / 8 = 0 := by
          rcases lt_trichotomy (v_p 1 / 8) 0 with hlt | heq | hgt
          · exfalso; have := Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [(abs_lt.mp hlt_pi).1]); linarith
          · exact heq
          · exfalso; have := Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp hlt_pi).2; linarith
        linarith
      cases hf : i₂.1.2
      · have hside_eq : side = false := by simp [side, hf]
        have hv_lt : ‖amp • rotAngle2D (v_p 1 / 8) torusBaseE0‖ < 2 := by
          rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, p1bStep3_norm_torusBaseE0, mul_one]; exact hamp_lt2
        have hinv := torusThickMap_wide_inv_ext hdir1 hcross1 hv_lt
        have hout_eq : outp =
            ((p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩),
              p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩)),
             B.ρ_tor • euc2ToComplex_A9 (amp • rotAngle2D (v_p 1 / 8) torusBaseE0)) := by
          dsimp only [outp]; rw [hside_eq, hcl_eq]
          simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4,
            norm_smul, Real.norm_of_nonneg hrcl_pos.le, hdir1, mul_one, Bool.false_eq_true, ↓reduceIte]
          rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul]
          unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap p1bStep3_normalSign
          rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2]; dsimp only
          rw [dite_eq_left hdir1, dite_eq_left hcross1]; refine Prod.ext rfl ?_
          apply Complex.ext <;> simp [euc2ToComplex_A9]
        have hpt_mem : outp.1 ∈ puncturedTorus := by
          have hq : (⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩, ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) ∈ torusPunctured2D :=
            by dsimp [torusPunctured2D]; nlinarith [sq_nonneg ‖dir - torusBaseE0‖, hcross_dist]
          have h0 := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus (ρ := B.ρ_tor) (sgn := 1) B.hlam0 B.hlam1.le hq
            ⟨0, mem_closedBall_self zero_le_one⟩
          have heq1 : (p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap dir cross 0)).1 = outp.1 := by
            rw [hout_eq]; dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
            rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hdir1 hcross1 (by simp)]
          rwa [heq1] at h0
        refine ⟨hpt_mem, ?_, ?_, fun ζ hζ => ?_⟩
        · rw [hout_eq]; dsimp only
          rw [norm_smul, Real.norm_of_nonneg B.hρtor_pos.le, LinearIsometryEquiv.norm_map]; nlinarith [B.hρtor_pos, hv_lt]
        · rw [hout_eq]; dsimp only; intro him
          have hsin0 : B.ρ_tor * (amp * Real.sin (v_p 1 / 8)) = 0 := by
            simpa [euc2ToComplex_A9, rotAngle2D_torusBaseE0, Matrix.cons_val_one, mul_assoc] using him
          exact hsin8_zero ((mul_eq_zero.mp ((mul_eq_zero.mp hsin0).resolve_left B.hρtor_pos.ne')).resolve_left hamp_pos.ne')
        · rw [hout_eq] at hζ
          exact hpinch_cross (by simpa [TorusFactor.coordinateCircle, TorusFactor.permute] using congrArg Prod.snd hζ)
      · have hside_eq : side = true := by simp [side, hf]
        have hv_lt : ‖amp • rotAngle2D (v_p 1 / 8) torusAntiE0‖ < 2 := by
          rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, p1bStep3_norm_torusAntiE0, mul_one]; exact hamp_lt2
        have hinv := torusThickMap_wide_inv_ext hcross1 hdir1 hv_lt
        have hout_eq : outp =
            ((p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩),
              p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩)),
             B.ρ_tor • euc2ToComplex_A9 (amp • rotAngle2D (v_p 1 / 8) torusAntiE0)) := by
          dsimp only [outp]; rw [hside_eq, hcl_eq]
          simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4,
            norm_smul, Real.norm_of_nonneg hrcl_pos.le, hdir1, mul_one, ↓reduceIte]
          rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul]
          unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap p1bStep3_normalSign
          rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2]; dsimp only
          rw [dite_eq_left hcross1, dite_eq_left hdir1]; refine Prod.ext rfl ?_
          apply Complex.ext <;> simp [euc2ToComplex_A9]
        have hpt_mem : outp.1 ∈ puncturedTorus := by
          have hq : (⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩, ⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩) ∈ torusPunctured2D :=
            by dsimp [torusPunctured2D]; nlinarith [sq_nonneg ‖dir - torusBaseE0‖, hcross_dist]
          have h0 := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus (ρ := B.ρ_tor) (sgn := 1) B.hlam0 B.hlam1.le hq
            ⟨0, mem_closedBall_self zero_le_one⟩
          have heq1 : (p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap cross dir 0)).1 = outp.1 := by
            rw [hout_eq]; dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
            rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hcross1 hdir1 (by simp)]
          rwa [heq1] at h0
        refine ⟨hpt_mem, ?_, ?_, fun ζ hζ => ?_⟩
        · rw [hout_eq]; dsimp only
          rw [norm_smul, Real.norm_of_nonneg B.hρtor_pos.le, LinearIsometryEquiv.norm_map]; nlinarith [B.hρtor_pos, hv_lt]
        · rw [hout_eq]; dsimp only; intro him
          have hsin0 : -(B.ρ_tor * (amp * Real.sin (v_p 1 / 8))) = 0 := by
            simpa [euc2ToComplex_A9, rotAngle2D_torusAntiE0, Matrix.cons_val_one, mul_assoc] using him
          exact hsin8_zero ((mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : B.ρ_tor * (amp * Real.sin (v_p 1 / 8)) = 0)).resolve_left B.hρtor_pos.ne')).resolve_left hamp_pos.ne')
        · rw [hout_eq] at hζ
          exact hpinch_cross (by simpa [TorusFactor.coordinateCircle, TorusFactor.permute] using congrArg Prod.fst hζ)
    obtain ⟨hout_pt, hout_norm, hout_im, hout_v0⟩ := hout_props
    have hs1 := B.htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 outp.1, outp.2))
      ⟨B.hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 outp.1 hout_pt),
       mem_ball_zero_iff.mpr (by linarith [B.hρtor_eq, B.hρ_tube0, B.hρ0])⟩
    have hzx := T6.injective (hr₃_W ⟨s, hs, rfl⟩) hs1.2 hEq_s
    by_cases hs_far : s ∈ B.O_band_far
    · rw [B.hObf_eq] at hs_far; rcases hs_far with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp ((r₃.surface.sites.planeInclusion_mem_surface_iff
        (roomT_norm_gt_mem_planeChartSource r₃.surface.sites B.hη₃_sites (by linarith [B.hεfar_η3]))).mp hs)
      have hch := (B.hr3_band_sub_chart z hz_lo hz_le1).2.2
      rw [hch, HandleSites.outletChart_base] at hzx
      have hgen_pt : i₂.1.2.coordinateCircle (radialDirection z) ∈ puncturedTorus :=
        axes_subset_puncturedTorus (coordinateCircle_axes i₂.1.2 (radialDirection z))
      have hwn_lt : ‖((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < B.ρ_tube0 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : |i₂.1.2.signedDistance (1 - ‖z‖)| = 1 - ‖z‖ := by
          cases i₂.1.2
          · simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z‖)]
          · simp only [TorusFactor.signedDistance, neg_sub]
            rw [abs_of_nonpos (by linarith : ‖z‖ - 1 ≤ 0)]; ring
        rw [this]; linarith [B.hεfar_t0, B.hρt0_pos]
      have hs2 := B.htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 (i₂.1.2.coordinateCircle (radialDirection z)),
          ((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)))
        ⟨B.hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ hgen_pt), mem_ball_zero_iff.mpr hwn_lt⟩
      have hpair := B.e_r2.injOn hs2.1 hs1.1 (by rw [congrFun B.he_eq2, congrFun B.he_eq2]; exact hzx)
      have hv1_0 : v_p 1 = 0 := hout_im (by
        have hw := congrArg (fun q : r₂.surface.sites.ambientSurface × ℂ => q.2.im) hpair
        simpa using hw.symm)
      have ht_eq : outp.1 = i₂.1.2.coordinateCircle (radialDirection z) :=
        (r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).injOn
          (puncturedTorus_subset_chart hout_pt) (puncturedTorus_subset_chart hgen_pt)
          (congrArg Prod.fst hpair).symm
      have hv0_0 : v_p 0 = 0 := hout_v0 (radialDirection z) ht_eq
      exact hvp_ne (by ext i; fin_cases i <;> assumption)
    · exact Set.disjoint_left.mp B.hSep_r3far ⟨s, ⟨hs, hs_far⟩, rfl⟩
        (hzx ▸ ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 outp.1, outp.2),
          ⟨r₂.surface.sites.torus_mem_surface i₂.1.1.2 outp.1 hout_pt,
           mem_closedBall_zero_iff.mpr (by linarith [B.hρtor_eq, B.hρ_r3far_lt, B.hρ0])⟩, rfl⟩)
  exact ⟨{
    hρtor4 := hρtor4, R3_in := R3_in, hR3in_cl := hR3in_cl
    hR3in_disj_tor := hR3in_disj_tor, hr3_partition := hr3_partition
    hSB_collar_r3 := hSB_collar_r3
    huInv_open := by rw [B.hlam_eq]; exact huInv_open_raw
    hSB_core_clean_base := hSB_core_clean_base, hOff_core := hOff_core }⟩

set_option maxHeartbeats 1600000 in
private lemma s1_01_h2d_r2_disj_proj
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    {α_ext ρ_ext : ℝ} (hαext0 : 0 < α_ext) (hαext16 : α_ext ≤ 1 / 16)
    (hρext0 : 0 < ρ_ext) (hρext_sin : ρ_ext ≤ Real.sin α_ext / 8) (hρext32 : ρ_ext ≤ 1 / 32) :
    let K_proj := B.S₂'.torusMap B.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    K_proj ⊆ B.S₂.toThickened.thickening ∧
    Disjoint (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
      T6.Φ '' (dec.r₂ i₁).surface.image) K_proj := by
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let r₂ := dec.r₂ i₁
  let r₃d := dec.r₃ i₁ i₂d
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach r₂ (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  have hKproj_sub_S2 : B.S₂'.torusMap B.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ B.S₂.toThickened.thickening := by
    rintro _ ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    rw [← B.hS2'_thick, B.S₂'.thickening_eq]; right; refine mem_iUnion.mpr ⟨B.j', _, ?_, rfl⟩
    rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 hρext_sin h1 h2 h3]
    let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    let θ : BoundaryS1 := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)])⟩
    let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
    let φ : BoundaryS1 := ⟨rotAngle2D φ_a torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, p1bStep3_norm_torusAntiE0])⟩
    let wv : ClosedD2 := ⟨rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, p1bStep3_norm_torusBaseE0])⟩
    exact ⟨((θ, φ), wv), ⟨roomT_extRadUnitProj_mem_torusPunctured2D hαext0 hαext16 hρext0 hρext32 h1 h2 h3, trivial⟩, rfl⟩
  have hRdual_split : ∀ y ∈ T6.Φ '' r₃d.surface.image,
      y ∉ B.S₂.toThickened.thickening ∨
      ∃ z_d : ℂ, 1 - B.ρ_tube0 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
        y = T6.Φ (r₂.surface.chart (r₂.surface.sites.outletChart i₂.1.1.1 (p1bStep3_swapFactor i₂.1.2) 1 (z_d, 0))) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxb : x ∈ (dec.h₂ i₁ i₂d).support := by rw [dec.eq₃ i₁ i₂d]; exact Tower.stage _ (r₃d.body hx)
    rcases B.hKhdin_split x hxb with hIn | ⟨z_d, hlo, hhi, hEq⟩
    · left; intro hyS
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * B.ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * B.ρ_hdin)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [B.hρ_hdin_lt])))
      rcases B.hS2_tube hyS with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (B.htube2_sub ⟨B.hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw, B.hρ_tube0])⟩).2
      exact Set.disjoint_left.mp B.hSep_hdin hIn (T6.injective (hh2d_W hxb) hz'W hEq'.symm ▸ hsub hz')
    · right
      have h1 : 1 - B.ε_gd / 2 < ‖z_d‖ := by
        linarith [min_le_left (B.ε_gd / 2) (B.η₃d / 2), min_le_left (min (B.ε_gd / 2) (B.η₃d / 2)) (B.ρ_tube0 / 2)]
      have h2 : 1 - B.ρ_tube0 < ‖z_d‖ := by
        linarith [min_le_right (min (B.ε_gd / 2) (B.η₃d / 2)) (B.ρ_tube0 / 2), B.hρt0_pos]
      have hrad1 : ‖(radialDirection z_d).val‖ = 1 := unitSphere.unit _
      have hz_V : (z_d, (0 : ℂ)) ∈ B.V_gd := B.hVgd_thick (Metric.mem_thickening_iff.mpr
        ⟨((radialDirection z_d).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          have hsub : z_d - (radialDirection z_d).val = (‖z_d‖ - 1) • (radialDirection z_d).val := by
            rw [sub_smul, one_smul, scale_radialDirection z_d]
          rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
          linarith [B.hεgd_pos]⟩)
      have hEq2 := B.hVgd_eq (z_d, 0) hz_V
      rw [B.hOut2d_eq] at hEq2
      exact ⟨z_d, h2, hhi, by rw [hEq, hEq2]; rfl⟩
  have hKproj_r3d := roomT_Kproj_disj_r3Dual_of_torEq r₂.surface r₃d.surface T6.injective
    B.he_eq2 B.hsurf2_sub B.htube2_sub i₂.1.1 i₂.1.2 B.S₂ B.S₂' B.j B.j' B.hρtor_pos B.hρtor_le
    (by linarith [B.hρtor_eq, B.hρ_tube0, B.hρ0]) (fun z => by rw [B.hS2_torEq z, B.hlam_eq])
    B.hS2'_tor_eq hRdual_split hαext0 hαext16 hρext0 hρext_sin
  refine ⟨hKproj_sub_S2, Disjoint.union_left ?_ ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hyP
    rcases B.hKhdin_split x hx with hIn | ⟨z_d, hlo, hhi, hEq⟩
    · have hyS := hKproj_sub_S2 hyP
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * B.ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * B.ρ_hdin)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [B.hρ_hdin_lt])))
      rcases B.hS2_tube hyS with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (B.htube2_sub ⟨B.hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw, B.hρ_tube0])⟩).2
      exact Set.disjoint_left.mp B.hSep_hdin hIn (T6.injective (hh2d_W hx) hz'W hEq'.symm ▸ hsub hz')
    · have hx_r3d : x ∈ r₃d.surface.image := by
        have hle : min (min (B.ε_gd / 2) (B.η₃d / 2)) (B.ρ_tube0 / 2) ≤ B.η₃d / 2 :=
          (min_le_left _ _).trans (min_le_right _ _)
        have hz_pd := roomT_norm_gt_mem_puncturedDisk r₃d.surface.sites B.hη₃d_sites (by linarith) hhi
        rw [hEq, dec.eq₃ i₁ i₂d]
        exact ⟨r₃d.surface.sites.planeInclusion z_d, r₃d.surface.sites.plane_mem_surface hz_pd, rfl⟩
      exact Set.disjoint_left.mp hKproj_r3d ⟨x, hx_r3d, rfl⟩ hyP
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨w, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, hEq⟩
    rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 hρext_sin h1 h2 h3] at hEq
    let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    let θ : Euc2 := ‖u‖⁻¹ • u
    let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
    let φ : Euc2 := rotAngle2D φ_a torusAntiE0
    let wv : Euc2 := rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0
    have hθ1 : ‖θ‖ = 1 := by dsimp [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
    have hφ1 : ‖φ‖ = 1 := by dsimp [φ]; rw [norm_rotAngle2D, p1bStep3_norm_torusAntiE0]
    have hwv1 : ‖wv‖ = 1 := by dsimp [wv]; rw [norm_rotAngle2D, p1bStep3_norm_torusBaseE0]
    have hq_pt := roomT_extRadUnitProj_mem_torusPunctured2D hαext0 hαext16 hρext0 hρext32 h1 h2 h3
    have hS2_eq : ∃ (t : twoTorus) (wc : ℂ), t ∈ puncturedTorus ∧ ‖wc‖ = B.ρ_tor ∧
        B.S₂'.torusMap B.j' (torusThickMap θ φ wv) =
          T6.Φ (r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc)) := by
      rw [B.hS2'_tor_eq]
      cases hf : i₂.1.2
      · simp only; rw [p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith), B.hS2_torEq]
        let wv' : ClosedD2 := ⟨-wv, mem_closedBall_zero_iff.mpr (by rw [norm_neg]; exact hwv1.le)⟩
        have hwv'1 : ‖wv'.1‖ = 1 := by dsimp [wv']; rw [norm_neg]; exact hwv1
        have hq' : (⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩, ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩) ∈ torusPunctured2D := by
          change (1 / 16 : ℝ) ≤ ‖φ - torusBaseE0‖ ^ 2 + ‖θ - torusBaseE0‖ ^ 2
          change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 at hq_pt; linarith
        refine ⟨(p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap φ θ wv'.1)).1,
          (p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap φ θ wv'.1)).2,
          p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus B.hlam0 B.hlam1.le hq' wv', ?_, rfl⟩
        dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
        rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hφ1 hθ1 hwv'1.le]
        simp only [p1bStep3_normalSign, one_mul, Complex.eta]
        rw [norm_smul, Real.norm_of_nonneg B.hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv'1, mul_one]
      · simp only; rw [B.hS2_torEq]
        refine ⟨(p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap θ φ wv)).1,
          (p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap θ φ wv)).2,
          p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus B.hlam0 B.hlam1.le hq_pt ⟨wv, mem_closedBall_zero_iff.mpr hwv1.le⟩, ?_, rfl⟩
        dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
        rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ1 hφ1 hwv1.le]
        simp only [p1bStep3_normalSign, one_mul, Complex.eta]
        rw [norm_smul, Real.norm_of_nonneg B.hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv1, mul_one]
    obtain ⟨t, wc, ht, hwc_norm, htor_eq⟩ := hS2_eq
    rw [htor_eq] at hEq
    have hs1 := B.htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc))
      ⟨B.hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht),
       mem_ball_zero_iff.mpr (by rw [hwc_norm]; linarith [B.hρtor_eq, B.hρ_tube0, B.hρ0])⟩
    have hs2 := B.htube2_sub (a := (s, 0)) ⟨B.hsurf2_sub hs, mem_ball_self B.hρt0_pos⟩
    have hpair := B.e_r2.injOn hs1.1 hs2.1 (by rw [congrFun B.he_eq2, congrFun B.he_eq2]; exact T6.injective hs1.2 hs2.2 hEq)
    have hw0 : wc = 0 := congrArg Prod.snd hpair
    rw [hw0, norm_zero] at hwc_norm; linarith [B.hρtor_pos]

/-! ## Section 3 — Single-Handle Half-1 Resolution Output Package & Main Theorem -/

/-- Flat per-outlet Stage-6 replacement bundle (avoids deep `∧`-tuple projections). -/
private structure S1RawOutEntry
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    (V_room_x Z_avoid_x : Set M)
    (chNeg_car chPos_car : Set M)
    (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
    (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet)
    (i₅ : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet)
    (U_priv_q : Set complexTwoSpace) where
  V_priv : Set M
  stage_new : TowerStage .partiallyCapped
  W_new : Set complexTwoSpace
  Φ_new : complexTwoSpace → M
  D_st : stage_new.Outlet → ambientSelfMap
  hV_open : IsOpen V_priv
  hV_sub : V_priv ⊆ V_room_x \ (Z_avoid_x ∪ chNeg_car ∪ chPos_car ∪
    T6.Φ '' ((dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).support ∪
      ⋃ a₄, (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ a₄).support))
  hW_open : IsOpen W_new
  hS_W : stage_new.support ⊆ W_new
  hS_U : stage_new.interiorSupport ⊆ U_priv_q
  hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_new W_new
  hΦ_inj : InjOn Φ_new W_new
  hΦ_bij : ∀ y ∈ W_new, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_new y) ∘ Φ_new) y)
  hΦ_Vroom : Φ_new '' W_new ⊆ V_room_x
  hΦ_int_V : Φ_new '' stage_new.interiorSupport ⊆ V_priv
  hΦ_germ : Φ_new =ᶠ[𝓝ˢ ((dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).outletCircle i₅).support] T6.Φ
  hS_germ : SameBoundaryGerm stage_new.surface.attachingBoundary.chart
    ((dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).outletCircle i₅).chart
  hD_dif : ∀ o, DiffeoOn (D_st o) (zeroSlice closedUnitDisk)
  hD_germ : ∀ o, SameBoundaryGerm (D_st o) (stage_new.outletCircle o).chart
  hD_U : ∀ o, D_st o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv_q
  hD_avoid : ∀ o, Disjoint (D_st o '' zeroSlice (ball (0 : ℂ) 1)) stage_new.support
  hD_pw : Pairwise fun o₁ o₂ =>
    Disjoint (D_st o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st o₂ '' zeroSlice (ball (0 : ℂ) 1))

private def s1_01_castRawOutEntry
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {V_room_x Z_avoid_x : Set M}
    {U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace}
    {bN bP : FramedDiskBoundary M OG.obstacleWExt}
    {chN : SmoothModelGrope4D bN 2} {chP : SmoothModelGrope4D bP 2}
    {o₁ o₂ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet}
    (ho : o₁ = o₂)
    (O : UniEngSingleR3OutletOut (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) o₁)
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) o₁) T6.Φ V_room_x Z_avoid_x (U_priv o₁) chN chP)
    (j₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) o₂).Outlet)
    (j₅ : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) o₂ j₄).Outlet) :
    S1RawOutEntry (T6 := T6) (dec := dec) (i₁ := i₁) (i₂ := i₂)
      V_room_x Z_avoid_x O.chNeg_h1.carrier O.chPos_h1.carrier
      o₂ j₄ j₅ (U_priv o₂ j₄ j₅) := by
  subst ho
  exact {
    V_priv := O.V_priv ⟨j₄, j₅⟩, stage_new := O.stage_new ⟨j₄, j₅⟩
    W_new := O.W_new ⟨j₄, j₅⟩, Φ_new := O.Φ_new ⟨j₄, j₅⟩, D_st := O.D_st ⟨j₄, j₅⟩
    hV_open := O.hVpriv_open _, hV_sub := O.hVpriv_sub _, hW_open := O.hWn_open _
    hS_W := O.hSn_sub_W _, hS_U := O.hSn_int_U _, hΦ_cd := O.hΦn_cd _
    hΦ_inj := O.hΦn_inj _, hΦ_bij := O.hΦn_bij _, hΦ_Vroom := O.hΦn_Vroom _
    hΦ_int_V := O.hΦn_int_V _, hΦ_germ := O.hΦn_germ _, hS_germ := O.hSn_germ _
    hD_dif := O.hDst_dif _, hD_germ := O.hDst_germ _, hD_U := O.hDst_in_U _
    hD_avoid := O.hDst_avoid _, hD_pw := O.hDst_pw _ }

private lemma s1_01_castRawOutEntry_Vpriv
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {V_room_x Z_avoid_x : Set M}
    {U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace}
    {bN bP : FramedDiskBoundary M OG.obstacleWExt}
    {chN : SmoothModelGrope4D bN 2} {chP : SmoothModelGrope4D bP 2}
    {o₁ o₂ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet}
    (ho : o₁ = o₂)
    (O : UniEngSingleR3OutletOut (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) o₁)
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) o₁) T6.Φ V_room_x Z_avoid_x (U_priv o₁) chN chP)
    (j₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) o₂).Outlet)
    (j₅ : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) o₂ j₄).Outlet) :
    (s1_01_castRawOutEntry ho O j₄ j₅).V_priv =
      O.V_priv (Equiv.cast (by rw [ho])
        (⟨j₄, j₅⟩ : Σ j₄' : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) o₂).Outlet,
          (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) o₂ j₄').Outlet)) := by
  subst ho; rfl

/-- Bundled single-handle Half-1 resolution output for Prop. 18.1 Step 1:
- balanced `(-)`-side Stage-6 replacements `(V_priv, stage_new, W_new, Φ_new, D_st)` inside `U_minus`;
- height-3 exterior `(+)`-dual `(T_ext, D_ext)` & Stage-2/3 collar geometry `(S₂', j', S_B)`
  matching EVERY field of `P1BStep3UniDualRoomTMinusPkg (T6₁ k) (dec₁ k)` verbatim once `T6₁` is grafted! -/
structure UniDualS1ResolvedHandlePkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (U_room U_minus K_avoid_tor Z_Sraw_core : Set M)
    (K_priv : Set complexTwoSpace)
    (U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace) where
  -- (A) Replacement balanced `(-)`-side Stage-6 stages inside `U_minus`:
  V_priv : (Σ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
    (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
    (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet) → Set M
  stage_new : (Σ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
    (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
    (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet) → TowerStage .partiallyCapped
  W_new : (Σ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
    (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
    (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet) → Set complexTwoSpace
  Φ_new : (Σ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
    (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
    (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet) → complexTwoSpace → M
  D_st : ∀ q : (Σ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
    (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
    (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet),
    (stage_new q).Outlet → ambientSelfMap
  -- (B) Height-3 exterior `(+)`-dual `(T_ext, D_ext)` & Stage-2/3 collar geometry:
  b₂' : FramedDiskBoundary M OG.obstacleWExt
  S₂' : SmoothModelSurfaceStage4D b₂'
  j' : Fin S₂'.toThickened.genus
  S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j')
  Λ_c : ℝ
  ρ_tor : ℝ
  lam_tor : ℝ
  α_ext : ℝ
  ρ_ext : ℝ
  δ_B : ℝ
  ε_ext : ℝ
  δ_B' : ℝ
  b_ext : FramedDiskBoundary M OG.obstacleWExt
  T_ext : SmoothModelGrope4D b_ext 3
  D_ext : SmoothCap4D b_ext
  hΛc0 : 0 < Λ_c
  hΛc2 : Λ_c ≤ 1 / 2
  hρtor0 : 0 < ρ_tor
  hρtor4 : ρ_tor < 1 / 4
  hlam0 : 0 < lam_tor
  hlam1 : lam_tor < 1
  hρext0 : 0 < ρ_ext
  hρext32 : ρ_ext ≤ 1 / 32
  hδB0 : 0 < δ_B
  hδB8 : δ_B ≤ 1 / 8
  hε0 : 0 < ε_ext
  hδB'0 : 0 < δ_B'
  hδB'4 : δ_B' ≤ δ_B / 4
  hεΛ : ε_ext / Λ_c ≤ δ_B'
  hText_car_clean : T_ext.carrier ⊆ U_room \
    (((K_avoid_tor ∪ Z_Sraw_core) ∪
      ((T6.Φ '' s1_01_h2dBody5Support dec i₁ (p1bStep3_dualStage2Outlet dec i₂) ∪
        ⋃ q, Φ_new q '' (stage_new q).support) ∪ T6.Φ '' (dec.r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening ∪ T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hText_inter_D : T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing = Set.range b_ext.map
  hText_caps_disj_D : Disjoint T_ext.capsCarrier (Set.range D_ext.disc.framing)
  hDext_injOn : InjOn D_ext.disc.framing univ
  hDext_clean : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W ∩ U_room) \
    (((K_avoid_tor ∪ Z_Sraw_core) ∪
      ((T6.Φ '' s1_01_h2dBody5Support dec i₁ (p1bStep3_dualStage2Outlet dec i₂) ∪
        ⋃ q, Φ_new q '' (stage_new q).support) ∪ T6.Φ '' (dec.r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening)
  hDext_r3_to_SB : ∀ y ∈ Set.range D_ext.disc.framing,
    y ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image → y ∈ S_B.toThickened.coreSurface
  hDext_formula : ∀ p : StandardHandle,
    D_ext.disc.framing p = S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (handleToEuc4 p)))
  hDext_hits : ∀ (s : ℝ) (hs : |s| ≤ 1 / 8),
    let sC : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs)⟩
    let u_h : Euc2 := extMeridHitPt ε_ext Λ_c ρ_ext s
    1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
    D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, sC) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
    (∀ (w : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
      D_ext.disc.framing (w, sC) = y → w = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
    IsManifoldTransverseAt 4
      (fun x : Euc2 => S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
        (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h
  hSB_collar_r3 : ∀ (u : Euc2) (hu_lo : 1 - δ_B / 4 ≤ ‖u‖), ‖u‖ ≤ 1 →
    have hu_pos : 0 < ‖u‖ := by linarith [hδB8, hu_lo]
    have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
    z_u ∈ (dec.r₃ i₁ i₂).surface.sites.puncturedDisk ∧
    (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z_u))
  hSB_core_clean : ∀ u : Euc2, 1 - δ_B' < ‖u‖ → ‖u‖ < 1 →
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W ∩ U_room) \
      ((K_avoid_tor ∪ Z_Sraw_core) ∪
        ((T6.Φ '' s1_01_h2dBody5Support dec i₁ (p1bStep3_dualStage2Outlet dec i₂) ∪
          ⋃ q, Φ_new q '' (stage_new q).support) ∪ T6.Φ '' (dec.r₂ i₁).surface.image))
  huInv_open : ∀ O : Set Euc2, IsOpen O → (∀ u ∈ O, 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
    IsOpen ((fun u : Euc2 =>
      if hu : ‖u‖ = 0 then (0 : ℂ) else
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
      (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' O)
  hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
    S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' (dec.r₃ i₁ i₂).surface.image
  hS2'_disj_Kpriv : Disjoint S₂'.toThickened.thickening (T6.Φ '' K_priv)
  -- (C) Stage-6 replacement properties (for `CdxS1_02.CdxS1GraftInput`):
  hVpriv_open : ∀ q, IsOpen (V_priv q)
  hVpriv_sub_Uminus : ∀ q, V_priv q ⊆ U_minus
  hVpriv_disj_r345 : ∀ q, Disjoint (V_priv q) (T6.Φ '' s1_01_h2dBody5Support dec i₁ (p1bStep3_dualStage2Outlet dec i₂))
  hVpriv_disj_dual : ∀ q,
    Disjoint (V_priv q) (T_ext.carrier ∪ Set.range D_ext.disc.framing ∪ S₂'.toThickened.thickening)
  hVpriv_pw : Pairwise fun q₁ q₂ => Disjoint (V_priv q₁) (V_priv q₂)
  hWn_open : ∀ q, IsOpen (W_new q)
  hSn_sub_W : ∀ q, (stage_new q).support ⊆ W_new q
  hSn_int_U : ∀ q, (stage_new q).interiorSupport ⊆ U_priv q.1 q.2.1 q.2.2
  hΦn_cd : ∀ q, ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_new q) (W_new q)
  hΦn_inj : ∀ q, InjOn (Φ_new q) (W_new q)
  hΦn_bij : ∀ q, ∀ y ∈ W_new q, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_new q y) ∘ Φ_new q) y)
  hΦn_Uminus : ∀ q, Φ_new q '' W_new q ⊆ U_minus
  hΦn_int_V : ∀ q, Φ_new q '' (stage_new q).interiorSupport ⊆ V_priv q
  hΦn_germ : ∀ q, Φ_new q =ᶠ[𝓝ˢ ((dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) q.1 q.2.1).outletCircle q.2.2).support] T6.Φ
  hSn_germ : ∀ q, SameBoundaryGerm (stage_new q).surface.attachingBoundary.chart
    ((dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) q.1 q.2.1).outletCircle q.2.2).chart
  hDst_dif : ∀ q o, DiffeoOn (D_st q o) (zeroSlice closedUnitDisk)
  hDst_germ : ∀ q o, SameBoundaryGerm (D_st q o) ((stage_new q).outletCircle o).chart
  hDst_in_U : ∀ q o, D_st q o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv q.1 q.2.1 q.2.2
  hDst_avoid : ∀ q o, Disjoint (D_st q o '' zeroSlice (ball (0 : ℂ) 1)) (stage_new q).support
  hDst_pw : ∀ q, Pairwise fun o₁ o₂ =>
    Disjoint (D_st q o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st q o₂ '' zeroSlice (ball (0 : ℂ) 1))

set_option maxHeartbeats 3200000 in
/-- **Single-Handle Prop. 18.1 Half-1 Resolver from Pre-Built `UniEngStage2BaseLiftPkg`**
(`p1bStep3_uniDual_s1_resolve_from_baseLift`): given any `B : UniEngStage2BaseLiftPkg` (e.g. from
`CdxUltra3A_08.cdxUltra3A_guarded_stage2_lift` or `p1bStep3_uniEng_build_stage2_baseLift`),
produces replacement balanced `(-)`-side Stage-6 stages AND a height-3 exterior `(+)`-dual
`(T_ext, D_ext)` completely avoiding `K_avoid_tor ∪ Z_Sraw_core ∪ H2d_body5 ∪ r₂ ∪ Z_newStage6 ∪ S₂'`! -/
theorem p1bStep3_uniDual_s1_resolve_from_baseLift
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    (hUroom_o : IsOpen U_room)
    (hUroom_obs : Disjoint U_room OG.obstacleWExt)
    (hUminus_sub : U_minus ⊆ U_room)
    (hUminus_h2d : T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ⊆ U_minus)
    (hKtor_cl : IsClosed K_avoid_tor)
    (hKtor_disj_Uminus : Disjoint K_avoid_tor U_minus)
    (hZSraw_cl : IsClosed Z_Sraw_core)
    (hZSraw_disj_Uminus : Disjoint Z_Sraw_core U_minus)
    (U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace)
    (hUpriv_o : ∀ i₃ i₄ i₅, IsOpen (U_priv i₃ i₄ i₅))
    (hUpriv_disj_r45 : ∀ i₃ i₄ i₅, Disjoint (U_priv i₃ i₄ i₅)
      ((dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).support ∪
        ⋃ i₄', (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄').support))
    (hUpriv_pw : ∀ i₃, Pairwise fun q₁ q₂ : (Σ i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet,
        (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet) =>
      Disjoint (U_priv i₃ q₁.1 q₁.2) (U_priv i₃ q₂.1 q₂.2))
    (D_parent : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → ambientSelfMap)
    (hDpar_dif : ∀ i₃ i₄ i₅, DiffeoOn (D_parent i₃ i₄ i₅) (zeroSlice closedUnitDisk))
    (hDpar_germ : ∀ i₃ i₄ i₅, SameBoundaryGerm (D_parent i₃ i₄ i₅)
      ((dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).outletCircle i₅).chart)
    (hDpar_in_Upriv : ∀ i₃ i₄ i₅, D_parent i₃ i₄ i₅ '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv i₃ i₄ i₅) :
    Nonempty (UniDualS1ResolvedHandlePkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv U_priv) := by
  classical
  let i₂d : (dec.r₂ i₁).Outlet := p1bStep3_dualStage2Outlet dec i₂
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  let r₃d := dec.r₃ i₁ i₂d
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃d : (Tower.attach r₃d (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach r₂ (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  -- Step 1: Build Stage-2/3 collar geometry from `B`!
  obtain ⟨CG⟩ := s1_01_build_collar_geom B
  -- Step 2: Fix exterior linking parameters `(α_ext, ρ_ext)` and resolve every `r₃⁻`-outlet `x` via `04A2B2`!
  let α_ext : ℝ := gropeShiftBound 3
  have hαext0 : 0 < α_ext := by dsimp [α_ext, gropeShiftBound]; positivity
  have hαext_gb : |α_ext| ≤ gropeShiftBound 3 := by rw [abs_of_pos hαext0]
  have hnegα_gb : |-α_ext| ≤ gropeShiftBound 3 := by rw [abs_neg]; exact hαext_gb
  have hαext16 : α_ext ≤ 1 / 16 := (gropeShiftBound_le_200 3).trans (by norm_num)
  have hsin_α_pos : 0 < Real.sin α_ext := Real.sin_pos_of_pos_of_lt_pi hαext0 (by linarith [Real.two_le_pi])
  let ρ_ext : ℝ := min (Real.sin α_ext / 16) (1 / 64)
  have hρext0 : 0 < ρ_ext := lt_min (by positivity) (by norm_num)
  have hρext_sin : ρ_ext ≤ Real.sin α_ext / 8 := (min_le_left _ _).trans (by linarith)
  have hρext32 : ρ_ext ≤ 1 / 32 := (min_le_right _ _).trans (by norm_num)
  let θ₀ : ℝ := Real.arcsin (8 * α_ext)
  have h8α_pos : 0 < 8 * α_ext := by positivity
  have h8α_le1 : 8 * α_ext ≤ 1 := by linarith [gropeShiftBound_le_200 3]
  have hθ₀_pos : 0 < θ₀ := Real.arcsin_pos.mpr h8α_pos
  have hsin_θ₀ : Real.sin θ₀ = 8 * α_ext := Real.sin_arcsin (by linarith) h8α_le1
  have hθ₀_ge : 8 * α_ext ≤ θ₀ := by have h1 := Real.sin_le hθ₀_pos.le; linarith
  have hρext_sinθ : ρ_ext ≤ |Real.sin θ₀| / 4 := by
    rw [hsin_θ₀, abs_of_pos h8α_pos]
    have h1 : ρ_ext ≤ Real.sin α_ext / 16 := min_le_left _ _
    have h2 : Real.sin α_ext ≤ α_ext := Real.sin_le hαext0.le
    linarith
  have hsep_θ : 5 * ρ_ext ≤ 2 * θ₀ := by
    have h1 : ρ_ext ≤ Real.sin α_ext / 16 := min_le_left _ _
    have h2 : Real.sin α_ext ≤ α_ext := Real.sin_le hαext0.le
    linarith
  let Idx3 := Fin B.G_A.stage.toThickened.genus ⊕ Fin B.G_A.stage.toThickened.genus
  let α_neg_x : Idx3 → ℝ := fun x => match x with
    | Sum.inl _ => Real.arcsin (8 * (-α_ext))
    | Sum.inr _ => -Real.arcsin (8 * (-α_ext))
  let α_pos_x : Idx3 → ℝ := fun x => match x with
    | Sum.inl _ => Real.arcsin (8 * α_ext)
    | Sum.inr _ => -Real.arcsin (8 * α_ext)
  have hαneg_eq_θ : ∀ x : Idx3, |α_neg_x x| = θ₀ := fun x => by
    cases x with
    | inl _ => dsimp [α_neg_x, θ₀]; rw [mul_neg, Real.arcsin_neg, abs_neg, abs_of_pos hθ₀_pos]
    | inr _ => dsimp [α_neg_x, θ₀]; rw [mul_neg, Real.arcsin_neg, neg_neg, abs_of_pos hθ₀_pos]
  have hαpos_eq_θ : ∀ x : Idx3, |α_pos_x x| = θ₀ := fun x => by
    cases x with
    | inl _ => dsimp [α_pos_x, θ₀]; rw [abs_of_pos hθ₀_pos]
    | inr _ => dsimp [α_pos_x, θ₀]; rw [abs_neg, abs_of_pos hθ₀_pos]
  have hαneg_gb : ∀ x : Idx3, |α_neg_x x| ≤ gropeShiftBound 2 := fun x => by
    cases x with
    | inl _ => exact abs_arcsin_eight_le_gropeShiftBound hnegα_gb
    | inr _ => dsimp [α_neg_x]; rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hnegα_gb
  have hαpos_gb : ∀ x : Idx3, |α_pos_x x| ≤ gropeShiftBound 2 := fun x => by
    cases x with
    | inl _ => exact abs_arcsin_eight_le_gropeShiftBound hαext_gb
    | inr _ => dsimp [α_pos_x]; rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hαext_gb
  have hαneg_16 : ∀ x : Idx3, |α_neg_x x| ≤ 1 / 16 := fun x =>
    ((hαneg_gb x).trans (gropeShiftBound_le_200 2)).trans (by norm_num)
  have hαpos_16 : ∀ x : Idx3, |α_pos_x x| ≤ 1 / 16 := fun x =>
    ((hαpos_gb x).trans (gropeShiftBound_le_200 2)).trans (by norm_num)
  have hα_sep_x : ∀ x : Idx3, 5 * ρ_ext ≤ |α_neg_x x - α_pos_x x| := fun x => by
    cases x with
    | inl _ =>
      dsimp only [α_neg_x, α_pos_x]; rw [mul_neg, Real.arcsin_neg]
      have h : -θ₀ - θ₀ = -(2 * θ₀) := by ring
      change 5 * ρ_ext ≤ |-θ₀ - θ₀|; rw [h, abs_neg, abs_of_pos (by positivity)]; exact hsep_θ
    | inr _ =>
      dsimp only [α_neg_x, α_pos_x]; rw [mul_neg, Real.arcsin_neg, neg_neg]
      have h : θ₀ - -θ₀ = 2 * θ₀ := by ring
      change 5 * ρ_ext ≤ |θ₀ - -θ₀|; rw [h, abs_of_pos (by positivity)]; exact hsep_θ
  let b_child (x : Idx3) : FramedDiskBoundary M OG.obstacleWExt :=
    Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
  let bNeg (x : Idx3) : FramedDiskBoundary M OG.obstacleWExt := (b_child x).subDisc (hαneg_16 x) hρext0 hρext32
  let bPos (x : Idx3) : FramedDiskBoundary M OG.obstacleWExt := (b_child x).subDisc (hαpos_16 x) hρext0 hρext32
  let chNeg (x : Idx3) : SmoothModelGrope4D (bNeg x) 2 := ((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).1
  let chPos (x : Idx3) : SmoothModelGrope4D (bPos x) 2 := ((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).1
  let CovNeg : Set M := uniEngShiftedStageCover B.G_A hnegα_gb hρext0 hρext32
  let CovPos : Set M := uniEngShiftedStageCover B.G_A hαext_gb hρext0 hρext32
  let Z_avoid_x (x : Idx3) : Set M :=
    K_avoid_tor ∪ Z_Sraw_core ∪ CovNeg ∪ CovPos ∪ Set.range (bNeg x).map ∪ Set.range (bPos x).map
  have hCovNeg_cpt : IsCompact CovNeg := isCompact_uniEngShiftedStageCover B.G_A hnegα_gb hρext0 hρext32
  have hCovPos_cpt : IsCompact CovPos := isCompact_uniEngShiftedStageCover B.G_A hαext_gb hρext0 hρext32
  have hCov_disj_h3 : Disjoint (CovNeg ∪ CovPos) (⋃ o : r₃d.Outlet, T6.Φ '' (dec.h₃ i₁ i₂d o).support) :=
    Disjoint.union_left
      (B.hGA_shiftedCover_avoid (neg_ne_zero.mpr hαext0.ne') hnegα_gb hρext0
        (by rw [Real.sin_neg, abs_neg, abs_of_pos hsin_α_pos]; exact hρext_sin)).1
      (B.hGA_shiftedCover_avoid hαext0.ne' hαext_gb hρext0
        (by rw [abs_of_pos hsin_α_pos]; exact hρext_sin)).1
  have hchN_avoid (x : Idx3) := B.hGA_child_subGrope_avoid x (by rw [hαneg_eq_θ x]; exact hθ₀_pos) (hαneg_gb x) hρext0
    (by
      cases x with
      | inl _ => dsimp [α_neg_x]; rw [mul_neg, Real.arcsin_neg, Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
                 exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
      | inr _ => dsimp [α_neg_x]; rw [mul_neg, Real.arcsin_neg, neg_neg, hsin_θ₀, abs_of_pos h8α_pos]
                 exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
  have hchP_avoid (x : Idx3) := B.hGA_child_subGrope_avoid x (by rw [hαpos_eq_θ x]; exact hθ₀_pos) (hαpos_gb x) hρext0
    (by
      cases x with
      | inl _ => dsimp [α_pos_x]; rw [hsin_θ₀, abs_of_pos h8α_pos]
                 exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
      | inr _ => dsimp [α_pos_x]; rw [Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
                 exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
  have hChN_sub (x : Idx3) : (chNeg x).carrier ⊆ (uniEngStageChild B.G_A x).carrier :=
    union_subset_union ((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).2.1
      ((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).2.2.1
  have hChP_sub (x : Idx3) : (chPos x).carrier ⊆ (uniEngStageChild B.G_A x).carrier :=
    union_subset_union ((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).2.1
      ((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).2.2.1
  have hOut_ex : ∀ x : Idx3,
      Nonempty (UniEngSingleR3OutletOut (dec.r₄ i₁ i₂d (B.e_out x)) (dec.r₅ i₁ i₂d (B.e_out x))
        T6.Φ (B.V_room x) (Z_avoid_x x) (U_priv (B.e_out x)) (chNeg x) (chPos x)) := fun x => by
    let o := B.e_out x
    let r₄ := dec.r₄ i₁ i₂d o
    let h₄ := dec.h₄ i₁ i₂d o
    have ha₄ : (Tower.attach r₄ h₄).Admissible := dec.eq₄ i₁ i₂d o ▸ ha₃d.sub o
    have hh₃_W : (Tower.attach r₄ h₄).support ⊆ T6.W :=
      (dec.eq₄ i₁ i₂d o ▸ Tower.child_subset (dec.h₃ i₁ i₂d) o).trans (dec.eq₃ i₁ i₂d ▸ hh2d_W)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
    have hZ_cl : IsClosed (Z_avoid_x x) :=
      ((((hKtor_cl.union hZSraw_cl).union hCovNeg_cpt.isClosed).union hCovPos_cpt.isClosed).union
        (isCompact_range (bNeg x).isEmbedding.continuous).isClosed).union
        (isCompact_range (bPos x).isEmbedding.continuous).isClosed
    have hZ_disj_h3 : Disjoint (Z_avoid_x x) (T6.Φ '' (Tower.attach r₄ h₄).support) := by
      have hEq3 : (Tower.attach r₄ h₄).support = (dec.h₃ i₁ i₂d o).support := congrArg Tower.support (dec.eq₄ i₁ i₂d o).symm
      rw [hEq3]
      have hh3_sub_U : T6.Φ '' (dec.h₃ i₁ i₂d o).support ⊆ U_minus :=
        (image_mono (congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.child_subset (dec.h₃ i₁ i₂d) o)).trans hUminus_h2d
      refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
        (hKtor_disj_Uminus.mono_right hh3_sub_U) (hZSraw_disj_Uminus.mono_right hh3_sub_U))
        (hCov_disj_h3.mono subset_union_left (subset_iUnion (fun o' => T6.Φ '' (dec.h₃ i₁ i₂d o').support) o)))
        (hCov_disj_h3.mono subset_union_right (subset_iUnion (fun o' => T6.Φ '' (dec.h₃ i₁ i₂d o').support) o)))
        ((hchN_avoid x).2.mono (SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x)) (image_mono subset_union_right)))
        ((hchP_avoid x).2.mono (SmoothModelGrope4D.bdry_subset_bodyCarrier (chPos x)) (image_mono subset_union_right))
    have hBody_disj : Disjoint (chNeg x).bodyCarrier (chPos x).bodyCarrier :=
      SmoothModelGrope4D.subGrope_body_disjoint (uniEngStageChild B.G_A x) (hαneg_gb x) (hαpos_gb x) hρext0 hρext32 (hα_sep_x x)
    have hNegCaps_PosBody : Disjoint (chNeg x).openCapsCarrier (chPos x).bodyCarrier :=
      (step1_grope_openCaps_disj_body (uniEngStageChild B.G_A x)).mono
        ((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).2.2.2.1
        ((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).2.1
    have hPosCaps_NegBody : Disjoint (chPos x).openCapsCarrier (chNeg x).bodyCarrier :=
      (step1_grope_openCaps_disj_body (uniEngStageChild B.G_A x)).mono
        ((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).2.2.2.1
        ((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).2.1
    have hNeg_U : (chNeg x).carrier \ Set.range (bNeg x).map ⊆ B.V_room x \ Z_avoid_x x := fun y ⟨hyC, hynb⟩ => by
      have hyV : y ∈ B.V_room x := B.hVroom_child x (hChN_sub x hyC)
      refine ⟨hyV, ?_⟩
      rintro (((((hK | hZ) | hCN) | hCP) | hbN) | hbP)
      · exact Set.disjoint_left.mp hKtor_disj_Uminus hK (B.hVroom_sub x hyV).1
      · exact Set.disjoint_left.mp hZSraw_disj_Uminus hZ (B.hVroom_sub x hyV).1
      · exact hynb (s1_01_child_subGrope_inter_stage B.G_A x (hαneg_gb x) hρext0 hρext32
          ⟨hyC, uniEngShiftedStageCover_subset_thickening B.G_A hnegα_gb hρext0 hρext32 hCN⟩)
      · exact hynb (s1_01_child_subGrope_inter_stage B.G_A x (hαneg_gb x) hρext0 hρext32
          ⟨hyC, uniEngShiftedStageCover_subset_thickening B.G_A hαext_gb hρext0 hρext32 hCP⟩)
      · exact hynb hbN
      · rcases hyC with hyB | hyCaps
        · exact Set.disjoint_left.mp hBody_disj hyB (SmoothModelGrope4D.bdry_subset_bodyCarrier (chPos x) hbP)
        · have hyS : y ∈ B.G_A.stage.toThickened.thickening := by
            have hbC_sub : Set.range (bPos x).map ⊆ Set.range (b_child x).map :=
              Set.range_comp_subset_range (subDiscAttachingCoord (hαpos_16 x) hρext0 hρext32) (b_child x).map
            cases x with
            | inl j => exact B.G_A.stage.toThickened.basisA_subset j (hbC_sub hbP)
            | inr j => exact B.G_A.stage.toThickened.basisB_subset j (hbC_sub hbP)
          exact hynb (s1_01_child_subGrope_inter_stage B.G_A x (hαneg_gb x) hρext0 hρext32 ⟨Or.inr hyCaps, hyS⟩)
    have hPos_U : (chPos x).carrier \ Set.range (bPos x).map ⊆ B.V_room x \ Z_avoid_x x := fun y ⟨hyC, hynb⟩ => by
      have hyV : y ∈ B.V_room x := B.hVroom_child x (hChP_sub x hyC)
      refine ⟨hyV, ?_⟩
      rintro (((((hK | hZ) | hCN) | hCP) | hbN) | hbP)
      · exact Set.disjoint_left.mp hKtor_disj_Uminus hK (B.hVroom_sub x hyV).1
      · exact Set.disjoint_left.mp hZSraw_disj_Uminus hZ (B.hVroom_sub x hyV).1
      · exact hynb (s1_01_child_subGrope_inter_stage B.G_A x (hαpos_gb x) hρext0 hρext32
          ⟨hyC, uniEngShiftedStageCover_subset_thickening B.G_A hnegα_gb hρext0 hρext32 hCN⟩)
      · exact hynb (s1_01_child_subGrope_inter_stage B.G_A x (hαpos_gb x) hρext0 hρext32
          ⟨hyC, uniEngShiftedStageCover_subset_thickening B.G_A hαext_gb hρext0 hρext32 hCP⟩)
      · rcases hyC with hyB | hyCaps
        · exact Set.disjoint_left.mp hBody_disj (SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x) hbN) hyB
        · have hyS : y ∈ B.G_A.stage.toThickened.thickening := by
            have hbC_sub : Set.range (bNeg x).map ⊆ Set.range (b_child x).map :=
              Set.range_comp_subset_range (subDiscAttachingCoord (hαneg_16 x) hρext0 hρext32) (b_child x).map
            cases x with
            | inl j => exact B.G_A.stage.toThickened.basisA_subset j (hbC_sub hbN)
            | inr j => exact B.G_A.stage.toThickened.basisB_subset j (hbC_sub hbN)
          exact hynb (s1_01_child_subGrope_inter_stage B.G_A x (hαpos_gb x) hρext0 hρext32 ⟨Or.inr hyCaps, hyS⟩)
      · exact hynb hbP
    have hr45_sub_body : r₄.support ∪ ⋃ i₄, (dec.r₅ i₁ i₂d o i₄).support ⊆ fplusTowerBody (dec.h₃ i₁ i₂d o) := by
      rw [dec.eq₄ i₁ i₂d o]
      refine union_subset subset_union_left (iUnion_subset fun i₄ => ?_)
      have h5_sub : (dec.r₅ i₁ i₂d o i₄).support ⊆ fplusTowerBody (h₄ i₄) := by
        change (dec.r₅ i₁ i₂d o i₄).support ⊆ fplusTowerBody (dec.h₄ i₁ i₂d o i₄)
        rw [dec.eq₅ i₁ i₂d o i₄]; exact subset_union_left
      exact h5_sub.trans ((subset_iUnion (fun i₄' => fplusTowerBody (h₄ i₄')) i₄).trans subset_union_right)
    exact p1bStep3_uniEng_resolve_single_r3_outlet P.orient r₄ h₄
      (by obtain ⟨s⟩ := dec.ne₄ i₁ i₂d o; exact ⟨s.1, s.2⟩) ha₄
      (dec.r₅ i₁ i₂d o) (dec.h₅ i₁ i₂d o)
      (fun i₄ => by obtain ⟨s⟩ := dec.ne₅ i₁ i₂d o i₄; exact ⟨s.1, s.2⟩) (dec.eq₅ i₁ i₂d o)
      (dec.r₆ i₁ i₂d o) (dec.h₆ i₁ i₂d o) (dec.eq₆ i₁ i₂d o)
      T6.openW T6.smooth T6.regular T6.injective hW_obs hh₃_W
      (B.V_room x) (B.hVroom_o x) (hUroom_obs.mono_left ((B.hVroom_sub x).trans (sdiff_subset.trans hUminus_sub)))
      (dec.eq₄ i₁ i₂d o ▸ B.hVroom_h3 x) (B.hVroom_cone x)
      (Z_avoid_x x) hZ_cl hZ_disj_h3 (chNeg x) (chPos x)
      (subset_union_right.trans subset_union_left) subset_union_right
      hNeg_U hPos_U hBody_disj hNegCaps_PosBody hPosCaps_NegBody
      ((hchN_avoid x).1.mono_right (image_mono (hr45_sub_body.trans subset_union_right)))
      ((hchP_avoid x).1.mono_right (image_mono (hr45_sub_body.trans subset_union_right)))
      ((hchN_avoid x).2.mono_right (image_mono (dec.eq₄ i₁ i₂d o ▸ subset_union_right)))
      ((hchP_avoid x).2.mono_right (image_mono (dec.eq₄ i₁ i₂d o ▸ subset_union_right)))
      (U_priv o) (hUpriv_o o) (hUpriv_disj_r45 o) (hUpriv_pw o)
      (D_parent o) (hDpar_dif o) (hDpar_germ o) (hDpar_in_Upriv o)
  let out : ∀ x : Idx3, UniEngSingleR3OutletOut (dec.r₄ i₁ i₂d (B.e_out x)) (dec.r₅ i₁ i₂d (B.e_out x))
      T6.Φ (B.V_room x) (Z_avoid_x x) (U_priv (B.e_out x)) (chNeg x) (chPos x) :=
    fun x => Classical.choice (hOut_ex x)
  -- Re-index Stage-6 replacement data via flat `S1RawOutEntry`!
  let MinusIdx := Σ (i₃ : r₃d.Outlet) (i₄ : (dec.r₄ i₁ i₂d i₃).Outlet), (dec.r₅ i₁ i₂d i₃ i₄).Outlet
  let cast45 (i₃ : r₃d.Outlet) :
      (Σ i₄ : (dec.r₄ i₁ i₂d i₃).Outlet, (dec.r₅ i₁ i₂d i₃ i₄).Outlet) ≃
      (Σ i₄ : (dec.r₄ i₁ i₂d (B.e_out (B.e_out.symm i₃))).Outlet,
        (dec.r₅ i₁ i₂d (B.e_out (B.e_out.symm i₃)) i₄).Outlet) :=
    Equiv.cast (by rw [B.e_out.apply_symm_apply i₃])
  let raw : ∀ q : MinusIdx, S1RawOutEntry (T6 := T6) (dec := dec) (i₁ := i₁) (i₂ := i₂)
      (B.V_room (B.e_out.symm q.1)) (Z_avoid_x (B.e_out.symm q.1))
      (out (B.e_out.symm q.1)).chNeg_h1.carrier (out (B.e_out.symm q.1)).chPos_h1.carrier
      q.1 q.2.1 q.2.2 (U_priv q.1 q.2.1 q.2.2) := fun ⟨i₃, i₄, i₅⟩ =>
    s1_01_castRawOutEntry (B.e_out.apply_symm_apply i₃) (out (B.e_out.symm i₃)) i₄ i₅
  have hRaw_Vpriv_eq : ∀ q : MinusIdx, (raw q).V_priv = (out (B.e_out.symm q.1)).V_priv (cast45 q.1 ⟨q.2.1, q.2.2⟩) :=
    fun ⟨i₃, i₄, i₅⟩ => s1_01_castRawOutEntry_Vpriv (B.e_out.apply_symm_apply i₃) (out (B.e_out.symm i₃)) i₄ i₅
  have hVraw_pw : Pairwise fun q₁ q₂ : MinusIdx => Disjoint (raw q₁).V_priv (raw q₂).V_priv := by
    rintro ⟨a₃, a₄, a₅⟩ ⟨b₃, b₄, b₅⟩ hne
    by_cases h3 : a₃ = b₃
    · subst h3
      have hp_ne : (⟨a₄, a₅⟩ : Σ i₄ : (dec.r₄ i₁ i₂d a₃).Outlet, (dec.r₅ i₁ i₂d a₃ i₄).Outlet) ≠ ⟨b₄, b₅⟩ := by
        intro h; exact hne (by cases h; rfl)
      exact (congrArg₂ Disjoint (hRaw_Vpriv_eq ⟨a₃, ⟨a₄, a₅⟩⟩) (hRaw_Vpriv_eq ⟨a₃, ⟨b₄, b₅⟩⟩)).mpr
        ((out (B.e_out.symm a₃)).hVpriv_pw (fun h => hp_ne ((cast45 a₃).injective h)))
    · exact (B.hVroom_pw (fun h => h3 (B.e_out.symm.injective h))).mono
        ((raw ⟨a₃, a₄, a₅⟩).hV_sub.trans sdiff_subset)
        ((raw ⟨b₃, b₄, b₅⟩).hV_sub.trans sdiff_subset)
  let Z_newStage6 : Set M := ⋃ q : MinusIdx, (raw q).Φ_new '' (raw q).stage_new.support
  have hZnew_cpt : IsCompact Z_newStage6 := by
    have : Finite r₃d.Outlet := inferInstance
    have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
    have : ∀ i₃ i₄, Finite (dec.r₅ i₁ i₂d i₃ i₄).Outlet := fun _ _ => inferInstance
    have : Finite MinusIdx := inferInstance
    exact isCompact_iUnion fun q =>
      (raw q).stage_new.compact_support.image_of_continuousOn ((raw q).hΦ_cd.continuousOn.mono (raw q).hS_W)
  let H2d_body5 : Set M := T6.Φ '' s1_01_h2dBody5Support dec i₁ i₂d
  have hH2d_body5_cpt : IsCompact H2d_body5 :=
    (s1_01_h2dBody5_isCompact dec i₁ i₂d).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((s1_01_h2dBody5_sub_h2d dec i₁ i₂d).trans hh2d_W))
  have hZnew_split_body5 : ∀ q : MinusIdx, (raw q).Φ_new '' (raw q).stage_new.support ⊆ (raw q).V_priv ∪ H2d_body5 := by
    rintro q _ ⟨z, hz, rfl⟩
    by_cases hb : z ∈ (raw q).stage_new.surface.attachingBoundary.support
    · right
      have hz5 : z ∈ ((dec.r₅ i₁ i₂d q.1 q.2.1).outletCircle q.2.2).support := (raw q).hS_germ.framedCircle_image_eq ▸ hb
      have hΦeq : (raw q).Φ_new z = T6.Φ z :=
        Filter.EventuallyEq.eq_of_nhds ((raw q).hΦ_germ.filter_mono (nhds_le_nhdsSet hz5))
      rw [hΦeq]
      exact ⟨z, Or.inr (mem_iUnion.mpr ⟨q.1, Or.inr (mem_iUnion.mpr ⟨q.2.1,
        (dec.r₅ i₁ i₂d q.1 q.2.1).nostrict ((dec.r₅ i₁ i₂d q.1 q.2.1).tips q.2.2 hz5)⟩)⟩), rfl⟩
    · left
      have hz_int : z ∈ (raw q).stage_new.interiorSupport := by
        rcases ((raw q).stage_new.support_eq_union ▸ hz) with h | h
        · exact (hb h).elim
        · exact h
      exact (raw q).hΦ_int_V ⟨z, hz_int, rfl⟩
  -- Step 3: Build `Z_core_new`, verify projection disjointness & `hSubClean`, and invoke `04A2A` (`a = 2, a_out = 1`)!
  let E_caps_sh : Set M := ⋃ x : Idx3, (out x).chNeg_h1.capsCarrier ∪ (out x).chPos_h1.capsCarrier
  let E_open_sh : Set M := ⋃ x : Idx3, (out x).chNeg_h1.openCapsCarrier ∪ (out x).chPos_h1.openCapsCarrier
  have hEcaps_cpt : IsCompact E_caps_sh := isCompact_iUnion fun x =>
    (SmoothModelGrope4D.isCompact_capsCarrier (out x).chNeg_h1).union (SmoothModelGrope4D.isCompact_capsCarrier (out x).chPos_h1)
  have hEopen_sub_caps : E_open_sh ⊆ E_caps_sh := iUnion_mono fun x =>
    union_subset_union (step1_grope_openCaps_sub_caps (out x).chNeg_h1) (step1_grope_openCaps_sub_caps (out x).chPos_h1)
  have hCh1_sub_Vroom : ∀ x : Idx3, (out x).chNeg_h1.carrier ⊆ B.V_room x ∧ (out x).chPos_h1.carrier ⊆ B.V_room x := fun x => by
    constructor <;> intro y hy
    · by_cases hyb : y ∈ Set.range (bNeg x).map
      · exact B.hVroom_child x (hChN_sub x (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x) hyb)))
      · exact ((out x).hNeg_car ⟨hy, hyb⟩).1.1
    · by_cases hyb : y ∈ Set.range (bPos x).map
      · exact B.hVroom_child x (hChP_sub x (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier (chPos x) hyb)))
      · exact ((out x).hPos_car ⟨hy, hyb⟩).1.1
  have hEcaps_sub_Vroom : E_caps_sh ⊆ ⋃ x : Idx3, B.V_room x := iUnion_mono fun x =>
    union_subset (subset_union_right.trans (hCh1_sub_Vroom x).1) (subset_union_right.trans (hCh1_sub_Vroom x).2)
  have hEcaps_sub_Uminus : E_caps_sh ⊆ U_minus :=
    hEcaps_sub_Vroom.trans (iUnion_subset fun x => (B.hVroom_sub x).trans sdiff_subset)
  have hEcaps_disj_S2 : Disjoint E_caps_sh B.S₂'.toThickened.thickening :=
    Disjoint.mono_left hEcaps_sub_Vroom (disjoint_iUnion_left.mpr fun x =>
      Set.disjoint_left.mpr fun _ hyV hyS => (B.hVroom_sub x hyV).2 (Or.inl (Or.inl (Or.inl (Or.inr hyS)))))
  have hEcaps_disj_R3 : Disjoint E_caps_sh (T6.Φ '' r₃.surface.image) :=
    Disjoint.mono_left hEcaps_sub_Vroom (disjoint_iUnion_left.mpr fun x =>
      Set.disjoint_left.mpr fun _ hyV hyR3 => (B.hVroom_sub x hyV).2 (Or.inr hyR3))
  let Z_core_new : Set M := Z_Sraw_core ∪ H2d_body5 ∪ T6.Φ '' r₂.surface.image ∪ Z_newStage6
  have hZcore_cl : IsClosed Z_core_new :=
    ((hZSraw_cl.union hH2d_body5_cpt.isClosed).union
      (r₂.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₂_W)).isClosed).union hZnew_cpt.isClosed
  obtain ⟨hKproj_sub_S2, hH2d_r2_disj⟩ := s1_01_h2d_r2_disj_proj B hαext0 hαext16 hρext0 hρext_sin hρext32
  have hZcore_disj_proj : Disjoint Z_core_new
      (B.S₂'.torusMap B.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
    have hBody5_disj := hH2d_r2_disj.mono_left ((image_mono (s1_01_h2dBody5_sub_h2d dec i₁ i₂d)).trans subset_union_left)
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      (B.hZ_Sraw_disj_proj hαext0 hαext16 hρext0 hρext_sin)
      hBody5_disj)
      (hH2d_r2_disj.mono_left subset_union_right)) ?_
    refine disjoint_iUnion_left.mpr fun q => Disjoint.mono_left (hZnew_split_body5 q) (Disjoint.union_left ?_ hBody5_disj)
    rw [Set.disjoint_left]; intro y hyV hyP
    exact (B.hVroom_sub (B.e_out.symm q.1) ((raw q).hV_sub hyV).1).2
      (Or.inl (Or.inl (Or.inl (Or.inr (B.hS2'_thick ▸ hKproj_sub_S2 hyP)))))
  let V_amb : Set M := (T6.Φ '' T6.W ∩ U_room) \ (E_caps_sh ∪ CG.R3_in)
  have hVamb_o : IsOpen V_amb := (T6.openV.inter hUroom_o).sdiff (hEcaps_cpt.isClosed.union CG.hR3in_cl)
  have hVamb_tor : B.S₂'.torusMap B.j' '' modelPuncturedTorus4D ⊆ V_amb := fun y hy => by
    have hS : y ∈ B.S₂'.toThickened.thickening := by rw [B.S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨B.j', hy⟩)
    exact ⟨(B.hS2'_tor_room hy).1, fun h => h.elim (fun hE => Set.disjoint_left.mp hEcaps_disj_S2 hE hS)
      (fun hR => Set.disjoint_left.mp CG.hR3in_disj_tor hR hy)⟩
  have hTor_nK : Disjoint K_avoid_tor (B.S₂'.torusMap B.j' '' modelPuncturedTorus4D) :=
    Set.disjoint_right.mpr fun _ hy => (B.hS2'_tor_room hy).2
  have hCh_h1_disj_Zcore : ∀ x : Idx3,
      Disjoint (out x).chNeg_h1.carrier Z_core_new ∧ Disjoint (out x).chPos_h1.carrier Z_core_new := fun x => by
    have hAux : ∀ {b' : FramedDiskBoundary M OG.obstacleWExt} (H : SmoothModelGrope4D b' 1),
        H.carrier \ Set.range b'.map ⊆
          B.V_room x \ (Z_avoid_x x ∪ T6.Φ '' ((dec.r₄ i₁ i₂d (B.e_out x)).support ∪
            ⋃ i₄, (dec.r₅ i₁ i₂d (B.e_out x) i₄).support)) →
        H.carrier ⊆ B.V_room x →
        Set.range b'.map ⊆ (uniEngStageChild B.G_A x).carrier →
        Disjoint (Set.range b'.map)
          (T6.Φ '' (r₃d.support ∪ (dec.h₃ i₁ i₂d (B.e_out x)).support)) →
        (∀ q : MinusIdx, B.e_out.symm q.1 = x → Disjoint H.carrier (raw q).V_priv) →
        Disjoint H.carrier Z_core_new := fun {b'} H hH_diff hH_V hb_ch hb_h3 hH_Vsame => by
      have hH_body5 : Disjoint H.carrier H2d_body5 := by
        rw [Set.disjoint_left]; rintro y hyH ⟨z, hz, rfl⟩
        by_cases hyb : T6.Φ z ∈ Set.range b'.map
        · rcases hz with hz3 | hz45
          · exact Set.disjoint_left.mp hb_h3 hyb ⟨z, Or.inl hz3, rfl⟩
          · rcases mem_iUnion.mp hz45 with ⟨o', ho'⟩
            have hz_h3 : z ∈ (dec.h₃ i₁ i₂d o').support := by
              rcases ho' with hz4 | hz5
              · exact dec.eq₄ i₁ i₂d o' ▸ Tower.stage _ hz4
              · rcases mem_iUnion.mp hz5 with ⟨i₄, hi₄⟩
                exact dec.eq₄ i₁ i₂d o' ▸ Tower.child_subset _ i₄ (dec.eq₅ i₁ i₂d o' i₄ ▸ Tower.stage _ hi₄)
            by_cases hoe : B.e_out x = o'
            · subst hoe; exact Set.disjoint_left.mp hb_h3 hyb ⟨z, Or.inr hz_h3, rfl⟩
            · exact Set.disjoint_left.mp (B.hGA_child_disj_h3d x o' hoe) (hb_ch hyb) ⟨z, hz_h3, rfl⟩
        · have hyV := hH_diff ⟨hyH, hyb⟩
          rcases hz with hz3 | hz45
          · exact (B.hVroom_sub x hyV.1).2 (Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hz3, rfl⟩))))
          · rcases mem_iUnion.mp hz45 with ⟨o', ho'⟩
            by_cases hoe : B.e_out x = o'
            · subst hoe; exact hyV.2 (Or.inr ⟨z, ho', rfl⟩)
            · have hz_h3 : z ∈ (dec.h₃ i₁ i₂d o').support := by
                rcases ho' with hz4 | hz5
                · exact dec.eq₄ i₁ i₂d o' ▸ Tower.stage _ hz4
                · rcases mem_iUnion.mp hz5 with ⟨i₄, hi₄⟩
                  exact dec.eq₄ i₁ i₂d o' ▸ Tower.child_subset _ i₄ (dec.eq₅ i₁ i₂d o' i₄ ▸ Tower.stage _ hi₄)
              by_cases hzb : z ∈ (dec.h₃ i₁ i₂d o').attachingBoundary.support
              · have hz_r3d : z ∈ r₃d.support := by
                  have hgb := (ha₃d.entry o').framedCircle_image_eq
                  exact r₃d.nostrict (r₃d.tips o' (hgb ▸ hzb))
                exact (B.hVroom_sub x hyV.1).2 (Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hz_r3d, rfl⟩))))
              · have hmem_other : T6.Φ z ∈ B.V_room (B.e_out.symm o') := by
                  have h1 := B.hVroom_h3 (B.e_out.symm o')
                  rw [B.e_out.apply_symm_apply] at h1
                  exact h1 ⟨z, ⟨hz_h3, hzb⟩, rfl⟩
                have hne_x : x ≠ B.e_out.symm o' := fun h => hoe (by rw [h, B.e_out.apply_symm_apply])
                exact Set.disjoint_left.mp (B.hVroom_pw hne_x) hyV.1 hmem_other
      rw [Set.disjoint_left]; intro y hyH hyZ
      rcases hyZ with ((hSraw | hB5) | hr2) | hNew
      · by_cases hyb : y ∈ Set.range b'.map
        · exact Set.disjoint_left.mp B.hGA_car_disj_ZSraw (uniEngStageChild_carrier_subset B.G_A x (hb_ch hyb)) hSraw
        · exact (hH_diff ⟨hyH, hyb⟩).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hSraw))))))
      · exact Set.disjoint_left.mp hH_body5 hyH hB5
      · exact (B.hVroom_sub x (hH_V hyH)).2 (Or.inl (Or.inr hr2))
      · rcases mem_iUnion.mp hNew with ⟨q, hq⟩
        rcases hZnew_split_body5 q hq with hVq | hB5
        · by_cases hqx : B.e_out.symm q.1 = x
          · exact Set.disjoint_left.mp (hH_Vsame q hqx) hyH hVq
          · exact Set.disjoint_left.mp (B.hVroom_pw (Ne.symm hqx)) (hH_V hyH) ((raw q).hV_sub hVq).1
        · exact Set.disjoint_left.mp hH_body5 hyH hB5
    refine ⟨hAux (out x).chNeg_h1 (fun y hy => ((out x).hNeg_car hy).1) (hCh1_sub_Vroom x).1
      ((SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x)).trans (subset_union_left.trans (hChN_sub x)))
      ((hchN_avoid x).2.mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x)))
      (fun q hqx => Set.disjoint_right.mpr fun y hyV hyH => ((raw q).hV_sub hyV).2 (Or.inl (Or.inl (Or.inr (hqx.symm ▸ hyH))))),
      hAux (out x).chPos_h1 (fun y hy => ((out x).hPos_car hy).1) (hCh1_sub_Vroom x).2
      ((SmoothModelGrope4D.bdry_subset_bodyCarrier (chPos x)).trans (subset_union_left.trans (hChP_sub x)))
      ((hchP_avoid x).2.mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier (chPos x)))
      (fun q hqx => Set.disjoint_right.mpr fun y hyV hyH => ((raw q).hV_sub hyV).2 (Or.inl (Or.inr (hqx.symm ▸ hyH))))⟩
  have hSubClean : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32),
      let G_A_cut := (B.G_A.shrinkOuterCollar hc0 hc).1
      let b_cut := u04A2A_gropeBdry G_A_cut
      have hnegα : |-α_ext| ≤ gropeShiftBound 3 := hnegα_gb
      have hαabs : |α_ext| ≤ gropeShiftBound 3 := hαext_gb
      have hnegα16 : |-α_ext| ≤ 1 / 16 := (hnegα.trans (gropeShiftBound_le_200 3)).trans (by norm_num)
      have hαabs16 : |α_ext| ≤ 1 / 16 := (hαabs.trans (gropeShiftBound_le_200 3)).trans (by norm_num)
      have hρ32 : ρ_ext ≤ 1 / 32 := hρext32
      ∃ (G_subNeg : SmoothModelGrope4D (b_cut.subDiscRot hnegα16 hρext0 hρ32) 2)
        (G_subPos : SmoothModelGrope4D (b_cut.subDiscRot hαabs16 hρext0 hρ32) 2),
        SmoothModelGrope4D.bodyCarrier G_subNeg ⊆
          SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hnegα hρext0 hρ32).1 ∧
        SmoothModelGrope4D.bodyCarrier G_subPos ⊆
          SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hαabs hρext0 hρ32).1 ∧
        SmoothModelGrope4D.capsCarrier G_subNeg ⊆ E_caps_sh ∧
        SmoothModelGrope4D.capsCarrier G_subPos ⊆ E_caps_sh ∧
        SmoothModelGrope4D.openCapsCarrier G_subNeg ⊆ E_open_sh ∧
        SmoothModelGrope4D.openCapsCarrier G_subPos ⊆ E_open_sh ∧
        Disjoint (SmoothModelGrope4D.openCapsCarrier G_subNeg) (SmoothModelGrope4D.bodyCarrier G_subPos) ∧
        Disjoint (SmoothModelGrope4D.openCapsCarrier G_subPos) (SmoothModelGrope4D.bodyCarrier G_subNeg) ∧
        Disjoint G_subNeg.carrier Z_core_new ∧
        Disjoint G_subPos.carrier Z_core_new := by
    intro c hc0 hc G_A_cut b_cut hnegα hαabs hnegα16 hαabs16 hρ32
    have hOpen_disj_body : ∀ (x : Idx3) (isPos : Bool),
        Disjoint (if isPos then (out x).chPos_h1.openCapsCarrier else (out x).chNeg_h1.openCapsCarrier)
          (CovNeg ∪ CovPos ∪
            (⋃ l : Fin B.G_A.stage.toThickened.genus, (out (Sum.inl l)).chNeg_h1.bodyCarrier ∪ (out (Sum.inl l)).chPos_h1.bodyCarrier) ∪
            (⋃ l : Fin B.G_A.stage.toThickened.genus, (out (Sum.inr l)).chNeg_h1.bodyCarrier ∪ (out (Sum.inr l)).chPos_h1.bodyCarrier)) := by
      intro x isPos
      have hOpen_sub : (if isPos then (out x).chPos_h1.openCapsCarrier else (out x).chNeg_h1.openCapsCarrier) ⊆
          B.V_room x \ (CovNeg ∪ CovPos) := fun y hy => by
        cases isPos
        · have h1 := (out x).hNeg_open hy
          exact ⟨h1.1.1, fun hc => hc.elim (fun h => h1.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
            (fun h => h1.1.2 (Or.inl (Or.inl (Or.inl (Or.inr h)))))⟩
        · have h1 := (out x).hPos_open hy
          exact ⟨h1.1.1, fun hc => hc.elim (fun h => h1.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
            (fun h => h1.1.2 (Or.inl (Or.inl (Or.inl (Or.inr h)))))⟩
      have hSame_disj : ∀ (y_in : M),
          (if isPos then y_in ∈ (out x).chPos_h1.openCapsCarrier else y_in ∈ (out x).chNeg_h1.openCapsCarrier) →
          y_in ∉ (out x).chNeg_h1.bodyCarrier ∪ (out x).chPos_h1.bodyCarrier := fun y_in hy => by
        cases isPos
        · rintro (hN | hP)
          · exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (out x).chNeg_h1) hy hN
          · exact Set.disjoint_left.mp (out x).hPair_disj (Or.inr (step1_grope_openCaps_sub_caps _ hy)) (Or.inl hP)
        · rintro (hN | hP)
          · exact Set.disjoint_left.mp (out x).hPair_disj (Or.inl hN) (Or.inr (step1_grope_openCaps_sub_caps _ hy))
          · exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (out x).chPos_h1) hy hP
      have hBody_sub_V : ∀ z : Idx3, (out z).chNeg_h1.bodyCarrier ∪ (out z).chPos_h1.bodyCarrier ⊆ B.V_room z := fun z =>
        union_subset (subset_union_left.trans (hCh1_sub_Vroom z).1) (subset_union_left.trans (hCh1_sub_Vroom z).2)
      rw [Set.disjoint_left]; intro y hyH hyT
      have hyH' : (if isPos then y ∈ (out x).chPos_h1.openCapsCarrier else y ∈ (out x).chNeg_h1.openCapsCarrier) := by
        cases isPos <;> exact hyH
      have hyV := hOpen_sub hyH
      rcases hyT with ((hC | hA) | hB)
      · exact hyV.2 hC
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        by_cases hxl : x = Sum.inl l
        · subst hxl; exact hSame_disj y hyH' hl
        · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hyV.1 (hBody_sub_V (Sum.inl l) hl)
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        by_cases hxl : x = Sum.inr l
        · subst hxl; exact hSame_disj y hyH' hl
        · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hyV.1 (hBody_sub_V (Sum.inr l) hl)
    obtain ⟨G_subNeg, hGN_body, hGN_caps, hGN_open, hGN_car⟩ :=
      p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2 B.G_A hnegα hρext0 hρ32
        (fun j => (out (Sum.inl j)).chNeg_h1) (fun j => (out (Sum.inr j)).chNeg_h1)
        (fun j _ hy => Or.inl (Or.inl (((out (Sum.inl j)).hNeg_body.subset) hy)))
        (fun j _ hy => Or.inl (Or.inl (((out (Sum.inr j)).hNeg_body.subset) hy)))
        (fun j => (hOpen_disj_body (Sum.inl j) false).mono_right (by
          rintro y ((hC | hA) | hB)
          · exact Or.inl (Or.inl (Or.inl hC))
          · rcases mem_iUnion.mp hA with ⟨l, hl⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl hl⟩))
          · rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, Or.inl hl⟩)))
        (fun j => (hOpen_disj_body (Sum.inr j) false).mono_right (by
          rintro y ((hC | hA) | hB)
          · exact Or.inl (Or.inl (Or.inl hC))
          · rcases mem_iUnion.mp hA with ⟨l, hl⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl hl⟩))
          · rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, Or.inl hl⟩)))
        hc0 hc
    obtain ⟨G_subPos, hGP_body, hGP_caps, hGP_open, hGP_car⟩ :=
      p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2 B.G_A hαabs hρext0 hρ32
        (fun j => (out (Sum.inl j)).chPos_h1) (fun j => (out (Sum.inr j)).chPos_h1)
        (fun j _ hy => Or.inl (Or.inl (((out (Sum.inl j)).hPos_body.subset) hy)))
        (fun j _ hy => Or.inl (Or.inl (((out (Sum.inr j)).hPos_body.subset) hy)))
        (fun j => (hOpen_disj_body (Sum.inl j) true).mono_right (by
          rintro y ((hC | hA) | hB)
          · exact Or.inl (Or.inl (Or.inr hC))
          · rcases mem_iUnion.mp hA with ⟨l, hl⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr hl⟩))
          · rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, Or.inr hl⟩)))
        (fun j => (hOpen_disj_body (Sum.inr j) true).mono_right (by
          rintro y ((hC | hA) | hB)
          · exact Or.inl (Or.inl (Or.inr hC))
          · rcases mem_iUnion.mp hA with ⟨l, hl⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr hl⟩))
          · rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, Or.inr hl⟩)))
        hc0 hc
    have hRot_disj_Zcore_exact : ∀ {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3) (hρs : ρ_ext ≤ |Real.sin β| / 8)
        (hSubCov : uniEngShiftedStageCover B.G_A hβ hρext0 hρ32 ⊆ CovNeg ∪ CovPos),
        Disjoint ((G_A_cut.rotNegPiDivTwo.stage.subStage (hβ.trans (gropeShiftBound_le_200 3)) hρext0 hρ32).toThickened.thickening)
          Z_core_new := fun hβ0 hβ hρs hSubCov => by
      have hSub_cov : (G_A_cut.rotNegPiDivTwo.stage.subStage (hβ.trans (gropeShiftBound_le_200 3)) hρext0 hρ32).toThickened.thickening ⊆
          CovNeg ∪ CovPos :=
        (shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hβ hρext0 hρ32 hc0 hc).trans hSubCov
      have hSub_GA : (G_A_cut.rotNegPiDivTwo.stage.subStage (hβ.trans (gropeShiftBound_le_200 3)) hρext0 hρ32).toThickened.thickening ⊆
          B.G_A.carrier :=
        (shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hβ hρext0 hρ32 hc0 hc).trans
          ((uniEngShiftedStageCover_subset_thickening B.G_A hβ hρext0 hρ32).trans
            (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      have hDisj_h2d := (B.hGA_shiftedCover_avoid hβ0 hβ hρext0 hρs).2 hc0 hc
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (B.hGA_car_disj_ZSraw.mono_left hSub_GA)
        (hDisj_h2d.mono_right (image_mono (s1_01_h2dBody5_sub_h2d dec i₁ i₂d))))
        (B.hGA_car_disj_r2.mono_left hSub_GA)) ?_
      refine disjoint_iUnion_right.mpr fun q => Disjoint.mono_right (hZnew_split_body5 q) (Disjoint.union_right ?_
        (hDisj_h2d.mono_right (image_mono (s1_01_h2dBody5_sub_h2d dec i₁ i₂d))))
      rw [Set.disjoint_left]; intro y hySt hyV
      rcases hSub_cov hySt with hCN | hCP
      · exact ((raw q).hV_sub hyV).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCN)))))))
      · exact ((raw q).hV_sub hyV).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCP))))))
    have hBodyP_clean : SmoothModelGrope4D.bodyCarrier G_subPos ⊆
        CovPos ∪ (⋃ l, (out (Sum.inl l)).chPos_h1.bodyCarrier) ∪ (⋃ l, (out (Sum.inr l)).chPos_h1.bodyCarrier) := by
      intro y hy
      rcases hGP_car (Or.inl hy) with (hSt | hA) | hB
      · exact Or.inl (Or.inl (shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hαabs hρext0 hρ32 hc0 hc hSt))
      · rcases mem_iUnion.mp hA with ⟨j, hjB | hjC⟩
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hjB⟩))
        · rcases s1_01_height1_caps_sub_open_union_body (out (Sum.inl j)).chPos_h1 hjC with hjO | hjB
          · exact (Set.disjoint_left.mp (step1_grope_openCaps_disj_body G_subPos)
              (by rw [hGP_open]; exact Or.inl (mem_iUnion.mpr ⟨j, hjO⟩)) hy).elim
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hjB⟩))
      · rcases mem_iUnion.mp hB with ⟨j, hjB | hjC⟩
        · exact Or.inr (mem_iUnion.mpr ⟨j, hjB⟩)
        · rcases s1_01_height1_caps_sub_open_union_body (out (Sum.inr j)).chPos_h1 hjC with hjO | hjB
          · exact (Set.disjoint_left.mp (step1_grope_openCaps_disj_body G_subPos)
              (by rw [hGP_open]; exact Or.inr (mem_iUnion.mpr ⟨j, hjO⟩)) hy).elim
          · exact Or.inr (mem_iUnion.mpr ⟨j, hjB⟩)
    have hBodyN_clean : SmoothModelGrope4D.bodyCarrier G_subNeg ⊆
        CovNeg ∪ (⋃ l, (out (Sum.inl l)).chNeg_h1.bodyCarrier) ∪ (⋃ l, (out (Sum.inr l)).chNeg_h1.bodyCarrier) := by
      intro y hy
      rcases hGN_car (Or.inl hy) with (hSt | hA) | hB
      · exact Or.inl (Or.inl (shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hnegα hρext0 hρ32 hc0 hc hSt))
      · rcases mem_iUnion.mp hA with ⟨j, hjB | hjC⟩
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hjB⟩))
        · rcases s1_01_height1_caps_sub_open_union_body (out (Sum.inl j)).chNeg_h1 hjC with hjO | hjB
          · exact (Set.disjoint_left.mp (step1_grope_openCaps_disj_body G_subNeg)
              (by rw [hGN_open]; exact Or.inl (mem_iUnion.mpr ⟨j, hjO⟩)) hy).elim
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hjB⟩))
      · rcases mem_iUnion.mp hB with ⟨j, hjB | hjC⟩
        · exact Or.inr (mem_iUnion.mpr ⟨j, hjB⟩)
        · rcases s1_01_height1_caps_sub_open_union_body (out (Sum.inr j)).chNeg_h1 hjC with hjO | hjB
          · exact (Set.disjoint_left.mp (step1_grope_openCaps_disj_body G_subNeg)
              (by rw [hGN_open]; exact Or.inr (mem_iUnion.mpr ⟨j, hjO⟩)) hy).elim
          · exact Or.inr (mem_iUnion.mpr ⟨j, hjB⟩)
    refine ⟨G_subNeg, G_subPos, hGN_body, hGP_body, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hGN_caps]; exact union_subset
        (iUnion_subset fun j => subset_union_left.trans (subset_iUnion (fun x : Idx3 => (out x).chNeg_h1.capsCarrier ∪ (out x).chPos_h1.capsCarrier) (Sum.inl j)))
        (iUnion_subset fun j => subset_union_left.trans (subset_iUnion (fun x : Idx3 => (out x).chNeg_h1.capsCarrier ∪ (out x).chPos_h1.capsCarrier) (Sum.inr j)))
    · rw [hGP_caps]; exact union_subset
        (iUnion_subset fun j => subset_union_right.trans (subset_iUnion (fun x : Idx3 => (out x).chNeg_h1.capsCarrier ∪ (out x).chPos_h1.capsCarrier) (Sum.inl j)))
        (iUnion_subset fun j => subset_union_right.trans (subset_iUnion (fun x : Idx3 => (out x).chNeg_h1.capsCarrier ∪ (out x).chPos_h1.capsCarrier) (Sum.inr j)))
    · rw [hGN_open]; exact union_subset
        (iUnion_subset fun j => subset_union_left.trans (subset_iUnion (fun x : Idx3 => (out x).chNeg_h1.openCapsCarrier ∪ (out x).chPos_h1.openCapsCarrier) (Sum.inl j)))
        (iUnion_subset fun j => subset_union_left.trans (subset_iUnion (fun x : Idx3 => (out x).chNeg_h1.openCapsCarrier ∪ (out x).chPos_h1.openCapsCarrier) (Sum.inr j)))
    · rw [hGP_open]; exact union_subset
        (iUnion_subset fun j => subset_union_right.trans (subset_iUnion (fun x : Idx3 => (out x).chNeg_h1.openCapsCarrier ∪ (out x).chPos_h1.openCapsCarrier) (Sum.inl j)))
        (iUnion_subset fun j => subset_union_right.trans (subset_iUnion (fun x : Idx3 => (out x).chNeg_h1.openCapsCarrier ∪ (out x).chPos_h1.openCapsCarrier) (Sum.inr j)))
    · rw [hGN_open]; refine Disjoint.mono_right hBodyP_clean (Disjoint.union_left
        (disjoint_iUnion_left.mpr fun j => (hOpen_disj_body (Sum.inl j) false).mono_right (by
          rintro y ((hC | hA) | hB)
          · exact Or.inl (Or.inl (Or.inr hC))
          · rcases mem_iUnion.mp hA with ⟨l, hl⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr hl⟩))
          · rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, Or.inr hl⟩)))
        (disjoint_iUnion_left.mpr fun j => (hOpen_disj_body (Sum.inr j) false).mono_right (by
          rintro y ((hC | hA) | hB)
          · exact Or.inl (Or.inl (Or.inr hC))
          · rcases mem_iUnion.mp hA with ⟨l, hl⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr hl⟩))
          · rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, Or.inr hl⟩))))
    · rw [hGP_open]; refine Disjoint.mono_right hBodyN_clean (Disjoint.union_left
        (disjoint_iUnion_left.mpr fun j => (hOpen_disj_body (Sum.inl j) true).mono_right (by
          rintro y ((hC | hA) | hB)
          · exact Or.inl (Or.inl (Or.inl hC))
          · rcases mem_iUnion.mp hA with ⟨l, hl⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl hl⟩))
          · rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, Or.inl hl⟩)))
        (disjoint_iUnion_left.mpr fun j => (hOpen_disj_body (Sum.inr j) true).mono_right (by
          rintro y ((hC | hA) | hB)
          · exact Or.inl (Or.inl (Or.inl hC))
          · rcases mem_iUnion.mp hA with ⟨l, hl⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl hl⟩))
          · rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, Or.inl hl⟩))))
    · exact Disjoint.mono_left hGN_car (Disjoint.union_left (Disjoint.union_left
        (hRot_disj_Zcore_exact (neg_ne_zero.mpr hαext0.ne') hnegα
          (by rw [Real.sin_neg, abs_neg, abs_of_pos hsin_α_pos]; exact hρext_sin) subset_union_left)
        (disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inl j)).1))
        (disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inr j)).1))
    · exact Disjoint.mono_left hGP_car (Disjoint.union_left (Disjoint.union_left
        (hRot_disj_Zcore_exact hαext0.ne' hαabs
          (by rw [abs_of_pos hsin_α_pos]; exact hρext_sin) subset_union_right)
        (disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inl j)).2))
        (disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inr j)).2))
  -- Step 4: Invoke `04A2A` (`a = 2, a_out = 1`) → `(T_ext2, D_ext)`, then raise `2 → 3` via `02B`!
  obtain ⟨ε_ext, δ_B', b_ext, T_ext2, D_ext, hε0, _, _, hδB'0, hδB'4, hεΛ,
      hText2_body_sub, hText2_caps_sub, _, hText2_body_Z, hText2_caps_Z,
      hText2_body_S2, hText2_body_SB, hText2_inter_D, hDext_injOn, hDext_sub, _,
      _, hDext_formula, hDext_hits⟩ :=
    p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory (a := 2) (a_out := 1)
      B.S₂' B.j' B.G_A B.S_B
      B.hδA0 B.hδA8 B.hΛc0 B.hΛc2 B.hδB0 B.hδB8 B.hΛc0 B.hΛc2
      B.hGA_col B.hSB_col B.hGA_inter_S2 B.hSB_inter_S2 B.hGA_disj_SB
      (ε_max := 1 / 8) (by norm_num) hαext0 (le_refl _) hρext0 hρext_sin
      V_amb hVamb_o hVamb_tor (hUroom_obs.mono_left (sdiff_subset.trans inter_subset_right))
      E_caps_sh E_open_sh
      (Set.disjoint_left.mpr fun _ hyV hyO => hyV.2 (Or.inl (hEopen_sub_caps hyO)))
      K_avoid_tor hKtor_cl hTor_nK Z_core_new hZcore_cl hZcore_disj_proj hSubClean
  have hText2_car_clean : T_ext2.carrier ⊆ U_room \
      (K_avoid_tor ∪ Z_core_new ∪ B.S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image) := by
    rintro y (hyB | hyC)
    · have hyU : y ∈ U_room := by
        rcases hText2_body_sub hyB with hGA | hV
        · exact B.hGA_room (Or.inl hGA)
        · exact hV.1.1.2
      refine ⟨hyU, ?_⟩
      rintro (((hK | hZ) | hS2) | hR3)
      · rcases hText2_body_sub hyB with hGA | hV
        · exact Set.disjoint_left.mp B.hGA_car_nK (Or.inl hGA) hK
        · exact hV.2 (Or.inl (Or.inr hK))
      · exact Set.disjoint_left.mp hText2_body_Z hyB hZ
      · exact Set.disjoint_left.mp hText2_body_S2 hyB hS2
      · rcases hText2_body_sub hyB with hGA | hV
        · exact Set.disjoint_left.mp B.hGA_car_disj_r3 (Or.inl hGA) hR3
        · rcases CG.hr3_partition hR3 with (hIn | hS2) | hSB
          · exact hV.1.2 (Or.inr hIn)
          · exact hV.2 (Or.inl (Or.inl hS2))
          · exact Set.disjoint_left.mp hText2_body_SB hyB (B.S_B.toThickened.coreSurface_subset_thickening hSB)
    · have hyE := hText2_caps_sub hyC
      refine ⟨hUminus_sub (hEcaps_sub_Uminus hyE), ?_⟩
      rintro (((hK | hZ) | hS2) | hR3)
      · exact Set.disjoint_left.mp hKtor_disj_Uminus hK (hEcaps_sub_Uminus hyE)
      · exact Set.disjoint_left.mp hText2_caps_Z hyC hZ
      · exact Set.disjoint_left.mp hEcaps_disj_S2 hyE hS2
      · exact Set.disjoint_left.mp hEcaps_disj_R3 hyE hR3
  let Z_bad : Set M := K_avoid_tor ∪ Z_core_new ∪ B.S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image
  have hZbad_cl : IsClosed Z_bad :=
    ((hKtor_cl.union hZcore_cl).union B.S₂'.toThickened.isCompact_thickening.isClosed).union
      (r₃.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₃_W)).isClosed
  let U_raise : Set M := U_room \ (Z_bad ∪ Set.range D_ext.disc.framing)
  have hUraise_o : IsOpen U_raise := hUroom_o.sdiff (hZbad_cl.union (isCompact_range D_ext.disc.framing.continuous).isClosed)
  have hText2_raise : T_ext2.carrier \ Set.range b_ext.map ⊆ U_raise := fun y ⟨hyC, hynb⟩ => by
    refine ⟨(hText2_car_clean hyC).1, fun hbad => hbad.elim (hText2_car_clean hyC).2 fun hyD => ?_⟩
    rcases hyC with hyB | hyCaps
    · exact hynb (hText2_inter_D ▸ ⟨hyB, hyD⟩)
    · exact (hDext_sub hyD).1.2 (Or.inl (hText2_caps_sub hyCaps))
  obtain ⟨T_ext3, hText3_raise⟩ :=
    p1bStep3_uniEng_raise_height2_to_height3_local P.orient T_ext2 U_raise hUraise_o
      (hUroom_obs.mono_left sdiff_subset) hText2_raise
  have hText3_UZ : T_ext3.carrier ⊆ U_room \ Z_bad := fun y hy => by
    by_cases hyb : y ∈ Set.range b_ext.map
    · exact hText2_car_clean (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext2 hyb))
    · have hr := hText3_raise ⟨hy, hyb⟩; exact ⟨hr.1, fun hz => hr.2 (Or.inl hz)⟩
  have hText3_inter_D : T_ext3.bodyCarrier ∩ Set.range D_ext.disc.framing = Set.range b_ext.map := by
    ext y; constructor
    · rintro ⟨hyB, hyD⟩
      by_contra hynb
      exact (hText3_raise ⟨Or.inl hyB, hynb⟩).2 (Or.inr hyD)
    · intro hyb
      refine ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext3 hyb, ?_⟩
      rcases hyb with ⟨pa, rfl⟩; exact ⟨pa.1, D_ext.disc.agrees_boundary pa⟩
  have hText3_caps_disj_D : Disjoint T_ext3.capsCarrier (Set.range D_ext.disc.framing) :=
    Set.disjoint_left.mpr fun y hyC hyD =>
      (hText3_raise ⟨Or.inr hyC, fun hyb => Set.disjoint_left.mp (s1_01_height3_caps_disj_bdy T_ext3) hyC hyb⟩).2 (Or.inr hyD)
  -- Step 5: Shrink `(raw q).V_priv` off `T_ext3 ∪ D_ext ∪ S₂'` and package everything!
  let K_dual_S2 : Set M := T_ext3.carrier ∪ Set.range D_ext.disc.framing ∪ B.S₂'.toThickened.thickening
  have hKdual_cl : IsClosed K_dual_S2 :=
    ((((SmoothModelGrope4D.isCompact_bodyCarrier T_ext3).union
      (SmoothModelGrope4D.isCompact_capsCarrier T_ext3)).isClosed).union
      (isCompact_range D_ext.disc.framing.continuous).isClosed).union
      B.S₂'.toThickened.isCompact_thickening.isClosed
  let V_priv (q : MinusIdx) : Set M := (raw q).V_priv \ K_dual_S2
  have hZcore_reassoc :
      ((K_avoid_tor ∪ Z_Sraw_core) ∪ ((H2d_body5 ∪ Z_newStage6) ∪ T6.Φ '' r₂.surface.image)) =
        K_avoid_tor ∪ Z_core_new := by
    ext y; simp only [Z_core_new, mem_union]; tauto
  refine ⟨{
    V_priv := V_priv
    stage_new := fun q => (raw q).stage_new
    W_new := fun q => (raw q).W_new
    Φ_new := fun q => (raw q).Φ_new
    D_st := fun q => (raw q).D_st
    b₂' := B.b₂', S₂' := B.S₂', j' := B.j', S_B := B.S_B
    Λ_c := B.Λ_c, ρ_tor := B.ρ_tor, lam_tor := B.lam_tor, α_ext := α_ext, ρ_ext := ρ_ext
    δ_B := B.δ_B, ε_ext := ε_ext, δ_B' := δ_B'
    b_ext := b_ext, T_ext := T_ext3, D_ext := D_ext
    hΛc0 := B.hΛc0, hΛc2 := B.hΛc2, hρtor0 := B.hρtor_pos, hρtor4 := CG.hρtor4
    hlam0 := B.hlam0, hlam1 := B.hlam1, hρext0 := hρext0, hρext32 := hρext32
    hδB0 := B.hδB0, hδB8 := B.hδB8, hε0 := hε0, hδB'0 := hδB'0, hδB'4 := hδB'4
    hεΛ := by linarith
    hText_car_clean := fun y hy => by
      obtain ⟨hU, hN⟩ := hText3_UZ hy
      refine ⟨hU, ?_⟩
      rintro ((hKZ | hS2) | hR3)
      · rw [hZcore_reassoc] at hKZ; exact hN (Or.inl (Or.inl hKZ))
      · exact hN (Or.inl (Or.inr hS2))
      · exact hN (Or.inr hR3)
    hText_inter_D := hText3_inter_D
    hText_caps_disj_D := hText3_caps_disj_D
    hDext_injOn := hDext_injOn
    hDext_clean := fun y hyD => by
      obtain ⟨⟨hWU, _⟩, hNot⟩ := hDext_sub hyD
      refine ⟨hWU, ?_⟩
      rintro (hKZ | hS2)
      · rw [hZcore_reassoc] at hKZ
        rcases hKZ with hK | hZ
        · exact hNot (Or.inl (Or.inr hK))
        · exact hNot (Or.inr hZ)
      · exact hNot (Or.inl (Or.inl hS2))
    hDext_r3_to_SB := fun y hyD hyR3 => by
      rcases CG.hr3_partition hyR3 with (hIn | hS2) | hSB
      · exact ((hDext_sub hyD).1.2 (Or.inr hIn)).elim
      · exact ((hDext_sub hyD).2 (Or.inl (Or.inl hS2))).elim
      · exact hSB
    hDext_formula := hDext_formula
    hDext_hits := hDext_hits
    hSB_collar_r3 := CG.hSB_collar_r3
    hSB_core_clean := fun u hu_lo hu_hi => by
      obtain ⟨⟨hWU, hNotBase⟩, hMemR3⟩ := CG.hSB_core_clean_base u (by linarith only [hu_lo, hδB'4]) hu_hi
      refine ⟨hWU, ?_⟩
      rintro ((hK | hSr) | ((hB5 | hNew) | hR2))
      · exact hNotBase (Or.inl (Or.inl (Or.inl hK)))
      · exact hNotBase (Or.inl (Or.inl (Or.inr hSr)))
      · exact hNotBase (Or.inl (Or.inr (image_mono (s1_01_h2dBody5_sub_h2d dec i₁ i₂d) hB5)))
      · rcases mem_iUnion.mp hNew with ⟨q, hq⟩
        rcases hZnew_split_body5 q hq with hVq | hB5
        · exact (B.hVroom_sub (B.e_out.symm q.1) ((raw q).hV_sub hVq).1).2 (Or.inr hMemR3)
        · exact hNotBase (Or.inl (Or.inr (image_mono (s1_01_h2dBody5_sub_h2d dec i₁ i₂d) hB5)))
      · exact hNotBase (Or.inr hR2)
    huInv_open := CG.huInv_open
    hOff_core := fun u_p v_p hlo => CG.hOff_core u_p v_p (by linarith only [hlo, hδB'4])
    hS2'_disj_Kpriv := B.hS2_disj_Kpriv
    hVpriv_open := fun q => (raw q).hV_open.sdiff hKdual_cl
    hVpriv_sub_Uminus := fun q => sdiff_subset.trans (((raw q).hV_sub.trans sdiff_subset).trans ((B.hVroom_sub _).trans sdiff_subset))
    hVpriv_disj_r345 := fun q => Set.disjoint_left.mpr fun y hyV hyB5 => by
      have hyRaw := (raw q).hV_sub hyV.1
      rcases hyB5 with ⟨z, hz3 | hz45, rfl⟩
      · exact (B.hVroom_sub _ hyRaw.1).2 (Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hz3, rfl⟩))))
      · rcases mem_iUnion.mp hz45 with ⟨o', ho'⟩
        by_cases hqo : o' = q.1
        · subst hqo; exact hyRaw.2 (Or.inr ⟨z, ho', rfl⟩)
        · have hz_h3 : z ∈ (dec.h₃ i₁ i₂d o').support := by
            rcases ho' with hz4 | hz5
            · exact dec.eq₄ i₁ i₂d o' ▸ Tower.stage _ hz4
            · rcases mem_iUnion.mp hz5 with ⟨i₄, hi₄⟩
              exact dec.eq₄ i₁ i₂d o' ▸ Tower.child_subset _ i₄ (dec.eq₅ i₁ i₂d o' i₄ ▸ Tower.stage _ hi₄)
          by_cases hzb : z ∈ (dec.h₃ i₁ i₂d o').attachingBoundary.support
          · have hz_r3d : z ∈ r₃d.support := by
              have hgb := (ha₃d.entry o').framedCircle_image_eq
              exact r₃d.nostrict (r₃d.tips o' (hgb ▸ hzb))
            exact (B.hVroom_sub _ hyRaw.1).2 (Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hz_r3d, rfl⟩))))
          · have hmem_other : T6.Φ z ∈ B.V_room (B.e_out.symm o') := by
              have h1 := B.hVroom_h3 (B.e_out.symm o')
              rw [B.e_out.apply_symm_apply] at h1
              exact h1 ⟨z, ⟨hz_h3, hzb⟩, rfl⟩
            exact Set.disjoint_left.mp (B.hVroom_pw (fun h => hqo (B.e_out.symm.injective h).symm)) hyRaw.1 hmem_other
    hVpriv_disj_dual := fun q => Set.disjoint_left.mpr fun _ hyV hyK => hyV.2 hyK
    hVpriv_pw := fun _ _ hne => (hVraw_pw hne).mono sdiff_subset sdiff_subset
    hWn_open := fun q => (raw q).hW_open
    hSn_sub_W := fun q => (raw q).hS_W
    hSn_int_U := fun q => (raw q).hS_U
    hΦn_cd := fun q => (raw q).hΦ_cd
    hΦn_inj := fun q => (raw q).hΦ_inj
    hΦn_bij := fun q => (raw q).hΦ_bij
    hΦn_Uminus := fun q => (raw q).hΦ_Vroom.trans ((B.hVroom_sub _).trans sdiff_subset)
    hΦn_int_V := fun q y hy => by
      have hyRaw : y ∈ (raw q).V_priv := (raw q).hΦ_int_V hy
      have hyZ : y ∈ Z_newStage6 := by
        rcases hy with ⟨z, hz, rfl⟩; exact mem_iUnion.mpr ⟨q, z, (raw q).stage_new.nostrict hz, rfl⟩
      refine ⟨hyRaw, ?_⟩
      rintro ((hT | hD) | hS2)
      · exact (hText3_UZ hT).2 (Or.inl (Or.inl (Or.inr (Or.inr hyZ))))
      · exact (hDext_sub hD).2 (Or.inr (Or.inr hyZ))
      · exact (B.hVroom_sub _ ((raw q).hV_sub hyRaw).1).2 (Or.inl (Or.inl (Or.inl (Or.inr hS2))))
    hΦn_germ := fun q => (raw q).hΦ_germ
    hSn_germ := fun q => (raw q).hS_germ
    hDst_dif := fun q => (raw q).hD_dif
    hDst_germ := fun q => (raw q).hD_germ
    hDst_in_U := fun q => (raw q).hD_U
    hDst_avoid := fun q => (raw q).hD_avoid
    hDst_pw := fun q => (raw q).hD_pw }⟩

/-- **Master Single-Handle Prop. 18.1 Half-1 Resolver (`p1bStep3_uniDual_s1_resolve_single_handle`)**:
Standalone wrapper building `B : UniEngStage2BaseLiftPkg` internally and calling
`p1bStep3_uniDual_s1_resolve_from_baseLift`. -/
theorem p1bStep3_uniDual_s1_resolve_single_handle
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    (hUroom_o : IsOpen U_room)
    (hUroom_obs : Disjoint U_room OG.obstacleWExt)
    (hUminus_o : IsOpen U_minus)
    (hUminus_sub : U_minus ⊆ U_room)
    (hUminus_h2d : T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ⊆ U_minus)
    (hUroom_tor : T6.Φ '' ((dec.r₂ i₁).surface.chart ''
      (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))) ⊆ U_room)
    (hKtor_cl : IsClosed K_avoid_tor)
    (hKtor_disj_tor : Disjoint K_avoid_tor
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hKtor_disj_Uminus : Disjoint K_avoid_tor U_minus)
    (hZSraw_cl : IsClosed Z_Sraw_core)
    (hZSraw_disj_Uminus : Disjoint Z_Sraw_core U_minus)
    (hZSraw_disj_Ktori : Disjoint Z_Sraw_core
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    {K_priv : Set complexTwoSpace}
    (hKpriv_cpt : IsCompact K_priv)
    (hKpriv_sub_W : K_priv ⊆ T6.W)
    (hKpriv_disj_r2 : Disjoint K_priv (dec.r₂ i₁).surface.image)
    (U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace)
    (hUpriv_o : ∀ i₃ i₄ i₅, IsOpen (U_priv i₃ i₄ i₅))
    (hUpriv_disj_r45 : ∀ i₃ i₄ i₅, Disjoint (U_priv i₃ i₄ i₅)
      ((dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).support ∪
        ⋃ i₄', (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄').support))
    (hUpriv_pw : ∀ i₃, Pairwise fun q₁ q₂ : (Σ i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet,
        (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet) =>
      Disjoint (U_priv i₃ q₁.1 q₁.2) (U_priv i₃ q₂.1 q₂.2))
    (D_parent : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → ambientSelfMap)
    (hDpar_dif : ∀ i₃ i₄ i₅, DiffeoOn (D_parent i₃ i₄ i₅) (zeroSlice closedUnitDisk))
    (hDpar_germ : ∀ i₃ i₄ i₅, SameBoundaryGerm (D_parent i₃ i₄ i₅)
      ((dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).outletCircle i₅).chart)
    (hDpar_in_Upriv : ∀ i₃ i₄ i₅, D_parent i₃ i₄ i₅ '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv i₃ i₄ i₅) :
    Nonempty (UniDualS1ResolvedHandlePkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv U_priv) := by
  obtain ⟨B⟩ := p1bStep3_uniEng_build_stage2_baseLift T6 dec i₁ i₂
    hUroom_o hUminus_o hUminus_sub hUminus_h2d hUroom_tor hKtor_cl hKtor_disj_tor hKtor_disj_Uminus
    hZSraw_cl hZSraw_disj_Uminus hZSraw_disj_Ktori hKpriv_cpt hKpriv_sub_W hKpriv_disj_r2
  exact p1bStep3_uniDual_s1_resolve_from_baseLift T6 dec i₁ i₂ B
    hUroom_o hUroom_obs hUminus_sub hUminus_h2d hKtor_cl hKtor_disj_Uminus hZSraw_cl hZSraw_disj_Uminus
    U_priv hUpriv_o hUpriv_disj_r45 hUpriv_pw D_parent hDpar_dif hDpar_germ hDpar_in_Upriv

end S1ResolveHandle

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_s1_resolve_from_baseLift
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_s1_resolve_single_handle
