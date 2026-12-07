import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2C1_Stage2LiftAndConeRooms4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2B2_ResolveSingleR3Outlet4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2A_ExtSubGropeFactory4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_02B_LocalL175AndRaise4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C1B_RoomTMinus4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A2C2:
# Single-Handle Resolution (`(-)`-Side Stage-6 Replacement + Height-3 Exterior `(+)`-Dual `P1BStep3UniDualRoomTMinusPkg`)
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2C2_ResolveSingleHandle4D`)

Executes literal BKKPR Prop. 18.1 Half-1 resolution on ONE Stage-2 `(+)`-handle `(i₁, i₂)` (dual
`i₂d = p1bStep3_dualStage2Outlet dec i₂`) inside open rooms `U_minus ⊆ U_room`:
1. Calls `04A2C1.p1bStep3_uniEng_build_stage2_baseLift` -> `(S₂', S_B, G_A)` + pairwise-disjoint
   `r₃⁻`-outlet cone rooms `V_room x ⊆ U_minus`,
2. Runs `04A2B2.p1bStep3_uniEng_resolve_single_r3_outlet` on every `r₃⁻`-outlet `x` -> mutually
   carrier-disjoint height-1 children `(chNeg_h1 x, chPos_h1 x)` AND replacement balanced
   `(-)`-side Stage-6 stages `(V_priv, stage_new, W_new, Φ_new, D_st)` inside `U_minus`,
3. Reassembles `(G_subNeg, G_subPos)` via `04A2B1.p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2`,
4. Runs `04A2A.p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory` (`a = 2, a_out = 1`) -> height-2
   exterior `(+)`-dual `(T_ext_h2, D_ext)` disjoint from `K_avoid_tor ∪ Z_Sraw_core ∪ Z_newStage6 ∪ S₂' ∪ r₂ ∪ h₂d`,
5. Raises `T_ext_h2` from height `2 → 3` via `02B.p1bStep3_uniEng_raise_height2_to_height3_local`
   -> complete **`P1BStep3UniDualRoomTMinusPkg`** ready for `UniDual_03C2B` live slot splitting,
   while shrinking `V_priv` off `T_ext.carrier ∪ range D_ext.disc.framing ∪ S₂'.thickening`!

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

section ResolveSingleHandle

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Small Algebraic & Grope-Boundary Helpers -/

omit [SecondCountableTopology M] in
private lemma u04A2C2_height3_capsCarrier_disj_bdy
    {obs : Set M} {b : FramedDiskBoundary M obs} (G : SmoothModelGrope4D b 3) :
    Disjoint G.capsCarrier (Set.range b.map) := by
  rw [Set.disjoint_left]; rintro y (hA | hB) hyb
  · rcases mem_iUnion.mp hA with ⟨j, hy⟩
    have hopen_or_body : y ∈ (G.childA j).openCapsCarrier ∪ (G.childA j).bodyCarrier := by
      have h1 : ∀ {b' : FramedDiskBoundary M obs} (H : SmoothModelGrope4D b' 2),
          H.capsCarrier ⊆ H.openCapsCarrier ∪ H.bodyCarrier := fun H z hz => by
        rcases hz with h1 | h2
        · rcases mem_iUnion.mp h1 with ⟨l, hL | hR⟩
          · rcases mem_iUnion.mp hL with ⟨m, p, rfl⟩
            by_cases hp : ‖(p.1 : Euc2)‖ < 1
            · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, Or.inl (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
            · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
              let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
              have hb' : ((H.childA l).childA m).disc.framing p ∈ Set.range ((H.childA l).stage.toThickened.basisA m).map :=
                ⟨pa, (((H.childA l).childA m).disc.agrees_boundary pa).symm⟩
              exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((H.childA l).stage.toThickened.basisA_subset m hb'))⟩)))
          · rcases mem_iUnion.mp hR with ⟨m, p, rfl⟩
            by_cases hp : ‖(p.1 : Euc2)‖ < 1
            · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, Or.inr (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
            · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
              let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
              have hb' : ((H.childA l).childB m).disc.framing p ∈ Set.range ((H.childA l).stage.toThickened.basisB m).map :=
                ⟨pa, (((H.childA l).childB m).disc.agrees_boundary pa).symm⟩
              exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((H.childA l).stage.toThickened.basisB_subset m hb'))⟩)))
        · rcases mem_iUnion.mp h2 with ⟨l, hL | hR⟩
          · rcases mem_iUnion.mp hL with ⟨m, p, rfl⟩
            by_cases hp : ‖(p.1 : Euc2)‖ < 1
            · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
            · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
              let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
              have hb' : ((H.childB l).childA m).disc.framing p ∈ Set.range ((H.childB l).stage.toThickened.basisA m).map :=
                ⟨pa, (((H.childB l).childA m).disc.agrees_boundary pa).symm⟩
              exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((H.childB l).stage.toThickened.basisA_subset m hb'))⟩))
          · rcases mem_iUnion.mp hR with ⟨m, p, rfl⟩
            by_cases hp : ‖(p.1 : Euc2)‖ < 1
            · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
            · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
              let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
              have hb' : ((H.childB l).childB m).disc.framing p ∈ Set.range ((H.childB l).stage.toThickened.basisB m).map :=
                ⟨pa, (((H.childB l).childB m).disc.agrees_boundary pa).symm⟩
              exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((H.childB l).stage.toThickened.basisB_subset m hb'))⟩))
      exact h1 (G.childA j) hy
    rcases hopen_or_body with ho | hb
    · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inl j)) ho (SmoothModelGrope4D.bdry_subset_bodyCarrier G hyb)
    · have h0 : y ∈ (G.childA j).bodyCarrier ∩ G.stage.toThickened.thickening := ⟨hb, G.stage.toThickened.bdry_subset hyb⟩
      rw [G.childA_inter_stage j] at h0
      exact Set.disjoint_left.mp ((G.stage.torus_disjoint_bdry j).mono_left ((G.stage.basisA_subset_bdry j).trans sdiff_subset)) h0 hyb
  · rcases mem_iUnion.mp hB with ⟨j, hy⟩
    have h1 : ∀ {b' : FramedDiskBoundary M obs} (H : SmoothModelGrope4D b' 2),
        H.capsCarrier ⊆ H.openCapsCarrier ∪ H.bodyCarrier := fun H z hz => by
      rcases hz with h1 | h2
      · rcases mem_iUnion.mp h1 with ⟨l, hL | hR⟩
        · rcases mem_iUnion.mp hL with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, Or.inl (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((H.childA l).childA m).disc.framing p ∈ Set.range ((H.childA l).stage.toThickened.basisA m).map :=
              ⟨pa, (((H.childA l).childA m).disc.agrees_boundary pa).symm⟩
            exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((H.childA l).stage.toThickened.basisA_subset m hb'))⟩)))
        · rcases mem_iUnion.mp hR with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, Or.inr (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((H.childA l).childB m).disc.framing p ∈ Set.range ((H.childA l).stage.toThickened.basisB m).map :=
              ⟨pa, (((H.childA l).childB m).disc.agrees_boundary pa).symm⟩
            exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((H.childA l).stage.toThickened.basisB_subset m hb'))⟩)))
      · rcases mem_iUnion.mp h2 with ⟨l, hL | hR⟩
        · rcases mem_iUnion.mp hL with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((H.childB l).childA m).disc.framing p ∈ Set.range ((H.childB l).stage.toThickened.basisA m).map :=
              ⟨pa, (((H.childB l).childA m).disc.agrees_boundary pa).symm⟩
            exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((H.childB l).stage.toThickened.basisA_subset m hb'))⟩))
        · rcases mem_iUnion.mp hR with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((H.childB l).childB m).disc.framing p ∈ Set.range ((H.childB l).stage.toThickened.basisB m).map :=
              ⟨pa, (((H.childB l).childB m).disc.agrees_boundary pa).symm⟩
            exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((H.childB l).stage.toThickened.basisB_subset m hb'))⟩))
    rcases h1 (G.childB j) hy with ho | hb
    · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) ho (SmoothModelGrope4D.bdry_subset_bodyCarrier G hyb)
    · have h0 : y ∈ (G.childB j).bodyCarrier ∩ G.stage.toThickened.thickening := ⟨hb, G.stage.toThickened.bdry_subset hyb⟩
      rw [G.childB_inter_stage j] at h0
      exact Set.disjoint_left.mp ((G.stage.torus_disjoint_bdry j).mono_left ((G.stage.basisB_subset_bdry j).trans sdiff_subset)) h0 hyb

omit [SecondCountableTopology M] in
private lemma u04A2C2_child_subGrope_inter_stage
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
    have hopen_or_body : z ∈ C.openCapsCarrier ∪ C.bodyCarrier := by
      rcases hzC with h1 | h2
      · rcases mem_iUnion.mp h1 with ⟨l, hL | hR⟩
        · rcases mem_iUnion.mp hL with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, Or.inl (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((C.childA l).childA m).disc.framing p ∈ Set.range ((C.childA l).stage.toThickened.basisA m).map :=
              ⟨pa, (((C.childA l).childA m).disc.agrees_boundary pa).symm⟩
            exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((C.childA l).stage.toThickened.basisA_subset m hb'))⟩)))
        · rcases mem_iUnion.mp hR with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, Or.inr (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((C.childA l).childB m).disc.framing p ∈ Set.range ((C.childA l).stage.toThickened.basisB m).map :=
              ⟨pa, (((C.childA l).childB m).disc.agrees_boundary pa).symm⟩
            exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((C.childA l).stage.toThickened.basisB_subset m hb'))⟩)))
      · rcases mem_iUnion.mp h2 with ⟨l, hL | hR⟩
        · rcases mem_iUnion.mp hL with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((C.childB l).childA m).disc.framing p ∈ Set.range ((C.childB l).stage.toThickened.basisA m).map :=
              ⟨pa, (((C.childB l).childA m).disc.agrees_boundary pa).symm⟩
            exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((C.childB l).stage.toThickened.basisA_subset m hb'))⟩))
        · rcases mem_iUnion.mp hR with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((C.childB l).childB m).disc.framing p ∈ Set.range ((C.childB l).stage.toThickened.basisB m).map :=
              ⟨pa, (((C.childB l).childB m).disc.agrees_boundary pa).symm⟩
            exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (Or.inl ((C.childB l).stage.toThickened.basisB_subset m hb'))⟩))
    rcases hopen_or_body with ho | hb
    · exact Set.disjoint_left.mp (G.child_openCaps_disj_body x) ho (Or.inl (Or.inl hzS))
    · have hmem : z ∈ Set.range bC.map := hC_inter ▸ ⟨hb, hzS⟩
      -- Height-2 `capsCarrier` is disjoint from `Set.range bC.map`!
      rcases hzC with h1 | h2
      · rcases mem_iUnion.mp h1 with ⟨l, hL | hR⟩
        · rcases mem_iUnion.mp hL with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Set.disjoint_left.mp (G.child_openCaps_disj_body x)
              (Or.inl (mem_iUnion.mpr ⟨l, Or.inl (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
              (Or.inl (Or.inl hzS))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((C.childA l).childA m).disc.framing p ∈ Set.range ((C.childA l).stage.toThickened.basisA m).map :=
              ⟨pa, (((C.childA l).childA m).disc.agrees_boundary pa).symm⟩
            have h0 : ((C.childA l).childA m).disc.framing p ∈ (C.childA l).bodyCarrier ∩ C.stage.toThickened.thickening :=
              ⟨Or.inl (Or.inl ((C.childA l).stage.toThickened.basisA_subset m hb')), C.stage.toThickened.bdry_subset hmem⟩
            rw [C.childA_inter_stage l] at h0
            exact Set.disjoint_left.mp ((C.stage.torus_disjoint_bdry l).mono_left ((C.stage.basisA_subset_bdry l).trans sdiff_subset)) h0 hmem
        · rcases mem_iUnion.mp hR with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Set.disjoint_left.mp (G.child_openCaps_disj_body x)
              (Or.inl (mem_iUnion.mpr ⟨l, Or.inr (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
              (Or.inl (Or.inl hzS))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((C.childA l).childB m).disc.framing p ∈ Set.range ((C.childA l).stage.toThickened.basisB m).map :=
              ⟨pa, (((C.childA l).childB m).disc.agrees_boundary pa).symm⟩
            have h0 : ((C.childA l).childB m).disc.framing p ∈ (C.childA l).bodyCarrier ∩ C.stage.toThickened.thickening :=
              ⟨Or.inl (Or.inl ((C.childA l).stage.toThickened.basisB_subset m hb')), C.stage.toThickened.bdry_subset hmem⟩
            rw [C.childA_inter_stage l] at h0
            exact Set.disjoint_left.mp ((C.stage.torus_disjoint_bdry l).mono_left ((C.stage.basisA_subset_bdry l).trans sdiff_subset)) h0 hmem
      · rcases mem_iUnion.mp h2 with ⟨l, hL | hR⟩
        · rcases mem_iUnion.mp hL with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Set.disjoint_left.mp (G.child_openCaps_disj_body x)
              (Or.inr (mem_iUnion.mpr ⟨l, Or.inl (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
              (Or.inl (Or.inl hzS))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((C.childB l).childA m).disc.framing p ∈ Set.range ((C.childB l).stage.toThickened.basisA m).map :=
              ⟨pa, (((C.childB l).childA m).disc.agrees_boundary pa).symm⟩
            have h0 : ((C.childB l).childA m).disc.framing p ∈ (C.childB l).bodyCarrier ∩ C.stage.toThickened.thickening :=
              ⟨Or.inl (Or.inl ((C.childB l).stage.toThickened.basisA_subset m hb')), C.stage.toThickened.bdry_subset hmem⟩
            rw [C.childB_inter_stage l] at h0
            exact Set.disjoint_left.mp ((C.stage.torus_disjoint_bdry l).mono_left ((C.stage.basisB_subset_bdry l).trans sdiff_subset)) h0 hmem
        · rcases mem_iUnion.mp hR with ⟨m, p, rfl⟩
          by_cases hp : ‖(p.1 : Euc2)‖ < 1
          · exact Set.disjoint_left.mp (G.child_openCaps_disj_body x)
              (Or.inr (mem_iUnion.mpr ⟨l, Or.inr (mem_iUnion.mpr ⟨m, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
              (Or.inl (Or.inl hzS))
          · have h1' : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
            let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1'⟩
            have hb' : ((C.childB l).childB m).disc.framing p ∈ Set.range ((C.childB l).stage.toThickened.basisB m).map :=
              ⟨pa, (((C.childB l).childB m).disc.agrees_boundary pa).symm⟩
            have h0 : ((C.childB l).childB m).disc.framing p ∈ (C.childB l).bodyCarrier ∩ C.stage.toThickened.thickening :=
              ⟨Or.inl (Or.inl ((C.childB l).stage.toThickened.basisB_subset m hb')), C.stage.toThickened.bdry_subset hmem⟩
            rw [C.childB_inter_stage l] at h0
            exact Set.disjoint_left.mp ((C.stage.torus_disjoint_bdry l).mono_left ((C.stage.basisB_subset_bdry l).trans sdiff_subset)) h0 hmem
  rcases hyC with hyB | hyCaps
  · have hybC : y ∈ Set.range bC.map := hC_inter ▸ ⟨(C.subGrope hα hρ0 hρ32).2.1 hyB, hyS⟩
    exact (C.subGrope hα hρ0 hρ32).2.2.2.2 ▸ ⟨hyB, hybC⟩
  · exact (Set.disjoint_left.mp hC_caps_disj_S ((C.subGrope hα hρ0 hρ32).2.2.1 hyCaps) hyS).elim

/-! ## Section 2 — Single-Handle Resolution Output Package & Main Theorem -/

/-- The Stage 3–5 body of `dec.h₂ i₁ i₂d` (everything in `h₂ i₁ i₂d` except the old Stage-6 caps). -/
def uniEngH2Body5 {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂d : (dec.r₂ i₁).Outlet) : Set complexTwoSpace :=
  (dec.r₃ i₁ i₂d).support ∪
    ⋃ i₃ : (dec.r₃ i₁ i₂d).Outlet,
      ((dec.r₄ i₁ i₂d i₃).support ∪
        ⋃ i₄ : (dec.r₄ i₁ i₂d i₃).Outlet, (dec.r₅ i₁ i₂d i₃ i₄).support)

/-- Bundled single-handle resolution output for Prop. 18.1 Step 1:
- balanced `(-)`-side Stage-6 replacements `(V_priv, stage_new, W_new, Φ_new, D_st)` inside `U_minus`
  strictly avoiding `T_ext.carrier ∪ range D_ext.disc.framing`,
- height-3 exterior `(+)`-dual `(T_ext, D_ext)` avoiding `K_avoid_tor ∪ Z_Sraw_core ∪ body5 ∪ Z_newStage6 ∪ r₂ ∪ S₂'`,
  ready to assemble `P1BStep3UniDualRoomTMinusPkg` directly on the grafted tower `T6₁`! -/
structure UniEngResolvedHandlePkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (U_room U_minus K_avoid_tor Z_Sraw_core : Set M)
    (U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace)
    (K_priv : Set complexTwoSpace) where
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
  -- Height-3 exterior `(+)`-dual data (assembles `P1BStep3UniDualRoomTMinusPkg` on grafted `T6₁`):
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
    ((K_avoid_tor ∪ Z_Sraw_core ∪
      (T6.Φ '' uniEngH2Body5 dec i₁ (p1bStep3_dualStage2Outlet dec i₂) ∪
        (⋃ q, Φ_new q '' (stage_new q).support) ∪ T6.Φ '' (dec.r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening ∪ T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hText_inter_D : T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing = Set.range b_ext.map
  hText_caps_disj_D : Disjoint T_ext.capsCarrier (Set.range D_ext.disc.framing)
  hDext_injOn : InjOn D_ext.disc.framing univ
  hDext_clean : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W ∩ U_room) \
    ((K_avoid_tor ∪ Z_Sraw_core ∪
      (T6.Φ '' uniEngH2Body5 dec i₁ (p1bStep3_dualStage2Outlet dec i₂) ∪
        (⋃ q, Φ_new q '' (stage_new q).support) ∪ T6.Φ '' (dec.r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening)
  hDext_disj_Kpriv : Disjoint (Set.range D_ext.disc.framing) (T6.Φ '' K_priv)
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
      (K_avoid_tor ∪ Z_Sraw_core ∪
        (T6.Φ '' uniEngH2Body5 dec i₁ (p1bStep3_dualStage2Outlet dec i₂) ∪
          (⋃ q, Φ_new q '' (stage_new q).support) ∪ T6.Φ '' (dec.r₂ i₁).surface.image))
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
  -- Private `V_priv` & replacement Stage-6 chart-gluing properties:
  hVpriv_open : ∀ q, IsOpen (V_priv q)
  hVpriv_sub_Uminus : ∀ q, V_priv q ⊆ U_minus
  hVpriv_disj_r345 : ∀ q, Disjoint (V_priv q)
    (T6.Φ '' uniEngH2Body5 dec i₁ (p1bStep3_dualStage2Outlet dec i₂))
  hVpriv_disj_r2 : ∀ q, Disjoint (V_priv q) (T6.Φ '' (dec.r₂ i₁).surface.image)
  hVpriv_disj_r3 : ∀ q, Disjoint (V_priv q) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hVpriv_disj_TM : ∀ q, Disjoint (V_priv q) (T_ext.carrier ∪ Set.range D_ext.disc.framing)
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

set_option maxHeartbeats 6000000 in
/-- **Master Single-Handle Prop. 18.1 Half-1 Resolver (`p1bStep3_uniEng_resolve_single_handle`)**:
Resolves one Stage-2 `(+)`-handle `(i₁, i₂)` (dual `i₂d`) inside `U_minus ⊆ U_room`, producing
replacement balanced `(-)`-side Stage-6 stages AND a height-3 exterior `(+)`-dual `(T_ext, D_ext)`
completely avoiding `K_avoid_tor ∪ Z_Sraw_core ∪ body5 ∪ Z_newStage6 ∪ S₂' ∪ r₂`! -/
theorem p1bStep3_uniEng_resolve_single_handle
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
    (hZSraw_disj_r3 : Disjoint Z_Sraw_core (T6.Φ '' (dec.r₃ i₁ i₂).surface.image))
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
    {K_priv : Set complexTwoSpace}
    (hKpriv_cpt : IsCompact K_priv)
    (hKpriv_sub_W : K_priv ⊆ T6.W)
    (hKpriv_disj_r2 : Disjoint K_priv (dec.r₂ i₁).surface.image)
    (D_parent : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → ambientSelfMap)
    (hDpar_dif : ∀ i₃ i₄ i₅, DiffeoOn (D_parent i₃ i₄ i₅) (zeroSlice closedUnitDisk))
    (hDpar_germ : ∀ i₃ i₄ i₅, SameBoundaryGerm (D_parent i₃ i₄ i₅)
      ((dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).outletCircle i₅).chart)
    (hDpar_in_Upriv : ∀ i₃ i₄ i₅, D_parent i₃ i₄ i₅ '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv i₃ i₄ i₅) :
    Nonempty (UniEngResolvedHandlePkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core U_priv K_priv) := by
  classical
  let i₂d : (dec.r₂ i₁).Outlet := p1bStep3_dualStage2Outlet dec i₂
  have hi₂_ne : i₂d ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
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
  -- Step 1: Build Stage-2 base lift `(S₂', S_B, G_A)` and pairwise-disjoint `r₃⁻`-outlet cone rooms `V_room x`!
  obtain ⟨B⟩ := p1bStep3_uniEng_build_stage2_baseLift T6 dec i₁ i₂
    hUroom_o hUminus_o hUminus_sub hUminus_h2d hUroom_tor hKtor_cl hKtor_disj_tor hKtor_disj_Uminus
    hZSraw_cl hZSraw_disj_Uminus hZSraw_disj_Ktori hKpriv_cpt hKpriv_sub_W hKpriv_disj_r2
  have hρtor4 : B.ρ_tor < 1 / 4 := lt_of_le_of_lt B.hρtor_le (by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  -- Step 2: Fix exterior linking shifts `±α_ext` and thickness `ρ_ext`, then resolve every `r₃⁻`-outlet `x` via `04A2B2`!
  let α_ext : ℝ := gropeShiftBound 3
  have hαext0 : 0 < α_ext := by dsimp [α_ext, gropeShiftBound]; positivity
  have hαext_gb : |α_ext| ≤ gropeShiftBound 3 := by rw [abs_of_pos hαext0]
  have hnegα_gb : |-α_ext| ≤ gropeShiftBound 3 := by rw [abs_neg]; exact hαext_gb
  have hαext16 : α_ext ≤ 1 / 16 := (gropeShiftBound_le_200 3).trans (by norm_num)
  have hα_lt_pi : α_ext < Real.pi := by linarith [Real.two_le_pi]
  have hsin_α_pos : 0 < Real.sin α_ext := Real.sin_pos_of_pos_of_lt_pi hαext0 hα_lt_pi
  let ρ_ext : ℝ := min (Real.sin α_ext / 16) (1 / 64)
  have hρext0 : 0 < ρ_ext := lt_min (by positivity) (by norm_num)
  have hρext_sin : ρ_ext ≤ Real.sin α_ext / 8 := (min_le_left _ _).trans (by linarith)
  have hρext32 : ρ_ext ≤ 1 / 32 := (min_le_right _ _).trans (by norm_num)
  let θ₀ : ℝ := Real.arcsin (8 * α_ext)
  have h8α_pos : 0 < 8 * α_ext := by positivity
  have h8α_le1 : 8 * α_ext ≤ 1 := by linarith [gropeShiftBound_le_200 3]
  have hθ₀_pos : 0 < θ₀ := Real.arcsin_pos.mpr h8α_pos
  have hsin_θ₀ : Real.sin θ₀ = 8 * α_ext := Real.sin_arcsin (by linarith) h8α_le1
  have hθ₀_ge : 8 * α_ext ≤ θ₀ := by
    have h1 := Real.sin_le hθ₀_pos.le; linarith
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
  let bNeg (x : Idx3) : FramedDiskBoundary M OG.obstacleWExt :=
    (b_child x).subDisc (hαneg_16 x) hρext0 hρext32
  let bPos (x : Idx3) : FramedDiskBoundary M OG.obstacleWExt :=
    (b_child x).subDisc (hαpos_16 x) hρext0 hρext32
  let chNeg (x : Idx3) : SmoothModelGrope4D (bNeg x) 2 :=
    ((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).1
  let chPos (x : Idx3) : SmoothModelGrope4D (bPos x) 2 :=
    ((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).1
  let CovNeg : Set M := uniEngShiftedStageCover B.G_A hnegα_gb hρext0 hρext32
  let CovPos : Set M := uniEngShiftedStageCover B.G_A hαext_gb hρext0 hρext32
  let Z_avoid_x (x : Idx3) : Set M :=
    K_avoid_tor ∪ Z_Sraw_core ∪ CovNeg ∪ CovPos ∪ Set.range (bNeg x).map ∪ Set.range (bPos x).map
  have hCovNeg_cpt : IsCompact CovNeg := isCompact_uniEngShiftedStageCover B.G_A hnegα_gb hρext0 hρext32
  have hCovPos_cpt : IsCompact CovPos := isCompact_uniEngShiftedStageCover B.G_A hαext_gb hρext0 hρext32
  have hCov_disj_h3 : Disjoint (CovNeg ∪ CovPos) (⋃ o : r₃d.Outlet, T6.Φ '' (dec.h₃ i₁ i₂d o).support) := by
    refine Disjoint.union_left ?_ ?_
    · exact (B.hGA_shiftedCover_avoid (neg_ne_zero.mpr hαext0.ne') hnegα_gb hρext0
        (by rw [Real.sin_neg, abs_neg, abs_of_pos hsin_α_pos]; exact hρext_sin)).1
    · exact (B.hGA_shiftedCover_avoid hαext0.ne' hαext_gb hρext0
        (by rw [abs_of_pos hsin_α_pos]; exact hρext_sin)).1
  have hOut_ex : ∀ x : Idx3,
      Nonempty (UniEngSingleR3OutletOut (dec.r₄ i₁ i₂d (B.e_out x)) (dec.r₅ i₁ i₂d (B.e_out x))
        T6.Φ (B.V_room x) (Z_avoid_x x) (U_priv (B.e_out x)) (chNeg x) (chPos x)) := fun x => by
    let o := B.e_out x
    let r₄ := dec.r₄ i₁ i₂d o
    let h₄ := dec.h₄ i₁ i₂d o
    have ha₄ : (Tower.attach r₄ h₄).Admissible := dec.eq₄ i₁ i₂d o ▸ ha₃d.sub o
    have hh₃_W : (Tower.attach r₄ h₄).support ⊆ T6.W :=
      (dec.eq₄ i₁ i₂d o ▸ Tower.child_subset (dec.h₃ i₁ i₂d) o).trans (dec.eq₃ i₁ i₂d ▸ hh2d_W)
    have hZ_cl : IsClosed (Z_avoid_x x) :=
      ((((hKtor_cl.union hZSraw_cl).union hCovNeg_cpt.isClosed).union hCovPos_cpt.isClosed).union
        (isCompact_range (bNeg x).isEmbedding.continuous).isClosed).union
        (isCompact_range (bPos x).isEmbedding.continuous).isClosed
    have hchN_avoid := B.hGA_child_subGrope_avoid x (by rw [hαneg_eq_θ x]; exact hθ₀_pos) (hαneg_gb x) hρext0
      (by
        cases x with
        | inl _ => dsimp [α_neg_x]; rw [mul_neg, Real.arcsin_neg, Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
        | inr _ => dsimp [α_neg_x]; rw [mul_neg, Real.arcsin_neg, neg_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
    have hchP_avoid := B.hGA_child_subGrope_avoid x (by rw [hαpos_eq_θ x]; exact hθ₀_pos) (hαpos_gb x) hρext0
      (by
        cases x with
        | inl _ => dsimp [α_pos_x]; rw [hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
        | inr _ => dsimp [α_pos_x]; rw [Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
    have hZ_disj_h3 : Disjoint (Z_avoid_x x) (T6.Φ '' (Tower.attach r₄ h₄).support) := by
      have hEq3 : (Tower.attach r₄ h₄).support = (dec.h₃ i₁ i₂d o).support := congrArg Tower.support (dec.eq₄ i₁ i₂d o).symm
      rw [hEq3]
      have hh3_sub_U : T6.Φ '' (dec.h₃ i₁ i₂d o).support ⊆ U_minus :=
        (image_mono (congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.child_subset (dec.h₃ i₁ i₂d) o)).trans hUminus_h2d
      refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
        (hKtor_disj_Uminus.mono_right hh3_sub_U) (hZSraw_disj_Uminus.mono_right hh3_sub_U))
        (hCov_disj_h3.mono subset_union_left (subset_iUnion (fun o' => T6.Φ '' (dec.h₃ i₁ i₂d o').support) o)))
        (hCov_disj_h3.mono subset_union_right (subset_iUnion (fun o' => T6.Φ '' (dec.h₃ i₁ i₂d o').support) o)))
        (hchN_avoid.2.mono (SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x)) (image_mono subset_union_right)))
        (hchP_avoid.2.mono (SmoothModelGrope4D.bdry_subset_bodyCarrier (chPos x)) (image_mono subset_union_right))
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
    have hChN_sub : (chNeg x).carrier ⊆ (uniEngStageChild B.G_A x).carrier :=
      union_subset_union ((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).2.1
        ((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).2.2.1
    have hChP_sub : (chPos x).carrier ⊆ (uniEngStageChild B.G_A x).carrier :=
      union_subset_union ((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).2.1
        ((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).2.2.1
    have hNeg_U : (chNeg x).carrier \ Set.range (bNeg x).map ⊆ B.V_room x \ Z_avoid_x x := fun y ⟨hyC, hynb⟩ => by
      have hyV : y ∈ B.V_room x := B.hVroom_child x (hChN_sub hyC)
      refine ⟨hyV, ?_⟩
      rintro (((((hK | hZ) | hCN) | hCP) | hbN) | hbP)
      · exact Set.disjoint_left.mp hKtor_disj_Uminus hK (B.hVroom_sub x hyV).1
      · exact Set.disjoint_left.mp hZSraw_disj_Uminus hZ (B.hVroom_sub x hyV).1
      · exact hynb (u04A2C2_child_subGrope_inter_stage B.G_A x (hαneg_gb x) hρext0 hρext32
          ⟨hyC, uniEngShiftedStageCover_subset_thickening B.G_A hnegα_gb hρext0 hρext32 hCN⟩)
      · exact hynb (u04A2C2_child_subGrope_inter_stage B.G_A x (hαneg_gb x) hρext0 hρext32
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
          exact hynb (u04A2C2_child_subGrope_inter_stage B.G_A x (hαneg_gb x) hρext0 hρext32 ⟨Or.inr hyCaps, hyS⟩)
    have hPos_U : (chPos x).carrier \ Set.range (bPos x).map ⊆ B.V_room x \ Z_avoid_x x := fun y ⟨hyC, hynb⟩ => by
      have hyV : y ∈ B.V_room x := B.hVroom_child x (hChP_sub hyC)
      refine ⟨hyV, ?_⟩
      rintro (((((hK | hZ) | hCN) | hCP) | hbN) | hbP)
      · exact Set.disjoint_left.mp hKtor_disj_Uminus hK (B.hVroom_sub x hyV).1
      · exact Set.disjoint_left.mp hZSraw_disj_Uminus hZ (B.hVroom_sub x hyV).1
      · exact hynb (u04A2C2_child_subGrope_inter_stage B.G_A x (hαpos_gb x) hρext0 hρext32
          ⟨hyC, uniEngShiftedStageCover_subset_thickening B.G_A hnegα_gb hρext0 hρext32 hCN⟩)
      · exact hynb (u04A2C2_child_subGrope_inter_stage B.G_A x (hαpos_gb x) hρext0 hρext32
          ⟨hyC, uniEngShiftedStageCover_subset_thickening B.G_A hαext_gb hρext0 hρext32 hCP⟩)
      · rcases hyC with hyB | hyCaps
        · exact Set.disjoint_left.mp hBody_disj (SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x) hbN) hyB
        · have hyS : y ∈ B.G_A.stage.toThickened.thickening := by
            have hbC_sub : Set.range (bNeg x).map ⊆ Set.range (b_child x).map :=
              Set.range_comp_subset_range (subDiscAttachingCoord (hαneg_16 x) hρext0 hρext32) (b_child x).map
            cases x with
            | inl j => exact B.G_A.stage.toThickened.basisA_subset j (hbC_sub hbN)
            | inr j => exact B.G_A.stage.toThickened.basisB_subset j (hbC_sub hbN)
          exact hynb (u04A2C2_child_subGrope_inter_stage B.G_A x (hαpos_gb x) hρext0 hρext32 ⟨Or.inr hyCaps, hyS⟩)
      · exact hynb hbP
    have hr45_sub_body : r₄.support ∪ ⋃ i₄, (dec.r₅ i₁ i₂d o i₄).support ⊆ fplusTowerBody (dec.h₃ i₁ i₂d o) := by
      rw [dec.eq₄ i₁ i₂d o]
      refine union_subset (Tower.stage _ |> fun _ => subset_union_left) (iUnion_subset fun i₄ => ?_)
      refine (subset_iUnion (fun i₄' => fplusTowerBody (h₄ i₄')) i₄).trans subset_union_right |> fun h => ?_
      refine Subset.trans ?_ h
      rw [dec.eq₅ i₁ i₂d o i₄]; exact subset_union_left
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
      (hchN_avoid.1.mono_right (image_mono (hr45_sub_body.trans subset_union_right)))
      (hchP_avoid.1.mono_right (image_mono (hr45_sub_body.trans subset_union_right)))
      (hchN_avoid.2.mono_right (image_mono (dec.eq₄ i₁ i₂d o ▸ subset_union_right)))
      (hchP_avoid.2.mono_right (image_mono (dec.eq₄ i₁ i₂d o ▸ subset_union_right)))
      (U_priv o) (hUpriv_o o) (hUpriv_disj_r45 o) (hUpriv_pw o)
      (D_parent o) (hDpar_dif o) (hDpar_germ o) (hDpar_in_Upriv o)
  let out : ∀ x : Idx3, UniEngSingleR3OutletOut (dec.r₄ i₁ i₂d (B.e_out x)) (dec.r₅ i₁ i₂d (B.e_out x))
      T6.Φ (B.V_room x) (Z_avoid_x x) (U_priv (B.e_out x)) (chNeg x) (chPos x) :=
    fun x => Classical.choice (hOut_ex x)
  -- Re-index Stage-6 replacement data over `MinusIdx := Σ i₃ i₄, (dec.r₅ i₁ i₂d i₃ i₄).Outlet` via `B.e_out.symm`:
  let MinusIdx := Σ (i₃ : r₃d.Outlet) (i₄ : (dec.r₄ i₁ i₂d i₃).Outlet), (dec.r₅ i₁ i₂d i₃ i₄).Outlet
  let cast45 (i₃ : r₃d.Outlet) :
      (Σ i₄ : (dec.r₄ i₁ i₂d i₃).Outlet, (dec.r₅ i₁ i₂d i₃ i₄).Outlet) ≃
      (Σ i₄ : (dec.r₄ i₁ i₂d (B.e_out (B.e_out.symm i₃))).Outlet,
        (dec.r₅ i₁ i₂d (B.e_out (B.e_out.symm i₃)) i₄).Outlet) :=
    Equiv.cast (by rw [B.e_out.apply_symm_apply i₃])
  let V_priv_raw (q : MinusIdx) : Set M :=
    (out (B.e_out.symm q.1)).V_priv (cast45 q.1 ⟨q.2.1, q.2.2⟩)
  let stage_new (q : MinusIdx) : TowerStage .partiallyCapped :=
    (out (B.e_out.symm q.1)).stage_new (cast45 q.1 ⟨q.2.1, q.2.2⟩)
  let W_new (q : MinusIdx) : Set complexTwoSpace :=
    (out (B.e_out.symm q.1)).W_new (cast45 q.1 ⟨q.2.1, q.2.2⟩)
  let Φ_new (q : MinusIdx) : complexTwoSpace → M :=
    (out (B.e_out.symm q.1)).Φ_new (cast45 q.1 ⟨q.2.1, q.2.2⟩)
  let D_st (q : MinusIdx) : (stage_new q).Outlet → ambientSelfMap :=
    (out (B.e_out.symm q.1)).D_st (cast45 q.1 ⟨q.2.1, q.2.2⟩)
  have hRaw_props : ∀ q : MinusIdx,
      IsOpen (V_priv_raw q) ∧
      V_priv_raw q ⊆ B.V_room (B.e_out.symm q.1) \
        (Z_avoid_x (B.e_out.symm q.1) ∪ (out (B.e_out.symm q.1)).chNeg_h1.carrier ∪
          (out (B.e_out.symm q.1)).chPos_h1.carrier ∪
          T6.Φ '' ((dec.r₄ i₁ i₂d q.1).support ∪ ⋃ i₄, (dec.r₅ i₁ i₂d q.1 i₄).support)) ∧
      IsOpen (W_new q) ∧ (stage_new q).support ⊆ W_new q ∧
      (stage_new q).interiorSupport ⊆ U_priv q.1 q.2.1 q.2.2 ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_new q) (W_new q) ∧
      InjOn (Φ_new q) (W_new q) ∧
      (∀ y ∈ W_new q, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_new q y) ∘ Φ_new q) y)) ∧
      Φ_new q '' W_new q ⊆ B.V_room (B.e_out.symm q.1) ∧
      Φ_new q '' (stage_new q).interiorSupport ⊆ V_priv_raw q ∧
      Φ_new q =ᶠ[𝓝ˢ ((dec.r₅ i₁ i₂d q.1 q.2.1).outletCircle q.2.2).support] T6.Φ ∧
      SameBoundaryGerm (stage_new q).surface.attachingBoundary.chart ((dec.r₅ i₁ i₂d q.1 q.2.1).outletCircle q.2.2).chart ∧
      (∀ o, DiffeoOn (D_st q o) (zeroSlice closedUnitDisk)) ∧
      (∀ o, SameBoundaryGerm (D_st q o) ((stage_new q).outletCircle o).chart) ∧
      (∀ o, D_st q o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv q.1 q.2.1 q.2.2) ∧
      (∀ o, Disjoint (D_st q o '' zeroSlice (ball (0 : ℂ) 1)) (stage_new q).support) ∧
      Pairwise fun o₁ o₂ => Disjoint (D_st q o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st q o₂ '' zeroSlice (ball (0 : ℂ) 1)) := by
    rintro ⟨i₃, i₄, i₅⟩
    have hEq := B.e_out.apply_symm_apply i₃
    let x := B.e_out.symm i₃
    have hGen : ∀ {o₁ o₂ : r₃d.Outlet} (ho : o₁ = o₂)
        (O : UniEngSingleR3OutletOut (dec.r₄ i₁ i₂d o₁) (dec.r₅ i₁ i₂d o₁) T6.Φ
          (B.V_room x) (Z_avoid_x x) (U_priv o₁) (chNeg x) (chPos x))
        (j₄ : (dec.r₄ i₁ i₂d o₂).Outlet) (j₅ : (dec.r₅ i₁ i₂d o₂ j₄).Outlet),
        let p : (Σ a₄ : (dec.r₄ i₁ i₂d o₁).Outlet, (dec.r₅ i₁ i₂d o₁ a₄).Outlet) :=
          Equiv.cast (by rw [ho]) ⟨j₄, j₅⟩
        IsOpen (O.V_priv p) ∧
        O.V_priv p ⊆ B.V_room x \ (Z_avoid_x x ∪ O.chNeg_h1.carrier ∪ O.chPos_h1.carrier ∪
          T6.Φ '' ((dec.r₄ i₁ i₂d o₂).support ∪ ⋃ a₄, (dec.r₅ i₁ i₂d o₂ a₄).support)) ∧
        IsOpen (O.W_new p) ∧ (O.stage_new p).support ⊆ O.W_new p ∧
        (O.stage_new p).interiorSupport ⊆ U_priv o₂ j₄ j₅ ∧
        ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (O.Φ_new p) (O.W_new p) ∧
        InjOn (O.Φ_new p) (O.W_new p) ∧
        (∀ y ∈ O.W_new p, Function.Bijective (fderiv ℝ (chartAt Euc4 (O.Φ_new p y) ∘ O.Φ_new p) y)) ∧
        O.Φ_new p '' O.W_new p ⊆ B.V_room x ∧
        O.Φ_new p '' (O.stage_new p).interiorSupport ⊆ O.V_priv p ∧
        O.Φ_new p =ᶠ[𝓝ˢ ((dec.r₅ i₁ i₂d o₂ j₄).outletCircle j₅).support] T6.Φ ∧
        SameBoundaryGerm (O.stage_new p).surface.attachingBoundary.chart ((dec.r₅ i₁ i₂d o₂ j₄).outletCircle j₅).chart ∧
        (∀ o, DiffeoOn (O.D_st p o) (zeroSlice closedUnitDisk)) ∧
        (∀ o, SameBoundaryGerm (O.D_st p o) ((O.stage_new p).outletCircle o).chart) ∧
        (∀ o, O.D_st p o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv o₂ j₄ j₅) ∧
        (∀ o, Disjoint (O.D_st p o '' zeroSlice (ball (0 : ℂ) 1)) (O.stage_new p).support) ∧
        Pairwise fun o₁ o₂ => Disjoint (O.D_st p o₁ '' zeroSlice (ball (0 : ℂ) 1)) (O.D_st p o₂ '' zeroSlice (ball (0 : ℂ) 1)) := by
      rintro o₁ _ rfl O j₄ j₅
      exact ⟨O.hVpriv_open _, O.hVpriv_sub _, O.hWn_open _, O.hSn_sub_W _, O.hSn_int_U _,
        O.hΦn_cd _, O.hΦn_inj _, O.hΦn_bij _, O.hΦn_Vroom _, O.hΦn_int_V _,
        O.hΦn_germ _, O.hSn_germ _, O.hDst_dif _, O.hDst_germ _, O.hDst_in_U _, O.hDst_avoid _, O.hDst_pw _⟩
    exact hGen hEq (out x) i₄ i₅
  have hVraw_pw : Pairwise fun q₁ q₂ : MinusIdx => Disjoint (V_priv_raw q₁) (V_priv_raw q₂) := by
    rintro ⟨a₃, a₄, a₅⟩ ⟨b₃, b₄, b₅⟩ hne
    by_cases h3 : a₃ = b₃
    · subst h3
      have hp_ne : (⟨a₄, a₅⟩ : Σ i₄ : (dec.r₄ i₁ i₂d a₃).Outlet, (dec.r₅ i₁ i₂d a₃ i₄).Outlet) ≠ ⟨b₄, b₅⟩ := by
        intro h; exact hne (by cases h; rfl)
      exact (out (B.e_out.symm a₃)).hVpriv_pw (fun h => hp_ne ((cast45 a₃).injective h))
    · exact (B.hVroom_pw (fun h => h3 (B.e_out.symm.injective h))).mono
        ((hRaw_props ⟨a₃, a₄, a₅⟩).2.1.trans sdiff_subset)
        ((hRaw_props ⟨b₃, b₄, b₅⟩).2.1.trans sdiff_subset)
  let Z_newStage6 : Set M := ⋃ q : MinusIdx, Φ_new q '' (stage_new q).support
  have hZnew_cpt : IsCompact Z_newStage6 := by
    have : Finite r₃d.Outlet := inferInstance
    have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
    have : ∀ i₃ i₄, Finite (dec.r₅ i₁ i₂d i₃ i₄).Outlet := fun _ _ => inferInstance
    have : Finite MinusIdx := inferInstance
    exact isCompact_iUnion fun q =>
      (stage_new q).compact_support.image_of_continuousOn
        ((hRaw_props q).2.2.2.2.2.1.continuousOn.mono (hRaw_props q).2.2.2.1)
  let body5_h2d : Set complexTwoSpace := uniEngH2Body5 dec i₁ i₂d
  have hbody5_sub_h2d : body5_h2d ⊆ (dec.h₂ i₁ i₂d).support := by
    refine union_subset (dec.eq₃ i₁ i₂d ▸ Tower.stage _) (iUnion_subset fun i₃ => ?_)
    have hh3_sub : (dec.h₃ i₁ i₂d i₃).support ⊆ (dec.h₂ i₁ i₂d).support :=
      dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ i₃
    refine (union_subset (dec.eq₄ i₁ i₂d i₃ ▸ Tower.stage _) (iUnion_subset fun i₄ => ?_)).trans hh3_sub
    exact (dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.stage _).trans (dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄)
  have hbody5_cpt : IsCompact body5_h2d := by
    have : Finite r₃d.Outlet := inferInstance
    have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
    exact r₃d.compact_support.union (isCompact_iUnion fun i₃ =>
      (dec.r₄ i₁ i₂d i₃).compact_support.union (isCompact_iUnion fun i₄ => (dec.r₅ i₁ i₂d i₃ i₄).compact_support))
  have hZnew_split : ∀ q : MinusIdx, Φ_new q '' (stage_new q).support ⊆
      V_priv_raw q ∪ T6.Φ '' body5_h2d := by
    rintro q _ ⟨z, hz, rfl⟩
    by_cases hb : z ∈ (stage_new q).surface.attachingBoundary.support
    · right
      have hgb := (hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.1.framedCircle_image_eq
      have hz5 : z ∈ ((dec.r₅ i₁ i₂d q.1 q.2.1).outletCircle q.2.2).support := hgb ▸ hb
      have hΦeq : Φ_new q z = T6.Φ z :=
        Filter.EventuallyEq.eq_of_nhds ((hRaw_props q).2.2.2.2.2.2.2.2.2.2.1.filter_mono (nhds_le_nhdsSet hz5))
      rw [hΦeq]
      exact ⟨z, Or.inr (mem_iUnion.mpr ⟨q.1, Or.inr (mem_iUnion.mpr ⟨q.2.1, (dec.r₅ i₁ i₂d q.1 q.2.1).tips q.2.2 hz5⟩)⟩), rfl⟩
    · left
      exact (hRaw_props q).2.2.2.2.2.2.2.2.2.1 ⟨z, ⟨hz, hb⟩, rfl⟩
  -- Step 3: Build `R3_in` and 3-piece partition of `T6.Φ '' r₃.surface.image` (identical to `UniDual_03C1B` Step 6)!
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
  obtain ⟨uInv, _, _, huInv_surj, huInv_open⟩ :=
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
  -- Step 4: Call `04A2A.p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory` (`a = 2, a_out = 1`)!
  let E_caps_sh : Set M := ⋃ x : Idx3, (out x).chNeg_h1.capsCarrier ∪ (out x).chPos_h1.capsCarrier
  let E_open_sh : Set M := ⋃ x : Idx3, (out x).chNeg_h1.openCapsCarrier ∪ (out x).chPos_h1.openCapsCarrier
  have hEcaps_cpt : IsCompact E_caps_sh := isCompact_iUnion fun x =>
    (SmoothModelGrope4D.isCompact_capsCarrier (out x).chNeg_h1).union (SmoothModelGrope4D.isCompact_capsCarrier (out x).chPos_h1)
  have hEopen_sub_caps : E_open_sh ⊆ E_caps_sh := iUnion_mono fun x =>
    union_subset_union (step1_grope_openCaps_sub_caps (out x).chNeg_h1) (step1_grope_openCaps_sub_caps (out x).chPos_h1)
  have hEcaps_sub_Uminus : E_caps_sh ⊆ U_minus := iUnion_subset fun x => by
    have hSub : ∀ {b' : FramedDiskBoundary M OG.obstacleWExt} (H : SmoothModelGrope4D b' 1),
        H.carrier \ Set.range b'.map ⊆ B.V_room x \ (Z_avoid_x x ∪ _) →
        Set.range b'.map ⊆ U_minus → H.capsCarrier ⊆ U_minus := fun H hH hb y hy => by
      by_cases hyb : y ∈ Set.range b'.map
      · exact hb hyb
      · exact (B.hVroom_sub x (hH ⟨Or.inr hy, hyb⟩).1).1
    have hbN_U : Set.range (bNeg x).map ⊆ U_minus :=
      ((SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x)).trans (subset_union_left.trans
        (union_subset_union ((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).2.1
          ((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).2.2.1))).trans
        ((B.hVroom_child x).trans ((B.hVroom_sub x).trans sdiff_subset))
    have hbP_U : Set.range (bPos x).map ⊆ U_minus :=
      ((SmoothModelGrope4D.bdry_subset_bodyCarrier (chPos x)).trans (subset_union_left.trans
        (union_subset_union ((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).2.1
          ((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).2.2.1))).trans
        ((B.hVroom_child x).trans ((B.hVroom_sub x).trans sdiff_subset))
    exact union_subset
      (fun y hy => by
        by_cases hyb : y ∈ Set.range (bNeg x).map
        · exact hbN_U hyb
        · exact (B.hVroom_sub x ((out x).hNeg_car ⟨Or.inr hy, hyb⟩).1.1).1)
      (fun y hy => by
        by_cases hyb : y ∈ Set.range (bPos x).map
        · exact hbP_U hyb
        · exact (B.hVroom_sub x ((out x).hPos_car ⟨Or.inr hy, hyb⟩).1.1).1)
  have hEcaps_disj_S2 : Disjoint E_caps_sh B.S₂'.toThickened.thickening := by
    rw [Set.disjoint_left]; intro y hyE hyS
    rcases mem_iUnion.mp hyE with ⟨x, hyN | hyP⟩
    · by_cases hyb : y ∈ Set.range (bNeg x).map
      · have h1 : y ∈ (uniEngStageChild B.G_A x).carrier :=
          Or.inl (((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).2.1
            (SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x) hyb))
        exact (B.hVroom_sub x (B.hVroom_child x h1)).2 (Or.inl (Or.inl (Or.inl (Or.inr hyS))))
      · exact (B.hVroom_sub x ((out x).hNeg_car ⟨Or.inr hyN, hyb⟩).1.1).2 (Or.inl (Or.inl (Or.inl (Or.inr hyS))))
    · by_cases hyb : y ∈ Set.range (bPos x).map
      · have h1 : y ∈ (uniEngStageChild B.G_A x).carrier :=
          Or.inl (((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).2.1
            (SmoothModelGrope4D.bdry_subset_bodyCarrier (chPos x) hyb))
        exact (B.hVroom_sub x (B.hVroom_child x h1)).2 (Or.inl (Or.inl (Or.inl (Or.inr hyS))))
      · exact (B.hVroom_sub x ((out x).hPos_car ⟨Or.inr hyP, hyb⟩).1.1).2 (Or.inl (Or.inl (Or.inl (Or.inr hyS))))
  have hEcaps_disj_R3 : Disjoint E_caps_sh (T6.Φ '' r₃.surface.image) := by
    rw [Set.disjoint_left]; intro y hyE hr3
    rcases mem_iUnion.mp hyE with ⟨x, hyN | hyP⟩
    · by_cases hyb : y ∈ Set.range (bNeg x).map
      · have h1 : y ∈ (uniEngStageChild B.G_A x).carrier :=
          Or.inl (((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).2.1
            (SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x) hyb))
        exact (B.hVroom_sub x (B.hVroom_child x h1)).2 (Or.inr hr3)
      · exact (B.hVroom_sub x ((out x).hNeg_car ⟨Or.inr hyN, hyb⟩).1.1).2 (Or.inr hr3)
    · by_cases hyb : y ∈ Set.range (bPos x).map
      · have h1 : y ∈ (uniEngStageChild B.G_A x).carrier :=
          Or.inl (((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).2.1
            (SmoothModelGrope4D.bdry_subset_bodyCarrier (chPos x) hyb))
        exact (B.hVroom_sub x (B.hVroom_child x h1)).2 (Or.inr hr3)
      · exact (B.hVroom_sub x ((out x).hPos_car ⟨Or.inr hyP, hyb⟩).1.1).2 (Or.inr hr3)
  let Z_core : Set M := Z_Sraw_core ∪ T6.Φ '' body5_h2d ∪ T6.Φ '' r₂.surface.image ∪ Z_newStage6
  have hZcore_cl : IsClosed Z_core :=
    ((hZSraw_cl.union (hbody5_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono (hbody5_sub_h2d.trans hh2d_W))).isClosed).union
      (r₂.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₂_W)).isClosed).union hZnew_cpt.isClosed
  -- `Z_core` disjoint from `K_proj`:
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
    let φ : BoundaryS1 := ⟨rotAngle2D φ_a torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let wv : ClosedD2 := ⟨rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact ⟨((θ, φ), wv), ⟨roomT_extRadUnitProj_mem_torusPunctured2D hαext0 hαext16 hρext0 hρext32 h1 h2 h3, trivial⟩, rfl⟩
  have hZcore_disj_proj : Disjoint Z_core
      (B.S₂'.torusMap B.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
    have hH2d_r2_disj : Disjoint (T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' r₂.surface.image)
        (B.S₂'.torusMap B.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
          {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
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
      refine Disjoint.union_left ?_ ?_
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
        have hφ1 : ‖φ‖ = 1 := by dsimp [φ]; rw [norm_rotAngle2D, norm_torusAntiE0]
        have hwv1 : ‖wv‖ = 1 := by dsimp [wv]; rw [norm_rotAngle2D, norm_torusBaseE0]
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
    have hBody5_proj := hH2d_r2_disj.mono_left ((image_mono hbody5_sub_h2d).trans subset_union_left)
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      (B.hZ_Sraw_disj_proj hαext0 hαext16 hρext0 hρext_sin)
      hBody5_proj)
      (hH2d_r2_disj.mono_left subset_union_right)) ?_
    refine disjoint_iUnion_left.mpr fun q => Disjoint.mono_left (hZnew_split q) (Disjoint.union_left ?_ hBody5_proj)
    rw [Set.disjoint_left]; intro y hyV hyP
    exact (B.hVroom_sub (B.e_out.symm q.1) ((hRaw_props q).2.1 hyV).1).2
      (Or.inl (Or.inl (Or.inl (Or.inr (B.hS2'_thick ▸ hKproj_sub_S2 hyP)))))
  -- Sub-grope factory `hSubClean` feeding `04A2A`:
  let V_amb : Set M := (T6.Φ '' T6.W ∩ U_room) \ (E_caps_sh ∪ R3_in)
  have hVamb_o : IsOpen V_amb := (T6.openV.inter hUroom_o).sdiff (hEcaps_cpt.isClosed.union hR3in_cl)
  have hVamb_tor : B.S₂'.torusMap B.j' '' modelPuncturedTorus4D ⊆ V_amb := fun y hy => by
    have hS : y ∈ B.S₂'.toThickened.thickening := by rw [B.S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨B.j', hy⟩)
    exact ⟨(B.hS2'_tor_room hy).1, fun h => h.elim (fun hE => Set.disjoint_left.mp hEcaps_disj_S2 hE hS)
      (fun hR => Set.disjoint_left.mp hR3in_disj_tor hR hy)⟩
  have hTor_nK : Disjoint K_avoid_tor (B.S₂'.torusMap B.j' '' modelPuncturedTorus4D) :=
    Set.disjoint_right.mpr fun _ hy => (B.hS2'_tor_room hy).2
  have hBody5_split : ∀ (x : Idx3) {z : complexTwoSpace}, z ∈ body5_h2d →
      T6.Φ z ∈ T6.Φ '' r₃d.support ∨
      T6.Φ z ∈ T6.Φ '' ((dec.r₄ i₁ i₂d (B.e_out x)).support ∪ ⋃ i₄, (dec.r₅ i₁ i₂d (B.e_out x) i₄).support) ∨
      ∃ x' : Idx3, x' ≠ x ∧ T6.Φ z ∈ B.V_room x' := by
    intro x z hz
    rcases hz with hr3d | h45
    · exact Or.inl ⟨z, hr3d, rfl⟩
    · rcases mem_iUnion.mp h45 with ⟨i₃, hi₃⟩
      by_cases heq : i₃ = B.e_out x
      · subst heq; exact Or.inr (Or.inl ⟨z, hi₃, rfl⟩)
      · have hz_h3 : z ∈ (dec.h₃ i₁ i₂d i₃).support := by
          rcases hi₃ with h4 | h5
          · exact (dec.eq₄ i₁ i₂d i₃ ▸ Tower.stage _) h4
          · rcases mem_iUnion.mp h5 with ⟨i₄, hi₄⟩
            exact (dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄) ((dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.stage _) hi₄)
        by_cases hbd : z ∈ (dec.h₃ i₁ i₂d i₃).attachingBoundary.support
        · rw [(ha₃d.entry i₃).framedCircle_image_eq] at hbd
          exact Or.inl ⟨z, r₃d.body (r₃d.surface.outgoingBoundary_subset_interior i₃.1 hbd).1, rfl⟩
        · refine Or.inr (Or.inr ⟨B.e_out.symm i₃, fun h => heq (by rw [← h, B.e_out.apply_symm_apply]), ?_⟩)
          have hmem : T6.Φ z ∈ T6.Φ '' (dec.h₃ i₁ i₂d (B.e_out (B.e_out.symm i₃))).interiorSupport := by
            rw [B.e_out.apply_symm_apply]; exact ⟨z, ⟨hz_h3, hbd⟩, rfl⟩
          exact B.hVroom_h3 (B.e_out.symm i₃) hmem
  have hCh_in_Vroom : ∀ x : Idx3, (out x).chNeg_h1.carrier ⊆ B.V_room x ∧ (out x).chPos_h1.carrier ⊆ B.V_room x := fun x => by
    constructor
    · intro y hy
      by_cases hyb : y ∈ Set.range (bNeg x).map
      · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (hαneg_gb x) hρext0 hρext32).2.1
          (SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x) hyb)))
      · exact ((out x).hNeg_car ⟨hy, hyb⟩).1.1
    · intro y hy
      by_cases hyb : y ∈ Set.range (bPos x).map
      · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (hαpos_gb x) hρext0 hρext32).2.1
          (SmoothModelGrope4D.bdry_subset_bodyCarrier (chPos x) hyb)))
      · exact ((out x).hPos_car ⟨hy, hyb⟩).1.1
  have hCh_disj_Vraw : ∀ (x : Idx3) (q : MinusIdx),
      Disjoint (out x).chNeg_h1.carrier (V_priv_raw q) ∧ Disjoint (out x).chPos_h1.carrier (V_priv_raw q) := fun x q => by
    by_cases hq : B.e_out.symm q.1 = x
    · constructor
      · rw [Set.disjoint_left]; intro y hyN hyV
        have hsub := ((hRaw_props q).2.1 hyV).2
        rw [hq] at hsub; exact hsub (Or.inl (Or.inl (Or.inr hyN)))
      · rw [Set.disjoint_left]; intro y hyP hyV
        have hsub := ((hRaw_props q).2.1 hyV).2
        rw [hq] at hsub; exact hsub (Or.inl (Or.inr hyP))
    · constructor
      · exact (B.hVroom_pw (Ne.symm hq)).mono (hCh_in_Vroom x).1 ((hRaw_props q).2.1.trans sdiff_subset)
      · exact (B.hVroom_pw (Ne.symm hq)).mono (hCh_in_Vroom x).2 ((hRaw_props q).2.1.trans sdiff_subset)
  have hCh_h1_disj_Zcore : ∀ x : Idx3, Disjoint (out x).chNeg_h1.carrier Z_core ∧ Disjoint (out x).chPos_h1.carrier Z_core := by
    intro x
    have hchN_avoid := B.hGA_child_subGrope_avoid x (by rw [hαneg_eq_θ x]; exact hθ₀_pos) (hαneg_gb x) hρext0
      (by
        cases x with
        | inl _ => dsimp [α_neg_x]; rw [mul_neg, Real.arcsin_neg, Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
        | inr _ => dsimp [α_neg_x]; rw [mul_neg, Real.arcsin_neg, neg_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
    have hchP_avoid := B.hGA_child_subGrope_avoid x (by rw [hαpos_eq_θ x]; exact hθ₀_pos) (hαpos_gb x) hρext0
      (by
        cases x with
        | inl _ => dsimp [α_pos_x]; rw [hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
        | inr _ => dsimp [α_pos_x]; rw [Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
    have hGen : ∀ {b' : FramedDiskBoundary M OG.obstacleWExt} (H : SmoothModelGrope4D b' 1),
        H.carrier ⊆ B.V_room x →
        H.carrier \ Set.range b'.map ⊆ B.V_room x \
          (Z_avoid_x x ∪ T6.Φ '' ((dec.r₄ i₁ i₂d (B.e_out x)).support ∪ ⋃ i₄, (dec.r₅ i₁ i₂d (B.e_out x) i₄).support)) →
        Disjoint (Set.range b'.map) (T6.Φ '' (r₃d.support ∪ (dec.h₃ i₁ i₂d (B.e_out x)).support)) →
        (∀ q : MinusIdx, Disjoint H.carrier (V_priv_raw q)) →
        Disjoint H.carrier Z_core := fun H hH_V hH_car hb_disj hH_Vraw => by
      have hH_body5 : Disjoint H.carrier (T6.Φ '' body5_h2d) := by
        rw [Set.disjoint_left]; rintro y hyH ⟨z, hz, rfl⟩
        rcases hBody5_split x hz with hr3d | h45 | ⟨x', hne', hx'⟩
        · exact (B.hVroom_sub x (hH_V hyH)).2 (Or.inl (Or.inl (Or.inl (Or.inl hr3d))))
        · by_cases hyb : T6.Φ z ∈ Set.range b'.map
          · refine Set.disjoint_left.mp hb_disj hyb ?_
            rcases h45 with ⟨z', hz', hEq'⟩
            have hz'_h3 : z' ∈ (dec.h₃ i₁ i₂d (B.e_out x)).support := by
              rcases hz' with h4 | h5
              · exact (dec.eq₄ i₁ i₂d (B.e_out x) ▸ Tower.stage _) h4
              · rcases mem_iUnion.mp h5 with ⟨i₄, hi₄⟩
                exact (dec.eq₄ i₁ i₂d (B.e_out x) ▸ Tower.child_subset _ i₄) ((dec.eq₅ i₁ i₂d (B.e_out x) i₄ ▸ Tower.stage _) hi₄)
            exact ⟨z', Or.inr hz'_h3, hEq'⟩
          · exact (hH_car ⟨hyH, hyb⟩).2 (Or.inr h45)
        · exact Set.disjoint_left.mp (B.hVroom_pw hne') hx' (hH_V hyH)
      rw [Set.disjoint_left]; intro y hyH hyZ
      rcases hyZ with ((hSraw | hb5) | hr2) | hNew
      · exact Set.disjoint_left.mp hZSraw_disj_Uminus hSraw (B.hVroom_sub x (hH_V hyH)).1
      · exact Set.disjoint_left.mp hH_body5 hyH hb5
      · exact (B.hVroom_sub x (hH_V hyH)).2 (Or.inl (Or.inr hr2))
      · rcases mem_iUnion.mp hNew with ⟨q, hq⟩
        rcases hZnew_split q hq with hV | hb5
        · exact Set.disjoint_left.mp (hH_Vraw q) hyH hV
        · exact Set.disjoint_left.mp hH_body5 hyH hb5
    refine ⟨hGen (out x).chNeg_h1 (hCh_in_Vroom x).1 ((out x).hNeg_car.trans diff_subset)
        (hchN_avoid.2.mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier (chNeg x)))
        (fun q => (hCh_disj_Vraw x q).1),
      hGen (out x).chPos_h1 (hCh_in_Vroom x).2 ((out x).hPos_car.trans diff_subset)
        (hchP_avoid.2.mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier (chPos x)))
        (fun q => (hCh_disj_Vraw x q).2)⟩
  have hSubClean : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32),
      let G_A_cut := (B.G_A.shrinkOuterCollar hc0 hc).1
      let b_cut := u04A2A_gropeBdry G_A_cut
      have hnegα : |-α_ext| ≤ gropeShiftBound 3 := by rw [abs_neg, abs_of_pos hαext0]
      have hαabs : |α_ext| ≤ gropeShiftBound 3 := by rw [abs_of_pos hαext0]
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
        Disjoint G_subNeg.carrier Z_core ∧
        Disjoint G_subPos.carrier Z_core := by
    intro c hc0 hc G_A_cut b_cut hnegα hαabs hnegα16 hαabs16 hρ32
    have hBodySub_A : ∀ j, SmoothModelGrope4D.bodyCarrier (out (Sum.inl j)).chNeg_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childA j)
          (abs_arcsin_eight_le_gropeShiftBound hnegα) hρext0 hρ32).1 := fun j y hy => by
      rw [(out (Sum.inl j)).hNeg_body] at hy; exact Or.inl (Or.inl hy)
    have hBodySub_B : ∀ j, SmoothModelGrope4D.bodyCarrier (out (Sum.inr j)).chNeg_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childB j)
          (show |-Real.arcsin (8 * (-α_ext))| ≤ gropeShiftBound 2 by
            rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hnegα) hρext0 hρ32).1 := fun j y hy => by
      rw [(out (Sum.inr j)).hNeg_body] at hy; exact Or.inl (Or.inl hy)
    have hOpenN_disj : ∀ x : Idx3, Disjoint (out x).chNeg_h1.openCapsCarrier
        (uniEngShiftedStageCover B.G_A hnegα hρext0 hρ32 ∪
          (⋃ l, (out (Sum.inl l)).chNeg_h1.bodyCarrier) ∪
          (⋃ l, (out (Sum.inr l)).chNeg_h1.bodyCarrier)) := fun x => by
      rw [Set.disjoint_left]; intro y hyO hBad
      have hO := (out x).hNeg_open hyO
      rcases hBad with (hCov | hLA) | hLB
      · exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCov)))))
      · rcases mem_iUnion.mp hLA with ⟨l, hl⟩
        by_cases hxl : x = Sum.inl l
        · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (out (Sum.inl l)).chNeg_h1) hyO hl
        · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).1 (Or.inl hl))
      · rcases mem_iUnion.mp hLB with ⟨l, hl⟩
        by_cases hxl : x = Sum.inr l
        · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (out (Sum.inr l)).chNeg_h1) hyO hl
        · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).1 (Or.inl hl))
    obtain ⟨G_subNeg, hSN_body, hSN_caps, hSN_open, hSN_car⟩ :=
      p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2 B.G_A hnegα hρext0 hρ32
        (fun j => (out (Sum.inl j)).chNeg_h1) (fun j => (out (Sum.inr j)).chNeg_h1)
        hBodySub_A hBodySub_B (fun j => hOpenN_disj (Sum.inl j)) (fun j => hOpenN_disj (Sum.inr j)) hc0 hc
    have hBodySub_AP : ∀ j, SmoothModelGrope4D.bodyCarrier (out (Sum.inl j)).chPos_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childA j)
          (abs_arcsin_eight_le_gropeShiftBound hαabs) hρext0 hρ32).1 := fun j y hy => by
      rw [(out (Sum.inl j)).hPos_body] at hy; exact Or.inl (Or.inl hy)
    have hBodySub_BP : ∀ j, SmoothModelGrope4D.bodyCarrier (out (Sum.inr j)).chPos_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childB j)
          (show |-Real.arcsin (8 * α_ext)| ≤ gropeShiftBound 2 by
            rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hαabs) hρext0 hρ32).1 := fun j y hy => by
      rw [(out (Sum.inr j)).hPos_body] at hy; exact Or.inl (Or.inl hy)
    have hOpenP_disj : ∀ x : Idx3, Disjoint (out x).chPos_h1.openCapsCarrier
        (uniEngShiftedStageCover B.G_A hαabs hρext0 hρ32 ∪
          (⋃ l, (out (Sum.inl l)).chPos_h1.bodyCarrier) ∪
          (⋃ l, (out (Sum.inr l)).chPos_h1.bodyCarrier)) := fun x => by
      rw [Set.disjoint_left]; intro y hyO hBad
      have hO := (out x).hPos_open hyO
      rcases hBad with (hCov | hLA) | hLB
      · exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inr hCov))))
      · rcases mem_iUnion.mp hLA with ⟨l, hl⟩
        by_cases hxl : x = Sum.inl l
        · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (out (Sum.inl l)).chPos_h1) hyO hl
        · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).2 (Or.inl hl))
      · rcases mem_iUnion.mp hLB with ⟨l, hl⟩
        by_cases hxl : x = Sum.inr l
        · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (out (Sum.inr l)).chPos_h1) hyO hl
        · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).2 (Or.inl hl))
    obtain ⟨G_subPos, hSP_body, hSP_caps, hSP_open, hSP_car⟩ :=
      p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2 B.G_A hαabs hρext0 hρ32
        (fun j => (out (Sum.inl j)).chPos_h1) (fun j => (out (Sum.inr j)).chPos_h1)
        hBodySub_AP hBodySub_BP (fun j => hOpenP_disj (Sum.inl j)) (fun j => hOpenP_disj (Sum.inr j)) hc0 hc
    have hStage_disj_Zcore : ∀ {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
        (hρs : ρ_ext ≤ |Real.sin β| / 8)
        (hCov_sub : uniEngShiftedStageCover B.G_A hβ hρext0 hρ32 ⊆ CovNeg ∪ CovPos),
        Disjoint ((G_A_cut.rotNegPiDivTwo.stage.subStage (hβ.trans (gropeShiftBound_le_200 3)) hρext0 hρ32).toThickened.thickening) Z_core := by
      intro β hβ0 hβ hρs hCov_sub
      have hSub_cov := shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hβ hρext0 hρ32 hc0 hc
      have hSub_GA : ((G_A_cut.rotNegPiDivTwo.stage.subStage (hβ.trans (gropeShiftBound_le_200 3)) hρext0 hρ32).toThickened.thickening) ⊆
          B.G_A.carrier :=
        hSub_cov.trans ((uniEngShiftedStageCover_subset_thickening B.G_A hβ hρext0 hρ32).trans
          (fun _ hy => Or.inl (Or.inl (Or.inl hy))))
      have hDisj_h2d := (B.hGA_shiftedCover_avoid hβ0 hβ hρext0 hρs).2 hc0 hc
      rw [Set.disjoint_left]; intro y hyS hyZ
      rcases hyZ with ((hSraw | hb5) | hr2) | hNew
      · exact Set.disjoint_left.mp B.hGA_car_disj_ZSraw (hSub_GA hyS) hSraw
      · exact Set.disjoint_left.mp hDisj_h2d hyS (image_mono hbody5_sub_h2d hb5)
      · exact Set.disjoint_left.mp B.hGA_car_disj_r2 (hSub_GA hyS) hr2
      · rcases mem_iUnion.mp hNew with ⟨q, hq⟩
        rcases hZnew_split q hq with hV | hb5
        · rcases hCov_sub (hSub_cov hyS) with hCN | hCP
          · exact ((hRaw_props q).2.1 hV).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCN)))))))
          · exact ((hRaw_props q).2.1 hV).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCP))))))
        · exact Set.disjoint_left.mp hDisj_h2d hyS (image_mono hbody5_sub_h2d hb5)
    refine ⟨G_subNeg, G_subPos, hSN_body, hSP_body, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSN_caps]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
      · exact subset_union_left.trans (subset_iUnion (fun x => (out x).chNeg_h1.capsCarrier ∪ (out x).chPos_h1.capsCarrier) (Sum.inl j))
      · exact subset_union_left.trans (subset_iUnion (fun x => (out x).chNeg_h1.capsCarrier ∪ (out x).chPos_h1.capsCarrier) (Sum.inr j))
    · rw [hSP_caps]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
      · exact subset_union_right.trans (subset_iUnion (fun x => (out x).chNeg_h1.capsCarrier ∪ (out x).chPos_h1.capsCarrier) (Sum.inl j))
      · exact subset_union_right.trans (subset_iUnion (fun x => (out x).chNeg_h1.capsCarrier ∪ (out x).chPos_h1.capsCarrier) (Sum.inr j))
    · rw [hSN_open]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
      · exact subset_union_left.trans (subset_iUnion (fun x => (out x).chNeg_h1.openCapsCarrier ∪ (out x).chPos_h1.openCapsCarrier) (Sum.inl j))
      · exact subset_union_left.trans (subset_iUnion (fun x => (out x).chNeg_h1.openCapsCarrier ∪ (out x).chPos_h1.openCapsCarrier) (Sum.inr j))
    · rw [hSP_open]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
      · exact subset_union_right.trans (subset_iUnion (fun x => (out x).chNeg_h1.openCapsCarrier ∪ (out x).chPos_h1.openCapsCarrier) (Sum.inl j))
      · exact subset_union_right.trans (subset_iUnion (fun x => (out x).chNeg_h1.openCapsCarrier ∪ (out x).chPos_h1.openCapsCarrier) (Sum.inr j))
    · rw [hSN_open, Set.disjoint_left]; intro y hyO hyPB
      have hyx : ∃ x : Idx3, y ∈ (out x).chNeg_h1.openCapsCarrier := by
        rcases hyO with hA | hB
        · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact ⟨Sum.inl j, hj⟩
        · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact ⟨Sum.inr j, hj⟩
      rcases hyx with ⟨x, hx⟩
      have hO := (out x).hNeg_open hx
      rcases hSP_car (Or.inl hyPB) with (hSt | hPA) | hPB
      · have hCP : y ∈ CovPos := shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hαabs hρext0 hρ32 hc0 hc hSt
        exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inr hCP))))
      · rcases mem_iUnion.mp hPA with ⟨l, hl⟩
        by_cases hxl : x = Sum.inl l
        · subst hxl; exact Set.disjoint_left.mp (out (Sum.inl l)).hPair_disj (Or.inr (step1_grope_openCaps_sub_caps _ hx)) hl
        · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).2 hl)
      · rcases mem_iUnion.mp hPB with ⟨l, hl⟩
        by_cases hxl : x = Sum.inr l
        · subst hxl; exact Set.disjoint_left.mp (out (Sum.inr l)).hPair_disj (Or.inr (step1_grope_openCaps_sub_caps _ hx)) hl
        · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).2 hl)
    · rw [hSP_open, Set.disjoint_left]; intro y hyO hyNB
      have hyx : ∃ x : Idx3, y ∈ (out x).chPos_h1.openCapsCarrier := by
        rcases hyO with hA | hB
        · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact ⟨Sum.inl j, hj⟩
        · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact ⟨Sum.inr j, hj⟩
      rcases hyx with ⟨x, hx⟩
      have hO := (out x).hPos_open hx
      rcases hSN_car (Or.inl hyNB) with (hSt | hNA) | hNB
      · have hCN : y ∈ CovNeg := shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hnegα hρext0 hρ32 hc0 hc hSt
        exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCN)))))
      · rcases mem_iUnion.mp hNA with ⟨l, hl⟩
        by_cases hxl : x = Sum.inl l
        · subst hxl; exact Set.disjoint_left.mp (out (Sum.inl l)).hPair_disj hl (Or.inr (step1_grope_openCaps_sub_caps _ hx))
        · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).1 hl)
      · rcases mem_iUnion.mp hNB with ⟨l, hl⟩
        by_cases hxl : x = Sum.inr l
        · subst hxl; exact Set.disjoint_left.mp (out (Sum.inr l)).hPair_disj hl (Or.inr (step1_grope_openCaps_sub_caps _ hx))
        · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).1 hl)
    · refine Disjoint.mono_left hSN_car (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
      · exact hStage_disj_Zcore (neg_ne_zero.mpr hαext0.ne') hnegα
          (by rw [Real.sin_neg, abs_neg, abs_of_pos hsin_α_pos]; exact hρext_sin) subset_union_left
      · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inl j)).1
      · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inr j)).1
    · refine Disjoint.mono_left hSP_car (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
      · exact hStage_disj_Zcore hαext0.ne' hαabs (by rw [abs_of_pos hsin_α_pos]; exact hρext_sin) subset_union_right
      · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inl j)).2
      · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inr j)).2
  let A_avoid : Set M := K_avoid_tor ∪ (⋃ o : r₃d.Outlet, T6.Φ '' (dec.h₃ i₁ i₂d o).support) ∪ T6.Φ '' K_priv
  have hAavoid_cl : IsClosed A_avoid := by
    have : Finite r₃d.Outlet := inferInstance
    exact (hKtor_cl.union (isClosed_iUnion_of_finite fun o =>
      ((dec.h₃ i₁ i₂d o).compact_support.image_of_continuousOn
        (T6.smooth.continuousOn.mono ((dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ o).trans hh2d_W))).isClosed)).union
      (hKpriv_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono hKpriv_sub_W)).isClosed
  have hAavoid_tor : Disjoint A_avoid (B.S₂'.torusMap B.j' '' modelPuncturedTorus4D) := by
    have htor_sub : B.S₂'.torusMap B.j' '' modelPuncturedTorus4D ⊆ B.S₂'.toThickened.thickening := by
      intro y hy; rw [B.S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨B.j', hy⟩)
    exact Disjoint.union_left (Disjoint.union_left hTor_nK
      (disjoint_iUnion_left.mpr fun o => (B.hS2_disj_h3all o).symm.mono_right htor_sub))
      (B.hS2_disj_Kpriv.symm.mono_right htor_sub)
  obtain ⟨ε_ext, δ_B', b_ext, T_ext_h2, D_ext, hε0, _, _, hδB'0, hδB'4, hεΛ_half,
      hTh2_body_sub, hTh2_caps_sub, _, hTh2_body_Z, hTh2_caps_Z,
      hTh2_disj_S2, hTh2_disj_SB, hTh2_inter_D, hDext_injOn, hDext_sub, hDext_Z, _,
      hDext_formula, hDext_hits⟩ :=
    p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory (a := 2) (a_out := 1)
      B.S₂' B.j' B.G_A B.S_B
      B.hδA0 B.hδA8 B.hΛc0 B.hΛc2 B.hδB0 B.hδB8 B.hΛc0 B.hΛc2 B.hGA_col B.hSB_col
      B.hGA_inter_S2 B.hSB_inter_S2 B.hGA_disj_SB
      (ε_max := 1 / 8) (by norm_num) hαext0 le_rfl hρext0 hρext_sin
      V_amb hVamb_o hVamb_tor (hW_obs.mono_left (sdiff_subset.trans inter_subset_left))
      E_caps_sh E_open_sh
      (Set.disjoint_left.mpr fun _ h ho => h.2 (Or.inl (hEopen_sub_caps ho)))
      A_avoid hAavoid_cl hAavoid_tor Z_core hZcore_cl hZcore_disj_proj hSubClean
  -- Step 5: Raise `T_ext_h2` from height `2 → 3` via `02B` inside `U_raise`!
  have hTh2_car_clean : T_ext_h2.carrier ⊆ U_room \ ((K_avoid_tor ∪ Z_core) ∪ B.S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image) := by
    rintro y (hb | hc)
    · have hR : y ∈ U_room := by
        rcases hTh2_body_sub hb with hGA | ⟨hV, _⟩
        · exact B.hGA_room (Or.inl hGA)
        · exact hV.1.2
      have hnK : y ∉ K_avoid_tor := by
        rcases hTh2_body_sub hb with hGA | ⟨_, hnot⟩
        · exact Set.disjoint_left.mp B.hGA_car_nK (Or.inl hGA)
        · exact fun h => hnot (Or.inl (Or.inr (Or.inl (Or.inl h))))
      have hnZ : y ∉ Z_core := Set.disjoint_left.mp hTh2_body_Z hb
      have hnS2 : y ∉ B.S₂'.toThickened.thickening := Set.disjoint_left.mp hTh2_disj_S2 hb
      have hnR3 : y ∉ T6.Φ '' r₃.surface.image := fun hr3 => by
        rcases hr3_partition hr3 with (hR3 | hS2) | hSB
        · rcases hTh2_body_sub hb with hGA | ⟨hV, _⟩
          · exact Set.disjoint_left.mp B.hGA_car_disj_r3 (Or.inl hGA) hr3
          · exact hV.2 (Or.inr hR3)
        · exact hnS2 hS2
        · exact Set.disjoint_left.mp hTh2_disj_SB hb (B.S_B.toThickened.coreSurface_subset hSB)
      exact ⟨hR, fun h => h.elim (fun h1 => h1.elim (fun h2 => h2.elim hnK hnZ) hnS2) hnR3⟩
    · have hE := hTh2_caps_sub hc
      exact ⟨hUminus_sub (hEcaps_sub_Uminus hE), fun h => h.elim (fun h1 => h1.elim
        (fun h2 => h2.elim (Set.disjoint_left.mp hKtor_disj_Uminus · (hEcaps_sub_Uminus hE))
          (Set.disjoint_left.mp hTh2_caps_Z hc))
        (Set.disjoint_left.mp hEcaps_disj_S2 hE))
        (Set.disjoint_left.mp hEcaps_disj_R3 hE)⟩
  let U_raise : Set M := U_room \ ((K_avoid_tor ∪ Z_core) ∪ B.S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image ∪ Set.range D_ext.disc.framing)
  have hUraise_o : IsOpen U_raise := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    have : CompactSpace StandardHandle := inferInstance
    exact hUroom_o.sdiff (((((hKtor_cl.union hZcore_cl).union B.S₂'.toThickened.isCompact_thickening.isClosed).union
      (r₃.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₃_W)).isClosed).union
      (isCompact_range D_ext.disc.framing.continuous).isClosed))
  have hTh2_raise : T_ext_h2.carrier \ Set.range b_ext.map ⊆ U_raise := fun y ⟨hyC, hynb⟩ => by
    have hcl := hTh2_car_clean hyC
    refine ⟨hcl.1, fun h => h.elim hcl.2 fun hD => ?_⟩
    rcases hyC with hb | hc
    · exact hynb (hTh2_inter_D ▸ ⟨hb, hD⟩)
    · exact (hDext_sub hD).1.2 (Or.inl (hTh2_caps_sub hc))
  obtain ⟨T_ext, hText_raise⟩ :=
    p1bStep3_uniEng_raise_height2_to_height3_local P.orient T_ext_h2 U_raise hUraise_o
      (hUroom_obs.mono_left sdiff_subset) hTh2_raise
  have hText_car_clean_core : T_ext.carrier ⊆ U_room \ ((K_avoid_tor ∪ Z_core) ∪ B.S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image) := fun y hy => by
    by_cases hyb : y ∈ Set.range b_ext.map
    · exact hTh2_car_clean (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext_h2 hyb))
    · have hr := hText_raise ⟨hy, hyb⟩
      exact ⟨hr.1, fun h => hr.2 (Or.inl h)⟩
  have hText_inter_D : T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing = Set.range b_ext.map := by
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext)
      (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, D_ext.disc.agrees_boundary p⟩))
    rintro y ⟨hyB, hyD⟩
    by_contra hynb
    exact (hText_raise ⟨Or.inl hyB, hynb⟩).2 (Or.inr hyD)
  have hText_caps_disj_D : Disjoint T_ext.capsCarrier (Set.range D_ext.disc.framing) := by
    rw [Set.disjoint_left]; intro y hyC hyD
    have hynb : y ∉ Set.range b_ext.map := Set.disjoint_left.mp (u04A2C2_height3_capsCarrier_disj_bdy T_ext) hyC
    exact (hText_raise ⟨Or.inr hyC, hynb⟩).2 (Or.inr hyD)
  have hDext_clean_core : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W ∩ U_room) \ ((K_avoid_tor ∪ Z_core) ∪ B.S₂'.toThickened.thickening) := fun y hy => by
    have h1 := hDext_sub hy
    exact ⟨h1.1.1, fun h => h.elim (fun h2 => h2.elim (fun hK => h1.2 (Or.inl (Or.inr (Or.inl (Or.inl hK))))) (Set.disjoint_left.mp hDext_Z hy))
      (fun hS => h1.2 (Or.inl (Or.inl hS)))⟩
  have hDext_disj_Kpriv : Disjoint (Set.range D_ext.disc.framing) (T6.Φ '' K_priv) :=
    Set.disjoint_left.mpr fun _ hy hK => (hDext_sub hy).2 (Or.inl (Or.inr (Or.inr hK)))
  have hDext_r3_to_SB : ∀ y ∈ Set.range D_ext.disc.framing, y ∈ T6.Φ '' r₃.surface.image → y ∈ B.S_B.toThickened.coreSurface := by
    intro y hD hr3
    rcases hr3_partition hr3 with (hR3 | hS2) | hSB
    · exact ((hDext_sub hD).1.2 (Or.inr hR3)).elim
    · exact ((hDext_sub hD).2 (Or.inl (Or.inl hS2))).elim
    · exact hSB
  have hSB_core_clean_core : ∀ u : Euc2, 1 - δ_B' < ‖u‖ → ‖u‖ < 1 →
      B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W ∩ U_room) \ (K_avoid_tor ∪ Z_core) := fun u hu_lo hu_hi => by
    have hu_loB : 1 - B.δ_B / 4 ≤ ‖u‖ := by linarith [hδB'4]
    obtain ⟨hz_pd, _, hcol⟩ := hSB_collar_r3 u hu_loB hu_hi.le
    have hy_SB : B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ B.S_B.toThickened.thickening := by
      rw [B.S_B.thickening_eq]; left
      let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hp_punc : p_u ∈ puncturedDiscBase B.S_B.toThickened.genus B.S_B.genus_pos := fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter B.S_B.genus_pos l hlt.le; linarith [B.hδB8]
      exact ⟨handleToEuc4 p_u, ⟨p_u, hp_punc, rfl⟩, rfl⟩
    rw [hcol] at hy_SB ⊢
    set z_u : ℂ := (1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [B.hδB8]),
            inv_mul_cancel₀ (by linarith [B.hδB8])])⟩)).val
    have hamp_le2 : 1 + B.Λ_c * (1 - ‖u‖) ≤ 2 := by nlinarith [B.hΛc0, B.hΛc2, B.hδB8]
    have h1m_pos : 0 < 1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖)) := by nlinarith [B.hρtor_pos, hρtor4]
    have hz_norm : ‖z_u‖ = 1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - B.ε_far < ‖z_u‖ := by
      rw [hz_norm]; nlinarith [B.hρtor_eq, B.hρ_far_lt, B.hρtor_pos]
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
      rw [this, hz_norm]; nlinarith [B.hρtor_pos]
    have hmem_nK := B.hρnK_sub ⟨(r₂.surface.sites.generatingCircle i₂.1.1.1 i₂.1.2 (radialDirection z_u), _),
      ⟨⟨i₂.1.2.coordinateCircle (radialDirection z_u),
        axes_subset_puncturedTorus (coordinateCircle_axes _ _), rfl⟩, mem_closedBall_zero_iff.mpr hwn⟩, rfl⟩
    have hpt_W : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ T6.W :=
      hr₃_W ⟨r₃.surface.sites.planeInclusion z_u, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩
    have hpt_room : T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u)) ∈ U_room := by
      rw [hch, HandleSites.outletChart_base]; exact hmem_nK.2.1
    refine ⟨⟨⟨_, hpt_W, rfl⟩, hpt_room⟩, fun hbad => ?_⟩
    have hint : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ (dec.h₂ i₁ i₂).interiorSupport := by
      refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨_, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩), fun hb => ?_⟩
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
    have hnot_b5 : T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u)) ∉ T6.Φ '' body5_h2d := by
      rintro ⟨x, hx, hEq⟩
      have hzx := T6.injective (hh2d_W (hbody5_sub_h2d hx)) hpt_W hEq
      exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂_ne.symm) hint (hzx ▸ hbody5_sub_h2d hx)
    rcases hbad with hK | (((hSraw | hb5) | hr2) | hNew)
    · rw [hch, HandleSites.outletChart_base] at hK; exact hmem_nK.2.2 hK
    · exact Set.disjoint_left.mp hZSraw_disj_r3 hSraw ⟨_, ⟨_, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩, rfl⟩
    · exact hnot_b5 hb5
    · rcases hr2 with ⟨x, hx, hEq⟩
      have hzx := T6.injective (hr₂_W hx) hpt_W hEq
      exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hint (hzx ▸ r₂.body hx)
    · rcases mem_iUnion.mp hNew with ⟨q, hq⟩
      rcases hZnew_split q hq with hV | hb5
      · exact (B.hVroom_sub (B.e_out.symm q.1) ((hRaw_props q).2.1 hV).1).2 (Or.inl (Or.inl (Or.inr hy_SB)))
      · exact hnot_b5 hb5
  have hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
      B.S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' r₃.surface.image := by
    rintro u_p v_p hup_lo hup_hi hvp_le hvp_ne ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
    have hup_pos : 0 < ‖u_p‖ := by linarith only [hup_lo, hδB'4, B.hδB8]
    let p_in : StandardHandle :=
      (⟨u_p, mem_closedBall_zero_iff.mpr hup_hi.le⟩, ⟨v_p, mem_closedBall_zero_iff.mpr hvp_le⟩)
    have hcol := B.hSB_col p_in (by dsimp [p_in]; linarith only [hup_lo, hδB'4])
    change B.S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) =
      B.S₂'.torusMap B.j' (extBasisModel4D true (collarLinMap B.Λ_c (euc2ProdToEuc4 (u_p, v_p)))) at hcol
    rw [hcol] at hEq_s
    let dir : Euc2 := ‖u_p‖⁻¹ • u_p
    have hdir1 : ‖dir‖ = 1 := by
      dsimp [dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hup_pos, inv_mul_cancel₀ hup_pos.ne']
    let r_cl : ℝ := 1 - B.Λ_c * (1 - ‖u_p‖)
    have hrcl_pos : 0 < r_cl := by dsimp [r_cl]; nlinarith only [B.hΛc0, B.hΛc2, hup_lo, hup_hi, hδB'4, B.hδB8]
    have hrcl_lt2 : r_cl < 2 := by dsimp [r_cl]; nlinarith only [B.hΛc0, hup_hi]
    have hcl_eq : collarLinMap B.Λ_c (euc2ProdToEuc4 (u_p, v_p)) = euc2ProdToEuc4 (r_cl • dir, v_p) := by
      unfold collarLinMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only [r_cl, dir]; rw [smul_smul]
    have hcl_n : ‖(euc4ToEuc2Prod (collarLinMap B.Λ_c (euc2ProdToEuc4 (u_p, v_p)))).1‖ = r_cl := by
      rw [hcl_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrcl_pos.le, hdir1, mul_one]
    let amp : ℝ := 2 - r_cl
    have hamp_pos : 0 < amp := by dsimp [amp, r_cl]; nlinarith only [B.hΛc0, hup_hi]
    have hamp_lt2 : amp < 2 := by dsimp [amp, r_cl]; nlinarith only [B.hΛc0, B.hΛc2, hup_lo, hδB'4, B.hδB8]
    let cross : Euc2 := rotAngle2D (v_p 0 / 8) torusAntiE0
    have hcross1 : ‖cross‖ = 1 := by dsimp [cross]; rw [norm_rotAngle2D, norm_torusAntiE0]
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
    set out_pt := p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1
      (extBasisModel4D side (collarLinMap B.Λ_c (euc2ProdToEuc4 (u_p, v_p))))
    have hout_props : out_pt.1 ∈ puncturedTorus ∧ ‖out_pt.2‖ ≤ 2 * B.ρ_tor ∧
        (out_pt.2.im = 0 → v_p 1 = 0) ∧
        (∀ ζ : unitCircle, out_pt.1 = i₂.1.2.coordinateCircle ζ → v_p 0 = 0) := by
      have hpinch_cross : ∀ (h1 : p1bStep3_pinchBridgeCircle B.lam_tor
            (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) = 1), v_p 0 = 0 := by
        intro h1
        have h1' : p1bStep3_pinchBridgeCircle B.lam_tor
            (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) =
            circleParam 0 := by rwa [circleParam_zero]
        have hanti := p1bStep3_sub1E_pinchBridgeCircle_antiE0 B.lam_tor
        have hbr := congrArg oaiCircleBridge_A9 (h1'.trans hanti.symm)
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
          have h1 : B.lam_tor * |(1 / 8 : ℝ) * v_p 0| ≤ 1 * (1 / 4) :=
            mul_le_mul B.hlam1.le hv0_bd (abs_nonneg _) zero_le_one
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
          rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]; exact hamp_lt2
        have hinv := torusThickMap_wide_inv_ext hdir1 hcross1 hv_lt
        have hout_eq : out_pt =
            ((p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩),
              p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩)),
             B.ρ_tor • euc2ToComplex_A9 (amp • rotAngle2D (v_p 1 / 8) torusBaseE0)) := by
          dsimp only [out_pt]; rw [hside_eq, hcl_eq]
          simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4,
            norm_smul, Real.norm_of_nonneg hrcl_pos.le, hdir1, mul_one, Bool.false_eq_true, ↓reduceIte]
          rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul]
          unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap p1bStep3_normalSign
          rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2]; dsimp only
          rw [dite_eq_left hdir1, dite_eq_left hcross1]; refine Prod.ext rfl ?_
          apply Complex.ext <;> simp [euc2ToComplex_A9]
        have hpt_mem : out_pt.1 ∈ puncturedTorus := by
          have hq : (⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩, ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) ∈ torusPunctured2D :=
            by dsimp [torusPunctured2D]; nlinarith [sq_nonneg ‖dir - torusBaseE0‖, hcross_dist]
          have h0 := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus (ρ := B.ρ_tor) (sgn := 1) B.hlam0 B.hlam1.le hq
            ⟨0, mem_closedBall_self zero_le_one⟩
          have heq1 : (p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap dir cross 0)).1 = out_pt.1 := by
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
          rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, norm_torusAntiE0, mul_one]; exact hamp_lt2
        have hinv := torusThickMap_wide_inv_ext hcross1 hdir1 hv_lt
        have hout_eq : out_pt =
            ((p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩),
              p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩)),
             B.ρ_tor • euc2ToComplex_A9 (amp • rotAngle2D (v_p 1 / 8) torusAntiE0)) := by
          dsimp only [out_pt]; rw [hside_eq, hcl_eq]
          simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4,
            norm_smul, Real.norm_of_nonneg hrcl_pos.le, hdir1, mul_one, ↓reduceIte]
          rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul]
          unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap p1bStep3_normalSign
          rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2]; dsimp only
          rw [dite_eq_left hcross1, dite_eq_left hdir1]; refine Prod.ext rfl ?_
          apply Complex.ext <;> simp [euc2ToComplex_A9]
        have hpt_mem : out_pt.1 ∈ puncturedTorus := by
          have hq : (⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩, ⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩) ∈ torusPunctured2D :=
            by dsimp [torusPunctured2D]; nlinarith [sq_nonneg ‖dir - torusBaseE0‖, hcross_dist]
          have h0 := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus (ρ := B.ρ_tor) (sgn := 1) B.hlam0 B.hlam1.le hq
            ⟨0, mem_closedBall_self zero_le_one⟩
          have heq1 : (p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap cross dir 0)).1 = out_pt.1 := by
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
    have hs1 := B.htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 out_pt.1, out_pt.2))
      ⟨B.hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 out_pt.1 hout_pt),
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
      have ht_eq : out_pt.1 = i₂.1.2.coordinateCircle (radialDirection z) :=
        (r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).injOn
          (puncturedTorus_subset_chart hout_pt) (puncturedTorus_subset_chart hgen_pt)
          (congrArg Prod.fst hpair).symm
      have hv0_0 : v_p 0 = 0 := hout_v0 (radialDirection z) ht_eq
      exact hvp_ne (by ext i; fin_cases i <;> assumption)
    · exact Set.disjoint_left.mp B.hSep_r3far ⟨s, ⟨hs, hs_far⟩, rfl⟩
        (hzx ▸ ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 out_pt.1, out_pt.2),
          ⟨r₂.surface.sites.torus_mem_surface i₂.1.1.2 out_pt.1 hout_pt,
           mem_closedBall_zero_iff.mpr (by linarith [B.hρtor_eq, B.hρ_r3far_lt, B.hρ0])⟩, rfl⟩)
  -- Step 6: Shrink `V_priv` off `T_ext.carrier ∪ Set.range D_ext.disc.framing` and pack!
  let V_priv (q : MinusIdx) : Set M := V_priv_raw q \ (T_ext.carrier ∪ Set.range D_ext.disc.framing)
  have hText_Dext_cl : IsClosed (T_ext.carrier ∪ Set.range D_ext.disc.framing) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    have : CompactSpace StandardHandle := inferInstance
    exact ((SmoothModelGrope4D.isCompact_bodyCarrier T_ext).union
      (SmoothModelGrope4D.isCompact_capsCarrier T_ext)).isClosed.union
      (isCompact_range D_ext.disc.framing.continuous).isClosed
  have hZcore_eq : K_avoid_tor ∪ Z_Sraw_core ∪
      (T6.Φ '' uniEngH2Body5 dec i₁ i₂d ∪ (⋃ q, Φ_new q '' (stage_new q).support) ∪ T6.Φ '' r₂.surface.image) =
      K_avoid_tor ∪ Z_core := by
    ext y; simp only [Z_core, Z_newStage6, body5_h2d, mem_union]; tauto
  refine Nonempty.intro {
    V_priv := V_priv
    stage_new := stage_new, W_new := W_new, Φ_new := Φ_new, D_st := D_st
    b₂' := B.b₂', S₂' := B.S₂', j' := B.j', S_B := B.S_B
    Λ_c := B.Λ_c, ρ_tor := B.ρ_tor, lam_tor := B.lam_tor, α_ext := α_ext, ρ_ext := ρ_ext
    δ_B := B.δ_B, ε_ext := ε_ext, δ_B' := δ_B'
    b_ext := b_ext, T_ext := T_ext, D_ext := D_ext
    hΛc0 := B.hΛc0, hΛc2 := B.hΛc2, hρtor0 := B.hρtor_pos, hρtor4 := hρtor4
    hlam0 := B.hlam0, hlam1 := B.hlam1, hρext0 := hρext0, hρext32 := hρext32
    hδB0 := B.hδB0, hδB8 := B.hδB8, hε0 := hε0, hδB'0 := hδB'0, hδB'4 := hδB'4
    hεΛ := by linarith
    hText_car_clean := by rwa [hZcore_eq]
    hText_inter_D := hText_inter_D
    hText_caps_disj_D := hText_caps_disj_D
    hDext_injOn := hDext_injOn
    hDext_clean := by rwa [hZcore_eq]
    hDext_disj_Kpriv := hDext_disj_Kpriv
    hDext_r3_to_SB := hDext_r3_to_SB
    hDext_formula := hDext_formula
    hDext_hits := hDext_hits
    hSB_collar_r3 := hSB_collar_r3
    hSB_core_clean := fun u hlo hhi => by
      have h := hSB_core_clean_core u hlo hhi
      rwa [← hZcore_eq] at h
    huInv_open := by rw [B.hlam_eq]; exact huInv_open
    hOff_core := hOff_core
    hVpriv_open := fun q => (hRaw_props q).1.sdiff hText_Dext_cl
    hVpriv_sub_Uminus := fun q => sdiff_subset.trans ((hRaw_props q).2.1.trans (sdiff_subset.trans ((B.hVroom_sub _).trans sdiff_subset)))
    hVpriv_disj_r345 := fun q => by
      rw [Set.disjoint_left]; rintro y hyV ⟨z, hz, rfl⟩
      have hyVr : T6.Φ z ∈ B.V_room (B.e_out.symm q.1) := ((hRaw_props q).2.1 hyV.1).1
      rcases hBody5_split (B.e_out.symm q.1) hz with hr3d | h45 | ⟨x', hne', hx'⟩
      · exact (B.hVroom_sub _ hyVr).2 (Or.inl (Or.inl (Or.inl (Or.inl hr3d))))
      · rw [B.e_out.apply_symm_apply] at h45
        exact ((hRaw_props q).2.1 hyV.1).2 (Or.inr h45)
      · exact Set.disjoint_left.mp (B.hVroom_pw hne') hx' hyVr
    hVpriv_disj_r2 := fun q => Set.disjoint_left.mpr fun _ hyV hr2 =>
      (B.hVroom_sub _ ((hRaw_props q).2.1 hyV.1).1).2 (Or.inl (Or.inr hr2))
    hVpriv_disj_r3 := fun q => Set.disjoint_left.mpr fun _ hyV hr3 =>
      (B.hVroom_sub _ ((hRaw_props q).2.1 hyV.1).1).2 (Or.inr hr3)
    hVpriv_disj_TM := fun q => Set.disjoint_left.mpr fun _ hyV hTM => hyV.2 hTM
    hVpriv_pw := fun _ _ hne => (hVraw_pw hne).mono sdiff_subset sdiff_subset
    hWn_open := fun q => (hRaw_props q).2.2.1
    hSn_sub_W := fun q => (hRaw_props q).2.2.2.1
    hSn_int_U := fun q => (hRaw_props q).2.2.2.2.1
    hΦn_cd := fun q => (hRaw_props q).2.2.2.2.2.1
    hΦn_inj := fun q => (hRaw_props q).2.2.2.2.2.2.1
    hΦn_bij := fun q => (hRaw_props q).2.2.2.2.2.2.2.1
    hΦn_Uminus := fun q => (hRaw_props q).2.2.2.2.2.2.2.2.1.trans ((B.hVroom_sub _).trans sdiff_subset)
    hΦn_int_V := fun q y hy => by
      refine ⟨(hRaw_props q).2.2.2.2.2.2.2.2.2.1 hy, fun hTM => ?_⟩
      have hyZ : y ∈ Z_core := Or.inr (mem_iUnion.mpr ⟨q, by rcases hy with ⟨z, hz, rfl⟩; exact ⟨z, hz.1, rfl⟩⟩)
      rcases hTM with hT | hD
      · exact (hText_car_clean_core hT).2 (Or.inl (Or.inl (Or.inr hyZ)))
      · exact (hDext_clean_core hD).2 (Or.inl (Or.inr hyZ))
    hΦn_germ := fun q => (hRaw_props q).2.2.2.2.2.2.2.2.2.2.1
    hSn_germ := fun q => (hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.1
    hDst_dif := fun q => (hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.1
    hDst_germ := fun q => (hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hDst_in_U := fun q => (hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hDst_avoid := fun q => (hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hDst_pw := fun q => (hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  }

end ResolveSingleHandle

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_resolve_single_handle
