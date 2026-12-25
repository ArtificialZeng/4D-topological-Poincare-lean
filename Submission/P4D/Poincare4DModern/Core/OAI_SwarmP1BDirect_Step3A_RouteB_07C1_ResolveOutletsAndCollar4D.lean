import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2C1_Stage2LiftAndConeRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2B2_ResolveSingleR3Outlet4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C1B_RoomTMinus4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Route B 07C1:
# Per-Handle `r₃⁻`-Outlet Resolution, `S_B` Collar Geometry, and `r₃` Partition
(`OAI_SwarmP1BDirect_Step3A_RouteB_07C1_ResolveOutletsAndCollar4D`)

Modular first half of single-handle Prop. 18.1 Half-1 resolution on a guarded
`B : UniEngStage2BaseLiftPkg`:
1. **`routeB07C1_resolve_outlets`**: fixes linking shifts `(±α_ext, ρ_ext)`, resolves every
   `r₃⁻`-outlet `x` via `UniEng_P181_04A2B2.p1bStep3_uniEng_resolve_single_r3_outlet`, and
   re-indexes replacement balanced `(-)`-side Stage-6 data `(V_priv_raw, stage_new, W_new, Φ_new, D_st)`
   over `RouteB07C1MinusIdx dec i₁ i₂`.
2. **`routeB07C1_SB_collar_and_r3_partition`**: proves `hSB_collar_r3`, `huInv_open`, closed `R3_in`
   disjoint from `B.S₂'.torusMap B.j' '' modelPuncturedTorus4D`, and the 3-piece partition
   `T6.Φ '' r₃.surface.image ⊆ R3_in ∪ S₂'.thickening ∪ S_B.coreSurface`.
3. **`routeB07C1_SB_off_core`**: proves off-core disjointness of `S_B.baseMap (u_p, v_p)` (`v_p ≠ 0`)
   from `T6.Φ '' r₃.surface.image`.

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

open private roomT_norm_gt_mem_planeChartSource roomT_norm_gt_mem_puncturedDisk from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C1B_RoomTMinus4D

section RouteB07C1OutletsAndCollar

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Shared Grope & Tower Abbreviations -/

/-- Stage 3–5 body of `dec.h₂ i₁ i₂d` (everything except old Stage-6 caps). -/
def routeB07C1_h2Body5 {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂d : (dec.r₂ i₁).Outlet) : Set complexTwoSpace :=
  (dec.r₃ i₁ i₂d).support ∪
    ⋃ i₃ : (dec.r₃ i₁ i₂d).Outlet,
      ((dec.r₄ i₁ i₂d i₃).support ∪
        ⋃ i₄ : (dec.r₄ i₁ i₂d i₃).Outlet, (dec.r₅ i₁ i₂d i₃ i₄).support)

/-- All Stage-5 outlets strictly under `dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)`. -/
abbrev RouteB07C1MinusIdx {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :=
  Σ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
    (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
    (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet

omit [SecondCountableTopology M] in
lemma routeB07C1_height1_caps_sub_open_union_body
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
lemma routeB07C1_height2_caps_sub_open_union_body
    {obs : Set M} {b : FramedDiskBoundary M obs} (H : SmoothModelGrope4D b 2) :
    H.capsCarrier ⊆ H.openCapsCarrier ∪ H.bodyCarrier := by
  intro z hz
  rcases hz with h1 | h2
  · rcases mem_iUnion.mp h1 with ⟨l, hL⟩
    rcases routeB07C1_height1_caps_sub_open_union_body (H.childA l) hL with ho | hb
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, ho⟩))
    · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hb⟩)))
  · rcases mem_iUnion.mp h2 with ⟨l, hR⟩
    rcases routeB07C1_height1_caps_sub_open_union_body (H.childB l) hR with ho | hb
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, ho⟩))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, hb⟩))

omit [SecondCountableTopology M] in
lemma routeB07C1_height2_caps_disj_bdy
    {obs : Set M} {b : FramedDiskBoundary M obs} (C : SmoothModelGrope4D b 2) :
    Disjoint C.capsCarrier (Set.range b.map) := by
  rw [Set.disjoint_left]; intro z hzC hmem
  rcases hzC with h1 | h2
  · rcases mem_iUnion.mp h1 with ⟨l, hL⟩
    rcases routeB07C1_height1_caps_sub_open_union_body (C.childA l) hL with ho | hb
    · exact Set.disjoint_left.mp (C.child_openCaps_disj_body (Sum.inl l)) ho
        (SmoothModelGrope4D.bdry_subset_bodyCarrier C hmem)
    · have h0 : z ∈ SmoothModelGrope4D.bodyCarrier (C.childA l) ∩ C.stage.toThickened.thickening :=
        ⟨hb, C.stage.toThickened.bdry_subset hmem⟩
      rw [C.childA_inter_stage l] at h0
      exact Set.disjoint_left.mp
        ((C.stage.torus_disjoint_bdry l).mono_left ((C.stage.basisA_subset_bdry l).trans sdiff_subset)) h0 hmem
  · rcases mem_iUnion.mp h2 with ⟨l, hR⟩
    rcases routeB07C1_height1_caps_sub_open_union_body (C.childB l) hR with ho | hb
    · exact Set.disjoint_left.mp (C.child_openCaps_disj_body (Sum.inr l)) ho
        (SmoothModelGrope4D.bdry_subset_bodyCarrier C hmem)
    · have h0 : z ∈ SmoothModelGrope4D.bodyCarrier (C.childB l) ∩ C.stage.toThickened.thickening :=
        ⟨hb, C.stage.toThickened.bdry_subset hmem⟩
      rw [C.childB_inter_stage l] at h0
      exact Set.disjoint_left.mp
        ((C.stage.torus_disjoint_bdry l).mono_left ((C.stage.basisB_subset_bdry l).trans sdiff_subset)) h0 hmem

omit [SecondCountableTopology M] in
lemma routeB07C1_height3_caps_disj_bdy
    {obs : Set M} {b : FramedDiskBoundary M obs} (G : SmoothModelGrope4D b 3) :
    Disjoint G.capsCarrier (Set.range b.map) := by
  rw [Set.disjoint_left]; rintro y (hA | hB) hyb
  · rcases mem_iUnion.mp hA with ⟨j, hy⟩
    rcases routeB07C1_height2_caps_sub_open_union_body (G.childA j) hy with ho | hb
    · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inl j)) ho
        (SmoothModelGrope4D.bdry_subset_bodyCarrier G hyb)
    · have h0 : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) ∩ G.stage.toThickened.thickening :=
        ⟨hb, G.stage.toThickened.bdry_subset hyb⟩
      rw [G.childA_inter_stage j] at h0
      exact Set.disjoint_left.mp
        ((G.stage.torus_disjoint_bdry j).mono_left ((G.stage.basisA_subset_bdry j).trans sdiff_subset)) h0 hyb
  · rcases mem_iUnion.mp hB with ⟨j, hy⟩
    rcases routeB07C1_height2_caps_sub_open_union_body (G.childB j) hy with ho | hb
    · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) ho
        (SmoothModelGrope4D.bdry_subset_bodyCarrier G hyb)
    · have h0 : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) ∩ G.stage.toThickened.thickening :=
        ⟨hb, G.stage.toThickened.bdry_subset hyb⟩
      rw [G.childB_inter_stage j] at h0
      exact Set.disjoint_left.mp
        ((G.stage.torus_disjoint_bdry j).mono_left ((G.stage.basisB_subset_bdry j).trans sdiff_subset)) h0 hyb

omit [SecondCountableTopology M] in
private lemma routeB07C1_child_subGrope_inter_stage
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
    rcases routeB07C1_height2_caps_sub_open_union_body C hzC with ho | hb
    · cases x with
      | inl j => exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inl j)) ho (Or.inl (Or.inl hzS))
      | inr j => exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) ho (Or.inl (Or.inl hzS))
    · exact Set.disjoint_left.mp (routeB07C1_height2_caps_disj_bdy C) hzC (hC_inter ▸ ⟨hb, hzS⟩)
  rcases hyC with hyB | hyCaps
  · have hybC : y ∈ Set.range bC.map := hC_inter ▸ ⟨(C.subGrope hα hρ0 hρ32).2.1 hyB, hyS⟩
    exact (C.subGrope hα hρ0 hρ32).2.2.2.2 ▸ ⟨hyB, hybC⟩
  · exact (Set.disjoint_left.mp hC_caps_disj_S ((C.subGrope hα hρ0 hρ32).2.2.1 hyCaps) hyS).elim

/-! ## Section 2 — Fixed Shifts & Per-Outlet Resolution Bundle -/

/-- Canonical exterior linking shift `α_ext = gropeShiftBound 3`. -/
def routeB07C1_αExt : ℝ := gropeShiftBound 3

/-- Canonical exterior linking thickness `ρ_ext = min (sin α_ext / 16) (1 / 64)`. -/
def routeB07C1_ρExt : ℝ := min (Real.sin routeB07C1_αExt / 16) (1 / 64)

lemma routeB07C1_αExt_pos : 0 < routeB07C1_αExt := by
  dsimp [routeB07C1_αExt, gropeShiftBound]; positivity

lemma routeB07C1_αExt_gb : |routeB07C1_αExt| ≤ gropeShiftBound 3 := by
  rw [abs_of_pos routeB07C1_αExt_pos]; rfl

lemma routeB07C1_negαExt_gb : |-routeB07C1_αExt| ≤ gropeShiftBound 3 := by
  rw [abs_neg]; exact routeB07C1_αExt_gb

lemma routeB07C1_αExt_le16 : routeB07C1_αExt ≤ 1 / 16 :=
  (gropeShiftBound_le_200 3).trans (by norm_num)

lemma routeB07C1_sin_αExt_pos : 0 < Real.sin routeB07C1_αExt :=
  Real.sin_pos_of_pos_of_lt_pi routeB07C1_αExt_pos
    (lt_of_le_of_lt routeB07C1_αExt_le16 (by linarith [Real.two_le_pi]))

lemma routeB07C1_ρExt_pos : 0 < routeB07C1_ρExt :=
  lt_min (div_pos routeB07C1_sin_αExt_pos (by norm_num)) (by norm_num)

lemma routeB07C1_ρExt_le_sin8 : routeB07C1_ρExt ≤ Real.sin routeB07C1_αExt / 8 :=
  (min_le_left _ _).trans (by linarith [routeB07C1_sin_αExt_pos])

lemma routeB07C1_ρExt_le32 : routeB07C1_ρExt ≤ 1 / 32 :=
  (min_le_right _ _).trans (by norm_num)

/-- Shift angle on child `x` for the negative (`-α_ext`) subgrope copy. -/
def routeB07C1_αNeg {g : ℕ} : Fin g ⊕ Fin g → ℝ
  | Sum.inl _ => Real.arcsin (8 * (-routeB07C1_αExt))
  | Sum.inr _ => -Real.arcsin (8 * (-routeB07C1_αExt))

/-- Shift angle on child `x` for the positive (`+α_ext`) subgrope copy. -/
def routeB07C1_αPos {g : ℕ} : Fin g ⊕ Fin g → ℝ
  | Sum.inl _ => Real.arcsin (8 * routeB07C1_αExt)
  | Sum.inr _ => -Real.arcsin (8 * routeB07C1_αExt)

lemma routeB07C1_αNeg_gb {g : ℕ} (x : Fin g ⊕ Fin g) :
    |routeB07C1_αNeg x| ≤ gropeShiftBound 2 := by
  cases x with
  | inl _ => exact abs_arcsin_eight_le_gropeShiftBound routeB07C1_negαExt_gb
  | inr _ => dsimp [routeB07C1_αNeg]; rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound routeB07C1_negαExt_gb

lemma routeB07C1_αPos_gb {g : ℕ} (x : Fin g ⊕ Fin g) :
    |routeB07C1_αPos x| ≤ gropeShiftBound 2 := by
  cases x with
  | inl _ => exact abs_arcsin_eight_le_gropeShiftBound routeB07C1_αExt_gb
  | inr _ => dsimp [routeB07C1_αPos]; rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound routeB07C1_αExt_gb

lemma routeB07C1_αNeg_16 {g : ℕ} (x : Fin g ⊕ Fin g) : |routeB07C1_αNeg x| ≤ 1 / 16 :=
  ((routeB07C1_αNeg_gb x).trans (gropeShiftBound_le_200 2)).trans (by norm_num)

lemma routeB07C1_αPos_16 {g : ℕ} (x : Fin g ⊕ Fin g) : |routeB07C1_αPos x| ≤ 1 / 16 :=
  ((routeB07C1_αPos_gb x).trans (gropeShiftBound_le_200 2)).trans (by norm_num)

/-- Bundled per-outlet resolution output on a guarded Stage-2 lift `B`. -/
structure RouteB07C1OutletsPkg
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    (U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace) where
  out : ∀ x : Fin B.G_A.stage.toThickened.genus ⊕ Fin B.G_A.stage.toThickened.genus,
    let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
    let bN := b_c.subDisc (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let bP := b_c.subDisc (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let CovN := uniEngShiftedStageCover B.G_A routeB07C1_negαExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let CovP := uniEngShiftedStageCover B.G_A routeB07C1_αExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    UniEngSingleR3OutletOut (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) (B.e_out x))
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) (B.e_out x))
      T6.Φ (B.V_room x)
      (K_avoid_tor ∪ Z_Sraw_core ∪ CovN ∪ CovP ∪ Set.range bN.map ∪ Set.range bP.map)
      (U_priv (B.e_out x))
      ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
      ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
  V_priv_raw : RouteB07C1MinusIdx dec i₁ i₂ → Set M
  stage_new : RouteB07C1MinusIdx dec i₁ i₂ → TowerStage .partiallyCapped
  W_new : RouteB07C1MinusIdx dec i₁ i₂ → Set complexTwoSpace
  Φ_new : RouteB07C1MinusIdx dec i₁ i₂ → complexTwoSpace → M
  D_st : ∀ q : RouteB07C1MinusIdx dec i₁ i₂, (stage_new q).Outlet → ambientSelfMap
  hRaw_props : ∀ q : RouteB07C1MinusIdx dec i₁ i₂,
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let x := B.e_out.symm q.1
    let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
    let bN := b_c.subDisc (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let bP := b_c.subDisc (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let CovN := uniEngShiftedStageCover B.G_A routeB07C1_negαExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let CovP := uniEngShiftedStageCover B.G_A routeB07C1_αExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    IsOpen (V_priv_raw q) ∧
    V_priv_raw q ⊆ B.V_room x \
      ((K_avoid_tor ∪ Z_Sraw_core ∪ CovN ∪ CovP ∪ Set.range bN.map ∪ Set.range bP.map) ∪
        (out x).chNeg_h1.carrier ∪ (out x).chPos_h1.carrier ∪
        T6.Φ '' ((dec.r₄ i₁ i₂d q.1).support ∪ ⋃ i₄, (dec.r₅ i₁ i₂d q.1 i₄).support)) ∧
    IsOpen (W_new q) ∧ (stage_new q).support ⊆ W_new q ∧
    (stage_new q).interiorSupport ⊆ U_priv q.1 q.2.1 q.2.2 ∧
    ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_new q) (W_new q) ∧
    InjOn (Φ_new q) (W_new q) ∧
    (∀ y ∈ W_new q, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_new q y) ∘ Φ_new q) y)) ∧
    Φ_new q '' W_new q ⊆ B.V_room x ∧
    Φ_new q '' (stage_new q).interiorSupport ⊆ V_priv_raw q ∧
    Φ_new q =ᶠ[𝓝ˢ ((dec.r₅ i₁ i₂d q.1 q.2.1).outletCircle q.2.2).support] T6.Φ ∧
    SameBoundaryGerm (stage_new q).surface.attachingBoundary.chart ((dec.r₅ i₁ i₂d q.1 q.2.1).outletCircle q.2.2).chart ∧
    (∀ o, DiffeoOn (D_st q o) (zeroSlice closedUnitDisk)) ∧
    (∀ o, SameBoundaryGerm (D_st q o) ((stage_new q).outletCircle o).chart) ∧
    (∀ o, D_st q o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv q.1 q.2.1 q.2.2) ∧
    (∀ o, Disjoint (D_st q o '' zeroSlice (ball (0 : ℂ) 1)) (stage_new q).support) ∧
    Pairwise fun o₁ o₂ => Disjoint (D_st q o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st q o₂ '' zeroSlice (ball (0 : ℂ) 1))
  hVraw_pw : Pairwise fun q₁ q₂ : RouteB07C1MinusIdx dec i₁ i₂ => Disjoint (V_priv_raw q₁) (V_priv_raw q₂)

set_option maxHeartbeats 2400000 in
/-- **Per-Handle `r₃⁻`-Outlet Resolver (`routeB07C1_resolve_outlets`)**:
Resolves every `r₃⁻`-outlet `x` on `B : UniEngStage2BaseLiftPkg` via `04A2B2` and re-indexes
replacement balanced Stage-6 stages over `RouteB07C1MinusIdx dec i₁ i₂`. -/
theorem routeB07C1_resolve_outlets
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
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
    Nonempty (RouteB07C1OutletsPkg B U_priv) := by
  classical
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let r₃d := dec.r₃ i₁ i₂d
  let α_ext := routeB07C1_αExt
  let ρ_ext := routeB07C1_ρExt
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃d : (Tower.attach r₃d (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  let θ₀ : ℝ := Real.arcsin (8 * α_ext)
  have h8α_pos : 0 < 8 * α_ext := by have := routeB07C1_αExt_pos; positivity
  have h8α_le1 : 8 * α_ext ≤ 1 := by linarith [routeB07C1_αExt_le16]
  have hθ₀_pos : 0 < θ₀ := Real.arcsin_pos.mpr h8α_pos
  have hsin_θ₀ : Real.sin θ₀ = 8 * α_ext := Real.sin_arcsin (by linarith) h8α_le1
  have hθ₀_ge : 8 * α_ext ≤ θ₀ := by have h1 := Real.sin_le hθ₀_pos.le; linarith
  have hρext_sinθ : ρ_ext ≤ |Real.sin θ₀| / 4 := by
    rw [hsin_θ₀, abs_of_pos h8α_pos]
    have h1 : ρ_ext ≤ Real.sin α_ext / 16 := min_le_left _ _
    have h2 : Real.sin α_ext ≤ α_ext := Real.sin_le routeB07C1_αExt_pos.le
    linarith
  have hsep_θ : 5 * ρ_ext ≤ 2 * θ₀ := by
    have h1 : ρ_ext ≤ Real.sin α_ext / 16 := min_le_left _ _
    have h2 : Real.sin α_ext ≤ α_ext := Real.sin_le routeB07C1_αExt_pos.le
    linarith
  let Idx3 := Fin B.G_A.stage.toThickened.genus ⊕ Fin B.G_A.stage.toThickened.genus
  have hαneg_eq_θ (x : Idx3) : |routeB07C1_αNeg x| = θ₀ := by
    cases x with
    | inl _ => dsimp [routeB07C1_αNeg, θ₀, α_ext]; rw [mul_neg, Real.arcsin_neg, abs_neg, abs_of_pos hθ₀_pos]
    | inr _ => dsimp [routeB07C1_αNeg, θ₀, α_ext]; rw [mul_neg, Real.arcsin_neg, neg_neg, abs_of_pos hθ₀_pos]
  have hαpos_eq_θ (x : Idx3) : |routeB07C1_αPos x| = θ₀ := by
    cases x with
    | inl _ => dsimp [routeB07C1_αPos, θ₀, α_ext]; rw [abs_of_pos hθ₀_pos]
    | inr _ => dsimp [routeB07C1_αPos, θ₀, α_ext]; rw [abs_neg, abs_of_pos hθ₀_pos]
  have hα_sep_x (x : Idx3) : 5 * ρ_ext ≤ |routeB07C1_αNeg x - routeB07C1_αPos x| := by
    cases x with
    | inl _ =>
      dsimp only [routeB07C1_αNeg, routeB07C1_αPos]; rw [mul_neg, Real.arcsin_neg]
      have h : -θ₀ - θ₀ = -(2 * θ₀) := by ring
      change 5 * ρ_ext ≤ |-θ₀ - θ₀|; rw [h, abs_neg, abs_of_pos (by positivity)]; exact hsep_θ
    | inr _ =>
      dsimp only [routeB07C1_αNeg, routeB07C1_αPos]; rw [mul_neg, Real.arcsin_neg, neg_neg]
      have h : θ₀ - -θ₀ = 2 * θ₀ := by ring
      change 5 * ρ_ext ≤ |θ₀ - -θ₀|; rw [h, abs_of_pos (by positivity)]; exact hsep_θ
  let CovNeg := uniEngShiftedStageCover B.G_A routeB07C1_negαExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  let CovPos := uniEngShiftedStageCover B.G_A routeB07C1_αExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  have hCovNeg_cpt : IsCompact CovNeg :=
    isCompact_uniEngShiftedStageCover B.G_A routeB07C1_negαExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  have hCovPos_cpt : IsCompact CovPos :=
    isCompact_uniEngShiftedStageCover B.G_A routeB07C1_αExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  have hCov_disj_h3 : Disjoint (CovNeg ∪ CovPos) (⋃ o : r₃d.Outlet, T6.Φ '' (dec.h₃ i₁ i₂d o).support) := by
    refine Disjoint.union_left ?_ ?_
    · exact (B.hGA_shiftedCover_avoid (neg_ne_zero.mpr routeB07C1_αExt_pos.ne') routeB07C1_negαExt_gb
        routeB07C1_ρExt_pos (by rw [Real.sin_neg, abs_neg, abs_of_pos routeB07C1_sin_αExt_pos]; exact routeB07C1_ρExt_le_sin8)).1
    · exact (B.hGA_shiftedCover_avoid routeB07C1_αExt_pos.ne' routeB07C1_αExt_gb
        routeB07C1_ρExt_pos (by rw [abs_of_pos routeB07C1_sin_αExt_pos]; exact routeB07C1_ρExt_le_sin8)).1
  have hOut_ex : ∀ x : Idx3,
      let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
      let bN := b_c.subDisc (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
      let bP := b_c.subDisc (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
      Nonempty (UniEngSingleR3OutletOut (dec.r₄ i₁ i₂d (B.e_out x)) (dec.r₅ i₁ i₂d (B.e_out x))
        T6.Φ (B.V_room x) (K_avoid_tor ∪ Z_Sraw_core ∪ CovNeg ∪ CovPos ∪ Set.range bN.map ∪ Set.range bP.map)
        (U_priv (B.e_out x))
        ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
        ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1) := fun x => by
    dsimp only
    let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
    let bN := b_c.subDisc (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let bP := b_c.subDisc (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let chN := ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
    let chP := ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
    let Z_av := K_avoid_tor ∪ Z_Sraw_core ∪ CovNeg ∪ CovPos ∪ Set.range bN.map ∪ Set.range bP.map
    let o := B.e_out x
    let r₄ := dec.r₄ i₁ i₂d o
    let h₄ := dec.h₄ i₁ i₂d o
    have ha₄ : (Tower.attach r₄ h₄).Admissible := dec.eq₄ i₁ i₂d o ▸ ha₃d.sub o
    have hh₃_W : (Tower.attach r₄ h₄).support ⊆ T6.W :=
      (dec.eq₄ i₁ i₂d o ▸ Tower.child_subset (dec.h₃ i₁ i₂d) o).trans (dec.eq₃ i₁ i₂d ▸ hh2d_W)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
        IsClosed attachingRegion).isCompact)
    have hZ_cl : IsClosed Z_av :=
      ((((hKtor_cl.union hZSraw_cl).union hCovNeg_cpt.isClosed).union hCovPos_cpt.isClosed).union
        (isCompact_range bN.isEmbedding.continuous).isClosed).union
        (isCompact_range bP.isEmbedding.continuous).isClosed
    have hchN_avoid := B.hGA_child_subGrope_avoid x (by rw [hαneg_eq_θ x]; exact hθ₀_pos)
      (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos (by
        cases x with
        | inl _ => dsimp [routeB07C1_αNeg]; rw [mul_neg, Real.arcsin_neg, Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
        | inr _ => dsimp [routeB07C1_αNeg]; rw [mul_neg, Real.arcsin_neg, neg_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
    have hchP_avoid := B.hGA_child_subGrope_avoid x (by rw [hαpos_eq_θ x]; exact hθ₀_pos)
      (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos (by
        cases x with
        | inl _ => dsimp [routeB07C1_αPos]; rw [hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
        | inr _ => dsimp [routeB07C1_αPos]; rw [Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
    have hZ_disj_h3 : Disjoint Z_av (T6.Φ '' (Tower.attach r₄ h₄).support) := by
      have hEq3 : (Tower.attach r₄ h₄).support = (dec.h₃ i₁ i₂d o).support := congrArg Tower.support (dec.eq₄ i₁ i₂d o).symm
      rw [hEq3]
      have hh3_sub_U : T6.Φ '' (dec.h₃ i₁ i₂d o).support ⊆ U_minus :=
        (image_mono (congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.child_subset (dec.h₃ i₁ i₂d) o)).trans hUminus_h2d
      exact Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
        (hKtor_disj_Uminus.mono_right hh3_sub_U) (hZSraw_disj_Uminus.mono_right hh3_sub_U))
        (hCov_disj_h3.mono subset_union_left (subset_iUnion (fun o' => T6.Φ '' (dec.h₃ i₁ i₂d o').support) o)))
        (hCov_disj_h3.mono subset_union_right (subset_iUnion (fun o' => T6.Φ '' (dec.h₃ i₁ i₂d o').support) o)))
        (hchN_avoid.2.mono (SmoothModelGrope4D.bdry_subset_bodyCarrier chN) (image_mono subset_union_right)))
        (hchP_avoid.2.mono (SmoothModelGrope4D.bdry_subset_bodyCarrier chP) (image_mono subset_union_right))
    have hBody_disj : Disjoint chN.bodyCarrier chP.bodyCarrier :=
      SmoothModelGrope4D.subGrope_body_disjoint (uniEngStageChild B.G_A x)
        (routeB07C1_αNeg_gb x) (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32 (hα_sep_x x)
    have hNegCaps_PosBody : Disjoint chN.openCapsCarrier chP.bodyCarrier :=
      (step1_grope_openCaps_disj_body (uniEngStageChild B.G_A x)).mono
        ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.2.2.1
        ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1
    have hPosCaps_NegBody : Disjoint chP.openCapsCarrier chN.bodyCarrier :=
      (step1_grope_openCaps_disj_body (uniEngStageChild B.G_A x)).mono
        ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.2.2.1
        ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1
    have hChN_sub : chN.carrier ⊆ (uniEngStageChild B.G_A x).carrier :=
      union_subset_union ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1
        ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.2.1
    have hChP_sub : chP.carrier ⊆ (uniEngStageChild B.G_A x).carrier :=
      union_subset_union ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1
        ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.2.1
    have hNeg_U : chN.carrier \ Set.range bN.map ⊆ B.V_room x \ Z_av := fun y ⟨hyC, hynb⟩ => by
      have hyV : y ∈ B.V_room x := B.hVroom_child x (hChN_sub hyC)
      refine ⟨hyV, ?_⟩
      rintro (((((hK | hZ) | hCN) | hCP) | hbN) | hbP)
      · exact Set.disjoint_left.mp hKtor_disj_Uminus hK (B.hVroom_sub x hyV).1
      · exact Set.disjoint_left.mp hZSraw_disj_Uminus hZ (B.hVroom_sub x hyV).1
      · exact hynb (routeB07C1_child_subGrope_inter_stage B.G_A x (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
          ⟨hyC, uniEngShiftedStageCover_subset_thickening B.G_A routeB07C1_negαExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32 hCN⟩)
      · exact hynb (routeB07C1_child_subGrope_inter_stage B.G_A x (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
          ⟨hyC, uniEngShiftedStageCover_subset_thickening B.G_A routeB07C1_αExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32 hCP⟩)
      · exact hynb hbN
      · rcases hyC with hyB | hyCaps
        · exact Set.disjoint_left.mp hBody_disj hyB (SmoothModelGrope4D.bdry_subset_bodyCarrier chP hbP)
        · have hyS : y ∈ B.G_A.stage.toThickened.thickening := by
            have hbC_sub : Set.range bP.map ⊆ Set.range b_c.map :=
              Set.range_comp_subset_range (subDiscAttachingCoord (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32) b_c.map
            cases x with
            | inl j => exact B.G_A.stage.toThickened.basisA_subset j (hbC_sub hbP)
            | inr j => exact B.G_A.stage.toThickened.basisB_subset j (hbC_sub hbP)
          exact hynb (routeB07C1_child_subGrope_inter_stage B.G_A x (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
            ⟨Or.inr hyCaps, hyS⟩)
    have hPos_U : chP.carrier \ Set.range bP.map ⊆ B.V_room x \ Z_av := fun y ⟨hyC, hynb⟩ => by
      have hyV : y ∈ B.V_room x := B.hVroom_child x (hChP_sub hyC)
      refine ⟨hyV, ?_⟩
      rintro (((((hK | hZ) | hCN) | hCP) | hbN) | hbP)
      · exact Set.disjoint_left.mp hKtor_disj_Uminus hK (B.hVroom_sub x hyV).1
      · exact Set.disjoint_left.mp hZSraw_disj_Uminus hZ (B.hVroom_sub x hyV).1
      · exact hynb (routeB07C1_child_subGrope_inter_stage B.G_A x (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
          ⟨hyC, uniEngShiftedStageCover_subset_thickening B.G_A routeB07C1_negαExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32 hCN⟩)
      · exact hynb (routeB07C1_child_subGrope_inter_stage B.G_A x (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
          ⟨hyC, uniEngShiftedStageCover_subset_thickening B.G_A routeB07C1_αExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32 hCP⟩)
      · rcases hyC with hyB | hyCaps
        · exact Set.disjoint_left.mp hBody_disj (SmoothModelGrope4D.bdry_subset_bodyCarrier chN hbN) hyB
        · have hyS : y ∈ B.G_A.stage.toThickened.thickening := by
            have hbC_sub : Set.range bN.map ⊆ Set.range b_c.map :=
              Set.range_comp_subset_range (subDiscAttachingCoord (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32) b_c.map
            cases x with
            | inl j => exact B.G_A.stage.toThickened.basisA_subset j (hbC_sub hbN)
            | inr j => exact B.G_A.stage.toThickened.basisB_subset j (hbC_sub hbN)
          exact hynb (routeB07C1_child_subGrope_inter_stage B.G_A x (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
            ⟨Or.inr hyCaps, hyS⟩)
      · exact hynb hbP
    have hr45_sub_body : r₄.support ∪ ⋃ i₄, (dec.r₅ i₁ i₂d o i₄).support ⊆ fplusTowerBody (dec.h₃ i₁ i₂d o) := by
      rw [dec.eq₄ i₁ i₂d o]
      refine union_subset subset_union_left (iUnion_subset fun i₄ => ?_)
      refine Subset.trans ?_ ((subset_iUnion (fun i₄' => fplusTowerBody (h₄ i₄')) i₄).trans subset_union_right)
      change (dec.r₅ i₁ i₂d o i₄).support ⊆ fplusTowerBody (dec.h₄ i₁ i₂d o i₄)
      rw [dec.eq₅ i₁ i₂d o i₄]; exact subset_union_left
    exact p1bStep3_uniEng_resolve_single_r3_outlet P.orient r₄ h₄
      (by obtain ⟨s⟩ := dec.ne₄ i₁ i₂d o; exact ⟨s.1, s.2⟩) ha₄
      (dec.r₅ i₁ i₂d o) (dec.h₅ i₁ i₂d o)
      (fun i₄ => by obtain ⟨s⟩ := dec.ne₅ i₁ i₂d o i₄; exact ⟨s.1, s.2⟩) (dec.eq₅ i₁ i₂d o)
      (dec.r₆ i₁ i₂d o) (dec.h₆ i₁ i₂d o) (dec.eq₆ i₁ i₂d o)
      T6.openW T6.smooth T6.regular T6.injective hW_obs hh₃_W
      (B.V_room x) (B.hVroom_o x) (hUroom_obs.mono_left ((B.hVroom_sub x).trans (sdiff_subset.trans hUminus_sub)))
      (dec.eq₄ i₁ i₂d o ▸ B.hVroom_h3 x) (B.hVroom_cone x)
      Z_av hZ_cl hZ_disj_h3 chN chP
      (subset_union_right.trans subset_union_left) subset_union_right
      hNeg_U hPos_U hBody_disj hNegCaps_PosBody hPosCaps_NegBody
      (hchN_avoid.1.mono_right (image_mono (hr45_sub_body.trans subset_union_right)))
      (hchP_avoid.1.mono_right (image_mono (hr45_sub_body.trans subset_union_right)))
      (hchN_avoid.2.mono_right (image_mono (dec.eq₄ i₁ i₂d o ▸ subset_union_right)))
      (hchP_avoid.2.mono_right (image_mono (dec.eq₄ i₁ i₂d o ▸ subset_union_right)))
      (U_priv o) (hUpriv_o o) (hUpriv_disj_r45 o) (hUpriv_pw o)
      (D_parent o) (hDpar_dif o) (hDpar_germ o) (hDpar_in_Upriv o)
  let out := fun x => Classical.choice (hOut_ex x)
  let cast45 (i₃ : r₃d.Outlet) :
      (Σ i₄ : (dec.r₄ i₁ i₂d i₃).Outlet, (dec.r₅ i₁ i₂d i₃ i₄).Outlet) ≃
      (Σ i₄ : (dec.r₄ i₁ i₂d (B.e_out (B.e_out.symm i₃))).Outlet,
        (dec.r₅ i₁ i₂d (B.e_out (B.e_out.symm i₃)) i₄).Outlet) :=
    Equiv.cast (by rw [B.e_out.apply_symm_apply i₃])
  let V_priv_raw (q : RouteB07C1MinusIdx dec i₁ i₂) := (out (B.e_out.symm q.1)).V_priv (cast45 q.1 ⟨q.2.1, q.2.2⟩)
  let stage_new (q : RouteB07C1MinusIdx dec i₁ i₂) := (out (B.e_out.symm q.1)).stage_new (cast45 q.1 ⟨q.2.1, q.2.2⟩)
  let W_new (q : RouteB07C1MinusIdx dec i₁ i₂) := (out (B.e_out.symm q.1)).W_new (cast45 q.1 ⟨q.2.1, q.2.2⟩)
  let Φ_new (q : RouteB07C1MinusIdx dec i₁ i₂) := (out (B.e_out.symm q.1)).Φ_new (cast45 q.1 ⟨q.2.1, q.2.2⟩)
  let D_st (q : RouteB07C1MinusIdx dec i₁ i₂) := (out (B.e_out.symm q.1)).D_st (cast45 q.1 ⟨q.2.1, q.2.2⟩)
  have hRaw_props : ∀ q : RouteB07C1MinusIdx dec i₁ i₂,
      let x := B.e_out.symm q.1
      let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
      let bN := b_c.subDisc (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
      let bP := b_c.subDisc (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
      IsOpen (V_priv_raw q) ∧
      V_priv_raw q ⊆ B.V_room x \
        ((K_avoid_tor ∪ Z_Sraw_core ∪ CovNeg ∪ CovPos ∪ Set.range bN.map ∪ Set.range bP.map) ∪
          (out x).chNeg_h1.carrier ∪ (out x).chPos_h1.carrier ∪
          T6.Φ '' ((dec.r₄ i₁ i₂d q.1).support ∪ ⋃ i₄, (dec.r₅ i₁ i₂d q.1 i₄).support)) ∧
      IsOpen (W_new q) ∧ (stage_new q).support ⊆ W_new q ∧
      (stage_new q).interiorSupport ⊆ U_priv q.1 q.2.1 q.2.2 ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_new q) (W_new q) ∧
      InjOn (Φ_new q) (W_new q) ∧
      (∀ y ∈ W_new q, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_new q y) ∘ Φ_new q) y)) ∧
      Φ_new q '' W_new q ⊆ B.V_room x ∧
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
    let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
    let bN := b_c.subDisc (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let bP := b_c.subDisc (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let Z_av := K_avoid_tor ∪ Z_Sraw_core ∪ CovNeg ∪ CovPos ∪ Set.range bN.map ∪ Set.range bP.map
    have hGen : ∀ {o₁ o₂ : r₃d.Outlet} (ho : o₁ = o₂)
        (O : UniEngSingleR3OutletOut (dec.r₄ i₁ i₂d o₁) (dec.r₅ i₁ i₂d o₁) T6.Φ (B.V_room x) Z_av (U_priv o₁)
          ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
          ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1)
        (j₄ : (dec.r₄ i₁ i₂d o₂).Outlet) (j₅ : (dec.r₅ i₁ i₂d o₂ j₄).Outlet),
        let p : (Σ a₄ : (dec.r₄ i₁ i₂d o₁).Outlet, (dec.r₅ i₁ i₂d o₁ a₄).Outlet) :=
          (Equiv.cast (by rw [ho]) :
            (Σ a₄ : (dec.r₄ i₁ i₂d o₂).Outlet, (dec.r₅ i₁ i₂d o₂ a₄).Outlet) ≃
            (Σ a₄ : (dec.r₄ i₁ i₂d o₁).Outlet, (dec.r₅ i₁ i₂d o₁ a₄).Outlet)) ⟨j₄, j₅⟩
        IsOpen (O.V_priv p) ∧
        O.V_priv p ⊆ B.V_room x \ (Z_av ∪ O.chNeg_h1.carrier ∪ O.chPos_h1.carrier ∪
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
  have hVraw_pw : Pairwise fun q₁ q₂ : RouteB07C1MinusIdx dec i₁ i₂ => Disjoint (V_priv_raw q₁) (V_priv_raw q₂) := by
    rintro ⟨a₃, a₄, a₅⟩ ⟨b₃, b₄, b₅⟩ hne
    by_cases h3 : a₃ = b₃
    · subst h3
      have hp_ne : (⟨a₄, a₅⟩ : Σ i₄ : (dec.r₄ i₁ i₂d a₃).Outlet, (dec.r₅ i₁ i₂d a₃ i₄).Outlet) ≠ ⟨b₄, b₅⟩ := by
        intro h; exact hne (by cases h; rfl)
      exact (out (B.e_out.symm a₃)).hVpriv_pw (fun h => hp_ne ((cast45 a₃).injective h))
    · exact (B.hVroom_pw (fun h => h3 (B.e_out.symm.injective h))).mono
        ((hRaw_props ⟨a₃, a₄, a₅⟩).2.1.trans sdiff_subset)
        ((hRaw_props ⟨b₃, b₄, b₅⟩).2.1.trans sdiff_subset)
  exact ⟨{
    out := out
    V_priv_raw := V_priv_raw
    stage_new := stage_new
    W_new := W_new
    Φ_new := Φ_new
    D_st := D_st
    hRaw_props := hRaw_props
    hVraw_pw := hVraw_pw
  }⟩

/-! ## Section 3 — `S_B` Collar Formula, `r₃` Partition, and Off-Core Disjointness -/

set_option maxHeartbeats 1600000 in
/-- `S_B` outer collar formula, open polar map `huInv_open`, and 3-piece partition of `T6.Φ '' r₃.surface.image`. -/
theorem routeB07C1_SB_collar_and_r3_partition
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv) :
    let r₃ := dec.r₃ i₁ i₂
    ∃ R3_in : Set M,
      IsClosed R3_in ∧
      Disjoint R3_in (B.S₂'.torusMap B.j' '' modelPuncturedTorus4D) ∧
      T6.Φ '' r₃.surface.image ⊆ R3_in ∪ B.S₂'.toThickened.thickening ∪ B.S_B.toThickened.coreSurface ∧
      (∀ (u : Euc2) (hu_lo : 1 - B.δ_B / 4 ≤ ‖u‖), ‖u‖ ≤ 1 →
        have hu_pos : 0 < ‖u‖ := by linarith [B.hδB8, hu_lo]
        have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
        let z_u : ℂ := (1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖))) •
          (p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm
            ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
        z_u ∈ r₃.surface.sites.puncturedDisk ∧
        (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2)) ∧
        B.S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
          T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u))) ∧
      (∀ O : Set Euc2, IsOpen O → (∀ u ∈ O, 1 - B.δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
        IsOpen ((fun u : Euc2 =>
          if hu : ‖u‖ = 0 then (0 : ℂ) else
          let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
          (1 - B.ρ_tor * (1 + B.Λ_c * (1 - ‖u‖))) •
            (p1bStep3_pinchBridgeCircle B.lam_tor (unitCircleEquivBoundaryS1_A9.symm
              ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' O)) := by
  classical
  intro r₃
  let r₂ := dec.r₂ i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach r₂ (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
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
  exact ⟨R3_in, hR3in_cl, hR3in_disj_tor, hr3_partition, hSB_collar_r3, by rw [B.hlam_eq]; exact huInv_open⟩

set_option maxHeartbeats 1600000 in
/-- Off-core disjointness of `S_B.baseMap (u_p, v_p)` (`v_p ≠ 0`) from `T6.Φ '' r₃.surface.image`. -/
theorem routeB07C1_SB_off_core
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    {δ_B' : ℝ} (hδB'4 : δ_B' ≤ B.δ_B / 4) :
    ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
      B.S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' (dec.r₃ i₁ i₂).surface.image := by
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach r₂ (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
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
  have hpinch_cross : ∀ (h1 : p1bStep3_pinchBridgeCircle B.lam_tor
        (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) = 1), v_p 0 = 0 := by
    intro h1
    have h1' : p1bStep3_pinchBridgeCircle B.lam_tor
        (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) = circleParam 0 := by
      rwa [circleParam_zero]
    have hbr := congrArg oaiCircleBridge_A9 (h1'.trans (p1bStep3_sub1E_pinchBridgeCircle_antiE0 B.lam_tor).symm)
    rw [p1bStep3_oaiCircleBridge_apply_pinchBridge, p1bStep3_oaiCircleBridge_apply_pinchBridge] at hbr
    have hcp : (circlePinchMap B.lam_tor cross) 1 = (circlePinchMap B.lam_tor torusAntiE0) 1 :=
      congrArg (fun q : Euc2 => q 1) (by simpa using hbr : circlePinchMap B.lam_tor cross = circlePinchMap B.lam_tor torusAntiE0)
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
  have hout_props : out_pt.1 ∈ puncturedTorus ∧ ‖out_pt.2‖ ≤ 2 * B.ρ_tor ∧
      (out_pt.2.im = 0 → v_p 1 = 0) ∧
      (∀ ζ : unitCircle, out_pt.1 = i₂.1.2.coordinateCircle ζ → v_p 0 = 0) := by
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

end RouteB07C1OutletsAndCollar

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB07C1_resolve_outlets
#print axioms Poincare4DModern.Core.routeB07C1_SB_collar_and_r3_partition
#print axioms Poincare4DModern.Core.routeB07C1_SB_off_core
