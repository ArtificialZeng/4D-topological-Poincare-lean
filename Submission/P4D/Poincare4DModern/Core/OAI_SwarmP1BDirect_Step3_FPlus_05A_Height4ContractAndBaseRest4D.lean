import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_01_Lemma182Height24D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Prop. 18.1 Step 0 Helpers (`OAI_SwarmP1BDirect_Step3_FPlus_05A_Height4ContractAndBaseRest4D`)

Modular geometric building blocks powering `FPlus_05B_CloseProp181Step04D` (closing literal
`P1BStep3Prop181_Step0_PrecontractDuals`):
1. **`fplus_height4_grope_balanced_contract`**: contracts ANY height-4 `SmoothModelGrope4D b 4`
   inside `U_open \ Z_ext` via two applications (`4 → 2` then `2 → 0`) of compiled
   `p1bStep3_height2_family_balanced_contract` (`Close3A_01`), emitting a balanced, self-transverse,
   finite-DP, triple-free `Δ0 : SmoothCap4D b` agreeing with `T4.stage.baseMap` on `{r_col ≤ ‖p.1‖}`.
2. **`fplus_stage_polarBoundary`**: builds `b_S : FramedDiskBoundary M K` matching
   `Φ ∘ r.attachingBoundary.chart ∘ p1bStep3_polarCollarMap η ρ_base 1` on `attachingRegion`.
3. **`fplus_dualStage1Outlet` & `fplus_stage1_baseRest_props`**: partitions `T6.baseCarrier` into
   `K_rest₁` (disjoint from handle `i₁.1.1` of `dec.r₁.surface` and from `(dec.h₁ i₁d).support`),
   `K_colL := T6.Φ '' T6.L ∪ range T6.collar.collarMap`, `T6.Φ '' (dec.r₁.surface.image ∪ (dec.h₁ i₁d).support)`,
   and `T6.Φ '' (dec.r₂ i₁).surface.image`.
4. **`fplus_Kproj_disj_of_openNbhd_circle`**: proves that for ANY closed `Z` disjoint from the
   attaching circle `Φ '' (r_par.chart '' (torusInclusion p_j '' (f_dual.coordinateCircle '' S¹) × {0}))`,
   small `α > 0` and `ρ_tor > 0` keep the projected linking annulus `K_proj` 100% disjoint from `Z`!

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

/-! ## Section 1 — Height-4 Grope Balanced Contraction (`4 → 2 → 0`) -/

section Height4BalancedContract

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma fplus_grope_caps_subset_body_union_open {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      SmoothModelGrope4D.capsCarrier G ⊆
        SmoothModelGrope4D.bodyCarrier G ∪ SmoothModelGrope4D.openCapsCarrier G
  | 0, b, C => by
      rintro y ⟨p, rfl⟩
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · exact Or.inr ⟨p, hp, rfl⟩
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun hlt => hp (mem_ball_zero_iff.mpr hlt))
        exact Or.inl ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (C.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩).symm⟩
  | _ + 1, _, G => by
      rintro y (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        rcases fplus_grope_caps_subset_body_union_open (G.childA j) hj with hb | ho
        · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩)))
        · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨j, ho⟩))
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        rcases fplus_grope_caps_subset_body_union_open (G.childB j) hj with hb | ho
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩))
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, ho⟩))

private lemma fplus_grope_openCaps_subset_caps {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _ => image_subset_range _ _
  | _ + 1, _, G =>
      union_subset_union
        (iUnion_mono fun j => fplus_grope_openCaps_subset_caps (G.childA j))
        (iUnion_mono fun j => fplus_grope_openCaps_subset_caps (G.childB j))

private lemma fplus_grope_carrier_eq_body_union_open {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b h) :
    SmoothModelGrope4D.carrier G =
      SmoothModelGrope4D.bodyCarrier G ∪ SmoothModelGrope4D.openCapsCarrier G := by
  apply Subset.antisymm
  · exact union_subset subset_union_left (fplus_grope_caps_subset_body_union_open G)
  · refine union_subset subset_union_left ?_
    exact (fplus_grope_openCaps_subset_caps G).trans subset_union_right

set_option maxHeartbeats 1600000 in
/-- **Height-4 Grope Balanced Contraction (`fplus_height4_grope_balanced_contract`)**:
Contracts any height-4 `SmoothModelGrope4D b 4` inside `U_open \ Z_ext` via two direct calls to
compiled `p1bStep3_height2_family_balanced_contract` (`4 → 2` then `2 → 0`), emitting a single
self-transverse, finite-DP, triple-free, balanced `Δ0 : SmoothCap4D b` agreeing with `T4.stage.baseMap`
on an outer collar `{r_col ≤ ‖p.1‖}`! -/
theorem fplus_height4_grope_balanced_contract
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (T4 : SmoothModelGrope4D b 4)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (Z_ext : Set M) (hZ_cl : IsClosed Z_ext)
    (hT4_UZ : T4.carrier \ Set.range b.map ⊆ U_open \ Z_ext) :
    ∃ (Δ0 : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        Δ0.disc.framing p = T4.stage.baseMap (handleToEuc4 p)) ∧
      Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_ext ∧
      Set.range Δ0.disc.framing ⊆ (U_open \ Z_ext) ∪ Set.range b.map ∧
      (∀ x y : ClosedD2, x ≠ y → Δ0.disc.core x = Δ0.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D Δ0.disc) (discCoreMap4D Δ0.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ0.disc.core p.1 = Δ0.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        Δ0.disc.core x = Δ0.disc.core y → Δ0.disc.core x ≠ Δ0.disc.core z) ∧
      discSelfInterSignSum orient Δ0.disc = 0 := by
  classical
  let g1 := T4.stage.toThickened.genus
  let b1 : Fin g1 ⊕ Fin g1 → FramedDiskBoundary M K :=
    Sum.elim T4.stage.toThickened.basisA T4.stage.toThickened.basisB
  let C3 : ∀ x : Fin g1 ⊕ Fin g1, SmoothModelGrope4D (b1 x) 3 := fun x =>
    match x with | Sum.inl j => T4.childA j | Sum.inr j => T4.childB j
  let Idx := Σ x : Fin g1 ⊕ Fin g1,
    Fin (C3 x).stage.toThickened.genus ⊕ Fin (C3 x).stage.toThickened.genus
  let b2 : Idx → FramedDiskBoundary M K := fun idx =>
    Sum.elim (C3 idx.1).stage.toThickened.basisA (C3 idx.1).stage.toThickened.basisB idx.2
  let G2 : ∀ idx : Idx, SmoothModelGrope4D (b2 idx) 2 := fun idx =>
    match idx with
    | ⟨x, Sum.inl l⟩ => (C3 x).childA l
    | ⟨x, Sum.inr l⟩ => (C3 x).childB l
  have hC3_body_sub : ∀ x, SmoothModelGrope4D.bodyCarrier (C3 x) ⊆ T4.bodyCarrier := by
    rintro (j | j)
    · exact (subset_iUnion (fun k => SmoothModelGrope4D.bodyCarrier (T4.childA k)) j).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun k => SmoothModelGrope4D.bodyCarrier (T4.childB k)) j).trans subset_union_right
  have hC3_open_sub : ∀ x, SmoothModelGrope4D.openCapsCarrier (C3 x) ⊆ T4.openCapsCarrier := by
    rintro (j | j)
    · exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier (T4.childA k)) j).trans subset_union_left
    · exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier (T4.childB k)) j).trans subset_union_right
  have hG2_body_sub_C3 : ∀ idx : Idx, SmoothModelGrope4D.bodyCarrier (G2 idx) ⊆
      SmoothModelGrope4D.bodyCarrier (C3 idx.1) := by
    rintro ⟨x, l | l⟩
    · exact (subset_iUnion (fun k => SmoothModelGrope4D.bodyCarrier ((C3 x).childA k)) l).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun k => SmoothModelGrope4D.bodyCarrier ((C3 x).childB k)) l).trans subset_union_right
  have hG2_open_sub_C3 : ∀ idx : Idx, SmoothModelGrope4D.openCapsCarrier (G2 idx) ⊆
      SmoothModelGrope4D.openCapsCarrier (C3 idx.1) := by
    rintro ⟨x, l | l⟩
    · exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((C3 x).childA k)) l).trans subset_union_left
    · exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((C3 x).childB k)) l).trans subset_union_right
  have hG2_inter_C3stage : ∀ idx : Idx,
      SmoothModelGrope4D.bodyCarrier (G2 idx) ∩ (C3 idx.1).stage.toThickened.thickening =
        Set.range (b2 idx).map := by
    rintro ⟨x, l | l⟩
    · exact (C3 x).childA_inter_stage l
    · exact (C3 x).childB_inter_stage l
  have hC3_inter_S1 : ∀ x, SmoothModelGrope4D.bodyCarrier (C3 x) ∩ T4.stage.toThickened.thickening =
      Set.range (b1 x).map := by
    rintro (j | j); exact T4.childA_inter_stage j; exact T4.childB_inter_stage j
  have hBody_pw : Pairwise fun idx₁ idx₂ : Idx =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G2 idx₁)) (SmoothModelGrope4D.bodyCarrier (G2 idx₂)) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hx : x₁ = x₂
    · subst hx
      have hy : y₁ ≠ y₂ := fun h => hne (by subst h; rfl)
      have hpw := (C3 x₁).child_body_pw hy
      cases y₁ <;> cases y₂ <;> exact hpw
    · have h1 : SmoothModelGrope4D.bodyCarrier (G2 ⟨x₁, y₁⟩) ⊆
          Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (T4.childA j))
            (fun j => SmoothModelGrope4D.bodyCarrier (T4.childB j)) x₁ := by
        cases x₁ with
        | inl j₁ => exact hG2_body_sub_C3 ⟨Sum.inl j₁, y₁⟩
        | inr j₁ => exact hG2_body_sub_C3 ⟨Sum.inr j₁, y₁⟩
      have h2 : SmoothModelGrope4D.bodyCarrier (G2 ⟨x₂, y₂⟩) ⊆
          Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (T4.childA j))
            (fun j => SmoothModelGrope4D.bodyCarrier (T4.childB j)) x₂ := by
        cases x₂ with
        | inl j₂ => exact hG2_body_sub_C3 ⟨Sum.inl j₂, y₂⟩
        | inr j₂ => exact hG2_body_sub_C3 ⟨Sum.inr j₂, y₂⟩
      exact (T4.child_body_pw hx).mono h1 h2
  have hCaps_disj_body : ∀ idx₁ idx₂ : Idx,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G2 idx₁)) (SmoothModelGrope4D.bodyCarrier (G2 idx₂)) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    have hdisj := T4.child_openCaps_disj_body x₁
    have hsub1 : SmoothModelGrope4D.openCapsCarrier (G2 ⟨x₁, y₁⟩) ⊆
        Sum.elim (fun j => SmoothModelGrope4D.openCapsCarrier (T4.childA j))
          (fun j => SmoothModelGrope4D.openCapsCarrier (T4.childB j)) x₁ := by
      cases x₁ with
      | inl j₁ => exact hG2_open_sub_C3 ⟨Sum.inl j₁, y₁⟩
      | inr j₁ => exact hG2_open_sub_C3 ⟨Sum.inr j₁, y₁⟩
    exact hdisj.mono hsub1 ((hG2_body_sub_C3 ⟨x₂, y₂⟩).trans (hC3_body_sub x₂))
  let Z_low : Set M := T4.stage.toThickened.thickening ∪ ⋃ x : Fin g1 ⊕ Fin g1, (C3 x).stage.toThickened.thickening
  have hZlow_cl : IsClosed Z_low :=
    (T4.stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun x => (C3 x).stage.toThickened.isCompact_thickening)).isClosed
  have hZlow_sub_body : Z_low ⊆ T4.bodyCarrier :=
    union_subset (subset_union_left.trans subset_union_left)
      (iUnion_subset fun x => (subset_union_left.trans subset_union_left).trans (hC3_body_sub x))
  have hG2_UZ : ∀ idx : Idx, (G2 idx).carrier \ Set.range (b2 idx).map ⊆ U_open \ (Z_ext ∪ Z_low) := by
    rintro ⟨x₁, y₁⟩ y ⟨hy_car, hy_nb2⟩
    have hy_not_Zlow : y ∉ Z_low := by
      rw [fplus_grope_carrier_eq_body_union_open] at hy_car
      rcases hy_car with hy_b | hy_o
      · rintro (hyS1 | hyS2)
        · have hyb1 : y ∈ Set.range (b1 x₁).map :=
            hC3_inter_S1 x₁ ▸ ⟨hG2_body_sub_C3 ⟨x₁, y₁⟩ hy_b, hyS1⟩
          have hyC3s : y ∈ (C3 x₁).stage.toThickened.thickening :=
            (C3 x₁).stage.toThickened.bdry_subset hyb1
          exact hy_nb2 (hG2_inter_C3stage ⟨x₁, y₁⟩ ▸ ⟨hy_b, hyC3s⟩)
        · rcases mem_iUnion.mp hyS2 with ⟨x', hx'⟩
          by_cases hx : x' = x₁
          · subst hx; exact hy_nb2 (hG2_inter_C3stage ⟨x', y₁⟩ ▸ ⟨hy_b, hx'⟩)
          · have h1 : y ∈ Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (T4.childA j))
                (fun j => SmoothModelGrope4D.bodyCarrier (T4.childB j)) x₁ := by
              cases x₁ with
              | inl j₁ => exact hG2_body_sub_C3 ⟨Sum.inl j₁, y₁⟩ hy_b
              | inr j₁ => exact hG2_body_sub_C3 ⟨Sum.inr j₁, y₁⟩ hy_b
            have h2 : y ∈ Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (T4.childA j))
                (fun j => SmoothModelGrope4D.bodyCarrier (T4.childB j)) x' := by
              have h : y ∈ SmoothModelGrope4D.bodyCarrier (C3 x') :=
                (subset_union_left.trans subset_union_left) hx'
              cases x' <;> exact h
            exact Set.disjoint_left.mp (T4.child_body_pw hx) h2 h1
      · intro hyZ
        have hopenT4 : y ∈ T4.openCapsCarrier := hC3_open_sub x₁ (hG2_open_sub_C3 ⟨x₁, y₁⟩ hy_o)
        exact Set.disjoint_left.mp (p1bStep3_grope_openCaps_disj_body T4) hopenT4 (hZlow_sub_body hyZ)
    have hy_T4 : y ∈ T4.carrier := by
      rw [fplus_grope_carrier_eq_body_union_open] at hy_car ⊢
      rcases hy_car with hb | ho
      · exact Or.inl (hC3_body_sub x₁ (hG2_body_sub_C3 ⟨x₁, y₁⟩ hb))
      · exact Or.inr (hC3_open_sub x₁ (hG2_open_sub_C3 ⟨x₁, y₁⟩ ho))
    have hy_nb : y ∉ Set.range b.map := fun hb =>
      hy_not_Zlow (Or.inl (T4.stage.toThickened.bdry_subset hb))
    have hUZ := hT4_UZ ⟨hy_T4, hy_nb⟩
    exact ⟨hUZ.1, fun h => h.elim hUZ.2 hy_not_Zlow⟩
  -- Call 1 (`4 → 2`): contract all height-2 Stage-2 children simultaneously!
  obtain ⟨Δ2, _, _, _, hΔ2_open, hΔ2_rng, _, _, _, _, _⟩ :=
    p1bStep3_height2_family_balanced_contract orient G2 hBody_pw hCaps_disj_body
      U_open hU_open hU_K (Z_ext ∪ Z_low) (hZ_cl.union hZlow_cl) hG2_UZ
  let C1_new : ∀ x : Fin g1 ⊕ Fin g1, SmoothModelGrope4D (b1 x) 1 := fun x =>
    { stage := (C3 x).stage
      childA := fun l => Δ2 ⟨x, Sum.inl l⟩
      childB := fun l => Δ2 ⟨x, Sum.inr l⟩
      childA_inter_stage := fun l => by
        apply Subset.antisymm _ (subset_inter Subset.rfl ((C3 x).stage.toThickened.basisA_subset l))
        exact inter_subset_left
      childB_inter_stage := fun l => by
        apply Subset.antisymm _ (subset_inter Subset.rfl ((C3 x).stage.toThickened.basisB_subset l))
        exact inter_subset_left
      child_body_pw := by
        have hA_sub : ∀ l, Set.range ((C3 x).stage.toThickened.basisA l).map ⊆
            SmoothModelGrope4D.bodyCarrier ((C3 x).childA l) := fun l =>
          ((C3 x).childA_inter_stage l).symm ▸ inter_subset_left
        have hB_sub : ∀ l, Set.range ((C3 x).stage.toThickened.basisB l).map ⊆
            SmoothModelGrope4D.bodyCarrier ((C3 x).childB l) := fun l =>
          ((C3 x).childB_inter_stage l).symm ▸ inter_subset_left
        rintro (l₁ | l₁) (l₂ | l₂) hne
        · exact ((C3 x).child_body_pw hne).mono (hA_sub l₁) (hA_sub l₂)
        · exact ((C3 x).child_body_pw hne).mono (hA_sub l₁) (hB_sub l₂)
        · exact ((C3 x).child_body_pw hne).mono (hB_sub l₁) (hA_sub l₂)
        · exact ((C3 x).child_body_pw hne).mono (hB_sub l₁) (hB_sub l₂)
      child_openCaps_disj_body := by
        rintro (l | l)
        · refine Disjoint.mono_left (hΔ2_open ⟨x, Sum.inl l⟩) ?_
          rw [Set.disjoint_left]; rintro y ⟨_, hnot⟩ ((hS | hA) | hB)
          · exact hnot (Or.inr (Or.inr (mem_iUnion.mpr ⟨x, hS⟩)))
          · rcases mem_iUnion.mp hA with ⟨l', hl'⟩
            exact hnot (Or.inr (Or.inr (mem_iUnion.mpr ⟨x, (C3 x).stage.toThickened.basisA_subset l' hl'⟩)))
          · rcases mem_iUnion.mp hB with ⟨l', hl'⟩
            exact hnot (Or.inr (Or.inr (mem_iUnion.mpr ⟨x, (C3 x).stage.toThickened.basisB_subset l' hl'⟩)))
        · refine Disjoint.mono_left (hΔ2_open ⟨x, Sum.inr l⟩) ?_
          rw [Set.disjoint_left]; rintro y ⟨_, hnot⟩ ((hS | hA) | hB)
          · exact hnot (Or.inr (Or.inr (mem_iUnion.mpr ⟨x, hS⟩)))
          · rcases mem_iUnion.mp hA with ⟨l', hl'⟩
            exact hnot (Or.inr (Or.inr (mem_iUnion.mpr ⟨x, (C3 x).stage.toThickened.basisA_subset l' hl'⟩)))
          · rcases mem_iUnion.mp hB with ⟨l', hl'⟩
            exact hnot (Or.inr (Or.inr (mem_iUnion.mpr ⟨x, (C3 x).stage.toThickened.basisB_subset l' hl'⟩))) }
  have hC1_body_eq : ∀ x, SmoothModelGrope4D.bodyCarrier (C1_new x) = (C3 x).stage.toThickened.thickening := fun x => by
    apply Subset.antisymm
    · refine union_subset (union_subset Subset.rfl (iUnion_subset fun l => (C3 x).stage.toThickened.basisA_subset l))
        (iUnion_subset fun l => (C3 x).stage.toThickened.basisB_subset l)
    · exact subset_union_left.trans subset_union_left
  have hC1_body_A : ∀ j : Fin T4.stage.toThickened.genus,
      (smoothModelGropeLevel K 1).bodyCarrier (C1_new (Sum.inl j)) =
        (T4.childA j).stage.toThickened.thickening := fun j => hC1_body_eq (Sum.inl j)
  have hC1_body_B : ∀ j : Fin T4.stage.toThickened.genus,
      (smoothModelGropeLevel K 1).bodyCarrier (C1_new (Sum.inr j)) =
        (T4.childB j).stage.toThickened.thickening := fun j => hC1_body_eq (Sum.inr j)
  let T2 : SmoothModelGrope4D b 2 :=
    { stage := T4.stage
      childA := fun j => C1_new (Sum.inl j)
      childB := fun j => C1_new (Sum.inr j)
      childA_inter_stage := fun j => by
        apply Subset.antisymm
        · exact (inter_subset_inter_left _ ((hC1_body_A j).subset.trans (subset_union_left.trans subset_union_left))).trans
            (T4.childA_inter_stage j).subset
        · exact subset_inter ((T4.childA j).stage.toThickened.bdry_subset.trans (hC1_body_A j).symm.subset)
            (T4.stage.toThickened.basisA_subset j)
      childB_inter_stage := fun j => by
        apply Subset.antisymm
        · exact (inter_subset_inter_left _ ((hC1_body_B j).subset.trans (subset_union_left.trans subset_union_left))).trans
            (T4.childB_inter_stage j).subset
        · exact subset_inter ((T4.childB j).stage.toThickened.bdry_subset.trans (hC1_body_B j).symm.subset)
            (T4.stage.toThickened.basisB_subset j)
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne <;> dsimp only [Sum.elim]
        · exact (T4.child_body_pw hne).mono ((hC1_body_A j₁).subset.trans (subset_union_left.trans subset_union_left))
            ((hC1_body_A j₂).subset.trans (subset_union_left.trans subset_union_left))
        · exact (T4.child_body_pw hne).mono ((hC1_body_A j₁).subset.trans (subset_union_left.trans subset_union_left))
            ((hC1_body_B j₂).subset.trans (subset_union_left.trans subset_union_left))
        · exact (T4.child_body_pw hne).mono ((hC1_body_B j₁).subset.trans (subset_union_left.trans subset_union_left))
            ((hC1_body_A j₂).subset.trans (subset_union_left.trans subset_union_left))
        · exact (T4.child_body_pw hne).mono ((hC1_body_B j₁).subset.trans (subset_union_left.trans subset_union_left))
            ((hC1_body_B j₂).subset.trans (subset_union_left.trans subset_union_left))
      child_openCaps_disj_body := by
        have hT2_body : (T4.stage.toThickened.thickening ∪
            ⋃ j, (smoothModelGropeLevel K 1).bodyCarrier (C1_new (Sum.inl j))) ∪
            ⋃ j, (smoothModelGropeLevel K 1).bodyCarrier (C1_new (Sum.inr j)) ⊆ Z_low := by
          refine union_subset (union_subset subset_union_left (iUnion_subset fun j => ?_)) (iUnion_subset fun j => ?_)
          · exact (hC1_body_A j).subset.trans
              ((subset_iUnion (fun x => (C3 x).stage.toThickened.thickening) (Sum.inl j)).trans subset_union_right)
          · exact (hC1_body_B j).subset.trans
              ((subset_iUnion (fun x => (C3 x).stage.toThickened.thickening) (Sum.inr j)).trans subset_union_right)
        have hone : ∀ x, Disjoint (SmoothModelGrope4D.openCapsCarrier (C1_new x)) Z_low := fun x =>
          Disjoint.union_left
            (disjoint_iUnion_left.mpr fun l =>
              Set.disjoint_left.mpr fun _ hy hz => (hΔ2_open ⟨x, Sum.inl l⟩ hy).2 (Or.inr hz))
            (disjoint_iUnion_left.mpr fun l =>
              Set.disjoint_left.mpr fun _ hy hz => (hΔ2_open ⟨x, Sum.inr l⟩ hy).2 (Or.inr hz))
        rintro (j | j)
        · exact (hone (Sum.inl j)).mono_right hT2_body
        · exact (hone (Sum.inr j)).mono_right hT2_body }
  have hT2_UZ : T2.carrier \ Set.range b.map ⊆ U_open \ Z_ext := by
    intro y ⟨hy, hnb⟩
    rcases hy with ((hS1 | hA) | hB) | (hCA | hCB)
    · exact hT4_UZ ⟨Or.inl (Or.inl (Or.inl hS1)), hnb⟩
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      exact hT4_UZ ⟨Or.inl (hC3_body_sub (Sum.inl j)
        (subset_union_left (subset_union_left ((hC1_body_A j).subset hj)))), hnb⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      exact hT4_UZ ⟨Or.inl (hC3_body_sub (Sum.inr j)
        (subset_union_left (subset_union_left ((hC1_body_B j).subset hj)))), hnb⟩
    · rcases mem_iUnion.mp hCA with ⟨j, hj⟩
      rcases hj with h1 | h2
      · rcases mem_iUnion.mp h1 with ⟨l, hl⟩
        rcases hΔ2_rng ⟨Sum.inl j, Sum.inl l⟩ hl with hUZ | hb2
        · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl hZ)⟩
        · exact hT4_UZ ⟨Or.inl (hC3_body_sub (Sum.inl j)
            (subset_union_left (subset_union_left ((C3 (Sum.inl j)).stage.toThickened.basisA_subset l hb2)))), hnb⟩
      · rcases mem_iUnion.mp h2 with ⟨l, hl⟩
        rcases hΔ2_rng ⟨Sum.inl j, Sum.inr l⟩ hl with hUZ | hb2
        · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl hZ)⟩
        · exact hT4_UZ ⟨Or.inl (hC3_body_sub (Sum.inl j)
            (subset_union_left (subset_union_left ((C3 (Sum.inl j)).stage.toThickened.basisB_subset l hb2)))), hnb⟩
    · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
      rcases hj with h1 | h2
      · rcases mem_iUnion.mp h1 with ⟨l, hl⟩
        rcases hΔ2_rng ⟨Sum.inr j, Sum.inl l⟩ hl with hUZ | hb2
        · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl hZ)⟩
        · exact hT4_UZ ⟨Or.inl (hC3_body_sub (Sum.inr j)
            (subset_union_left (subset_union_left ((C3 (Sum.inr j)).stage.toThickened.basisA_subset l hb2)))), hnb⟩
      · rcases mem_iUnion.mp h2 with ⟨l, hl⟩
        rcases hΔ2_rng ⟨Sum.inr j, Sum.inr l⟩ hl with hUZ | hb2
        · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl hZ)⟩
        · exact hT4_UZ ⟨Or.inl (hC3_body_sub (Sum.inr j)
            (subset_union_left (subset_union_left ((C3 (Sum.inr j)).stage.toThickened.basisB_subset l hb2)))), hnb⟩
  -- Call 2 (`2 → 0`): contract singleton height-2 `T2` into balanced `Δ0`!
  obtain ⟨Δ_u, r_u, hr_lt, hcol, hopen, hrng, _, hsign, hfin, hnt, hbal⟩ :=
    p1bStep3_height2_family_balanced_contract orient (ι := Unit) (b := fun _ => b) (fun _ => T2)
      (fun _ _ hne => (hne rfl).elim)
      (fun _ _ => p1bStep3_grope_openCaps_disj_body T2)
      U_open hU_open hU_K Z_ext hZ_cl (fun _ => hT2_UZ)
  exact ⟨Δ_u (), r_u (), hr_lt (), hcol (), hopen (), hrng (), hsign (), hfin (), hnt (), hbal ()⟩

end Height4BalancedContract

/-! ## Section 2 — Polar Collar Boundary Builder (`fplus_stage_polarBoundary`) -/

section PolarBoundary

/-- Builds `b_S : FramedDiskBoundary M K` matching `Φ ∘ r.attachingBoundary.chart ∘ p1bStep3_polarCollarMap η ρ_base 1`
on `attachingRegion` for small `0 < ρ_base < ρ_bdy`. -/
theorem fplus_stage_polarBoundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (r : FramedSurface)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_inj : InjOn Φ W)
    (hr_W : r.image ⊆ W) (hW_K : Disjoint (Φ '' W) K)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ ρ_bdy : ℝ, 0 < ρ_bdy ∧
      ∀ {ρ_base : ℝ}, 0 < ρ_base → ρ_base < ρ_bdy →
        ∃ b_S : FramedDiskBoundary M K,
          ∀ p : attachingRegion,
            b_S.map p = Φ (r.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1))) := by
  classical
  let g := r.attachingBoundary
  obtain ⟨e_g, hg_src, hg_dif, hg_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hOg_open : IsOpen (e_g.source ∩ g.chart ⁻¹' W) :=
    (hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source hWo
  have hOg_sub : attachingCircle ⊆ e_g.source ∩ g.chart ⁻¹' W := fun w hw =>
    ⟨hg_src hw, hr_W (r.attachingBoundary_subset_image ⟨w, hw, rfl⟩)⟩
  obtain ⟨δ_g, hδg0, hδg_th⟩ := isCompact_attachingCircle.exists_thickening_subset_open hOg_open hOg_sub
  obtain ⟨C_chi, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  let ρ_bdy : ℝ := min (δ_g / 4) (min (1 / (4 * (C_chi + 1))) (min (η / 4) (1 / 8)))
  have hρbdy0 : 0 < ρ_bdy := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  refine ⟨ρ_bdy, hρbdy0, fun {ρ_base} hρ0 hρ_lt => ?_⟩
  have hρ_δ : ρ_base < δ_g / 4 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
  have hρ_C : ρ_base < 1 / (4 * (C_chi + 1)) := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_η : ρ_base < η / 4 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_8 : ρ_base < 1 / 8 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_Cη : ρ_base * C_chi ≤ 1 / 4 := by
    have h1 : ρ_base * (C_chi + 1) < 1 / 4 := by
      have hmul := mul_lt_mul_of_pos_right hρ_C (by positivity : 0 < C_chi + 1)
      have hEq : 1 / (4 * (C_chi + 1)) * (C_chi + 1) = 1 / 4 := by
        field_simp [show C_chi + 1 ≠ 0 by positivity]
      linarith
    nlinarith
  obtain ⟨_, hpol_cd, _, hpol_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 (by norm_num : |(1 : ℝ)| = 1)
      hC_pos hC_bd hρ_Cη (by linarith)
  have hPol_in_Og : ∀ p : attachingRegion,
      p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1) ∈ e_g.source ∩ g.chart ⁻¹' W := by
    intro p
    refine hδg_th (Metric.mem_thickening_iff.mpr ?_)
    have hu1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hv_le : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hv1 : |(p.1.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc2) 1).trans hv_le
    let u_c : ℂ := euc2ToComplex_A9 p.1.1.1
    have huc_n : ‖u_c‖ = 1 := by simp [u_c, hu1]
    refine ⟨(u_c, 0), attachingCircle_iff.mpr ⟨huc_n, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
    have hpc2 : ‖(p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1)).2‖ ≤ 2 * ρ_base :=
      fplus_polarCollarMap_snd_norm_le hρ0 (by norm_num) (by simpa [handleToEuc4] using hv_le)
    have hpc1 : ‖(p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1)).1 - u_c‖ ≤ ρ_base := by
      rw [p1bStep3_polarCollarMap_eq_outer (by simp [handleToEuc4, hu1]; linarith)]
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hu1, p1bStep3_radNorm2D,
        p1bStep3_collarChi_one hη0 (show 1 - η / 8 ≤ 1 by linarith), mul_one, div_one]
      have hsub : (1 - ρ_base * Real.cos ((p.1.2 : Euc2) 1 / 8)) • u_c - u_c =
          (-(ρ_base * Real.cos ((p.1.2 : Euc2) 1 / 8))) • u_c := by
        rw [sub_smul, one_smul, sub_sub_cancel_left, neg_smul]
      change ‖(1 - ρ_base * Real.cos ((p.1.2 : Euc2) 1 / 8)) • u_c - u_c‖ ≤ ρ_base
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hρ0, huc_n, mul_one]
      nlinarith [Real.abs_cos_le_one ((p.1.2 : Euc2) 1 / 8)]
    exact max_lt (by linarith) (by linarith)
  let b_fn : attachingRegion → M := fun p =>
    Φ (g.chart (p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1)))
  have hb_cont : Continuous b_fn := by
    have hpol_c : Continuous (fun p : attachingRegion => p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1)) := by
      refine hpol_cd.continuousOn.comp_continuous (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p => ?_
      have h1 : |(p.1.2 : Euc2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      show |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| < 3 / 2
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    have hg_c : Continuous (fun p : attachingRegion => g.chart (p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1))) :=
      (hg_eq ▸ e_g.continuousOn).comp_continuous hpol_c fun p => (hPol_in_Og p).1
    exact hΦ_cd.continuousOn.comp_continuous hg_c fun p => (hPol_in_Og p).2
  have hb_inj : Function.Injective b_fn := fun p₁ p₂ hEq => by
    have h1 := hΦ_inj (hPol_in_Og p₁).2 (hPol_in_Og p₂).2 hEq
    have h2 := e_g.injOn (hPol_in_Og p₁).1 (hPol_in_Og p₂).1 (by rw [congrFun hg_eq, congrFun hg_eq]; exact h1)
    have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p₁.1)).2 1| ≤ 3 / 2 := by
      have h : |(p₁.1.2 : Euc2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p₁.1.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p₁.1.2.2)
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    have hv2 : |(euc4ToEuc2Prod (handleToEuc4 p₂.1)).2 1| ≤ 3 / 2 := by
      have h : |(p₂.1.2 : Euc2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p₂.1.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p₂.1.2.2)
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (hpol_inj hv1 hv2 h2))
  have : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  exact ⟨⟨b_fn, (hb_cont.isClosedEmbedding hb_inj).isEmbedding,
    hW_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, (hPol_in_Og p).2, rfl⟩)⟩, fun _ => rfl⟩

end PolarBoundary

/-! ## Section 3 — Stage-1 Base Carrier Partition & `K_proj` Circle-Avoidance -/

section Stage1BaseRestAndCircleAvoid

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Dual Stage-1 outlet on the same handle of `dec.r₁` as `i₁`. -/
def fplus_dualStage1Outlet {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) : dec.r₁.Outlet :=
  ⟨(i₁.1.1, p1bStep3_swapFactor i₁.1.2), Or.inl rfl⟩

lemma fplus_dualStage1Outlet_ne {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) : fplus_dualStage1Outlet dec i₁ ≠ i₁ := fun h =>
  p1bStep3_swapFactor_ne i₁.1.2 (congrArg (fun o : dec.r₁.Outlet => o.1.2) h)

/-- Closed subset of `T6.baseCarrier` consisting of all other Stage-1 children (`i₁' ∉ {i₁, i₁d}`)
and all Stage-2 children `h₂ i₁ i₂` of the target Stage-2 stage `r₂ i₁` (excluding `L`, `collar`,
`r₁`, `h₁ i₁d`, and `r₂ i₁`). -/
def fplus_stage1_baseRest {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) : Set M :=
  T6.Φ '' ((⋃ (i₁' : dec.r₁.Outlet) (_ : i₁' ≠ i₁ ∧ i₁' ≠ fplus_dualStage1Outlet dec i₁), (dec.h₁ i₁').support) ∪
    (⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support))

theorem fplus_stage1_baseRest_props
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) :
    let i₁d := fplus_dualStage1Outlet dec i₁
    let K_rest := fplus_stage1_baseRest T6 dec i₁
    IsClosed K_rest ∧
    Disjoint K_rest (T6.Φ '' (dec.r₁.surface.chart ''
      ((dec.r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) ∧
    Disjoint K_rest (T6.Φ '' (dec.h₁ i₁d).support) ∧
    T6.baseCarrier ⊆ K_rest ∪ (T6.Φ '' T6.L ∪ Set.range T6.collar.collarMap) ∪
      T6.Φ '' (dec.r₁.surface.image ∪ (dec.h₁ i₁d).support) ∪
      T6.Φ '' (dec.r₂ i₁).surface.image := by
  classical
  intro i₁d K_rest
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  let S_rest : Set complexTwoSpace :=
    (⋃ (i₁' : dec.r₁.Outlet) (_ : i₁' ≠ i₁ ∧ i₁' ≠ i₁d), (dec.h₁ i₁').support) ∪
    (⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support)
  have hSrest_W : S_rest ⊆ T6.W :=
    union_subset (iUnion₂_subset fun i₁' _ => (Tower.child_subset dec.h₁ i₁').trans hs₁)
      (iUnion_subset fun i₂ => (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂)
  have hSrest_cpt : IsCompact S_rest := by
    have _ : Finite dec.r₁.Outlet := inferInstance
    have _ : Finite (dec.r₂ i₁).Outlet := inferInstance
    exact (isCompact_iUnion fun i₁' => by by_cases h : i₁' ≠ i₁ ∧ i₁' ≠ i₁d <;> simp [h, (dec.h₁ i₁').compact_support]).union
      (isCompact_iUnion fun i₂ => (dec.h₂ i₁ i₂).compact_support)
  have hKrest_cl : IsClosed K_rest :=
    (hSrest_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono hSrest_W)).isClosed
  let K_tor_c : Set complexTwoSpace := dec.r₁.surface.chart ''
    ((dec.r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKtor_sub_r1 : K_tor_c ⊆ dec.r₁.surface.image := by
    rintro _ ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨_, dec.r₁.surface.sites.torus_mem_surface i₁.1.1.2 t ht, rfl⟩
  have hKtor_W : K_tor_c ⊆ T6.W := (hKtor_sub_r1.trans (subset_union_left.trans (Tower.stage dec.h₁))).trans hs₁
  have hh2_sub_h1int : ∀ i₂, (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).interiorSupport := by
    intro i₂ x hx; rw [dec.eq₂ i₁]
    refine ⟨Tower.child_subset (dec.h₂ i₁) i₂ hx, fun hb => ?_⟩
    have hr2 : x ∈ (dec.r₂ i₁).support := subset_union_left ((dec.r₂ i₁).surface.attachingBoundary_subset_image hb)
    have hc : x ∈ (dec.h₂ i₁ i₂).attachingBoundary.support := (ha₂.contact i₂) ▸ ⟨hr2, hx⟩
    rw [(ha₂.entry i₂).framedCircle_image_eq] at hc
    exact ((dec.r₂ i₁).surface.outgoingBoundary_subset_interior i₂.1 hc).2 hb
  have hSrest_disj_tor : Disjoint S_rest K_tor_c := by
    refine Disjoint.union_left ?_ ?_
    · refine disjoint_iUnion₂_left.mpr fun i₁' ⟨hne1, hne1d⟩ => ?_
      rw [Set.disjoint_left]; intro x hx1' hxtor
      have hx_r1 : x ∈ dec.r₁.support := subset_union_left (hKtor_sub_r1 hxtor)
      have hx_att : x ∈ (dec.h₁ i₁').attachingBoundary.support := (ha₁.contact i₁') ▸ ⟨hx_r1, hx1'⟩
      rw [(ha₁.entry i₁').framedCircle_image_eq, TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at hx_att
      rcases hx_att with ⟨θ, rfl⟩
      rw [FramedSurface.circle_outgoingBoundary] at hxtor
      rcases hxtor with ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, hEq⟩
      have hw0 : w = 0 := hw; subst hw0
      have hpl := dec.r₁.surface.embeddingOn_parametrization.injOn
        (dec.r₁.surface.sites.torus_mem_surface i₁.1.1.2 t ht)
        (dec.r₁.surface.sites.torus_mem_surface i₁'.1.1.2 _
          (axes_subset_puncturedTorus (coordinateCircle_axes i₁'.1.2 θ))) hEq
      have hsite := dec.r₁.surface.sites.torusInclusion_eq i₁.1.1.2 i₁'.1.1.2
        (puncturedTorus_subset_chart ht)
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes i₁'.1.2 θ))) hpl
      have h1 : i₁'.1.1 = i₁.1.1 := Subtype.ext hsite.1.symm
      cases hf : i₁.1.2 <;> cases hf' : i₁'.1.2
      · exact hne1 (Subtype.ext (Prod.ext h1 (hf'.trans hf.symm)))
      · exact hne1d (Subtype.ext (Prod.ext h1 (by simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hf, hf'])))
      · exact hne1d (Subtype.ext (Prod.ext h1 (by simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hf, hf'])))
      · exact hne1 (Subtype.ext (Prod.ext h1 (hf'.trans hf.symm)))
    · refine disjoint_iUnion_left.mpr fun i₂ => ?_
      exact (ha₁.interior_disjoint i₁).mono (hh2_sub_h1int i₂) (fun _ h => subset_union_left (hKtor_sub_r1 h))
  have hh1d_W : (dec.h₁ i₁d).support ⊆ T6.W := (Tower.child_subset dec.h₁ i₁d).trans hs₁
  have hSrest_disj_h1d : Disjoint S_rest (dec.h₁ i₁d).support := by
    refine Disjoint.union_left ?_ ?_
    · refine disjoint_iUnion₂_left.mpr fun i₁' ⟨_, hne1d⟩ => ?_
      rw [Set.disjoint_left]; intro x hx1' hx1d
      by_cases hb : x ∈ (dec.h₁ i₁').attachingBoundary.support
      · have hx_r1 : x ∈ dec.r₁.support :=
          subset_union_left (dec.r₁.surface.outgoingBoundary_subset_interior i₁'.1
            ((ha₁.entry i₁').framedCircle_image_eq ▸ hb)).1
        have hb1d : x ∈ (dec.h₁ i₁d).attachingBoundary.support := (ha₁.contact i₁d) ▸ ⟨hx_r1, hx1d⟩
        rw [(ha₁.entry i₁').framedCircle_image_eq, TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at hb
        rw [(ha₁.entry i₁d).framedCircle_image_eq, TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at hb1d
        rcases hb with ⟨θ₁, rfl⟩; rcases hb1d with ⟨θ₂, hEq⟩
        rw [FramedSurface.circle_outgoingBoundary, FramedSurface.circle_outgoingBoundary] at hEq
        have hpl := dec.r₁.surface.embeddingOn_parametrization.injOn
          (dec.r₁.surface.sites.torus_mem_surface i₁d.1.1.2 _
            (axes_subset_puncturedTorus (coordinateCircle_axes i₁d.1.2 θ₂)))
          (dec.r₁.surface.sites.torus_mem_surface i₁'.1.1.2 _
            (axes_subset_puncturedTorus (coordinateCircle_axes i₁'.1.2 θ₁))) hEq
        have hsite := dec.r₁.surface.sites.torusInclusion_eq i₁d.1.1.2 i₁'.1.1.2
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes i₁d.1.2 θ₂)))
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes i₁'.1.2 θ₁))) hpl
        have h1 : i₁'.1.1 = i₁d.1.1 := Subtype.ext hsite.1.symm
        cases hf : i₁d.1.2 <;> cases hf' : i₁'.1.2
        · exact hne1d (Subtype.ext (Prod.ext h1 (hf'.trans hf.symm)))
        · have hi1' : i₁' = i₁ := Subtype.ext (Prod.ext (h1.trans rfl) (by
            have : i₁.1.2 = .second := by
              cases h0 : i₁.1.2
              · exfalso; simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, h0] at hf
              · rfl
            exact hf'.trans this.symm))
          exact ‹i₁' ≠ i₁ ∧ i₁' ≠ i₁d›.1 hi1'
        · have hi1' : i₁' = i₁ := Subtype.ext (Prod.ext (h1.trans rfl) (by
            have : i₁.1.2 = .first := by
              cases h0 : i₁.1.2
              · rfl
              · exfalso; simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, h0] at hf
            exact hf'.trans this.symm))
          exact ‹i₁' ≠ i₁ ∧ i₁' ≠ i₁d›.1 hi1'
        · exact hne1d (Subtype.ext (Prod.ext h1 (hf'.trans hf.symm)))
      · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hne1d) ⟨hx1', hb⟩ hx1d
    · refine disjoint_iUnion_left.mpr fun i₂ => ?_
      exact (ha₁.sibling_interior_disjoint (fplus_dualStage1Outlet_ne dec i₁).symm).mono_left (hh2_sub_h1int i₂)
  refine ⟨hKrest_cl,
    Set.disjoint_left.mpr (fun _ ⟨x, hx, h1⟩ ⟨y, hy, h2⟩ =>
      Set.disjoint_left.mp hSrest_disj_tor hx (T6.injective (hSrest_W hx) (hKtor_W hy) (h1.trans h2.symm) ▸ hy)),
    Set.disjoint_left.mpr (fun _ ⟨x, hx, h1⟩ ⟨y, hy, h2⟩ =>
      Set.disjoint_left.mp hSrest_disj_h1d hx (T6.injective (hSrest_W hx) (hh1d_W hy) (h1.trans h2.symm) ▸ hy)), ?_⟩
  rintro y (⟨x, hxT | hxL, rfl⟩ | hxCol)
  · rw [dec.eq₁] at hxT
    rcases hxT with (hr1 | ⟨hEq, _⟩) | hh1
    · exact Or.inl (Or.inr ⟨x, Or.inl hr1, rfl⟩)
    · cases hEq
    · rcases mem_iUnion.mp hh1 with ⟨i₁', hi₁'⟩
      by_cases h1 : i₁' = i₁
      · subst i₁'; rw [dec.eq₂ i₁] at hi₁'
        rcases hi₁' with (hr2 | ⟨hEq, _⟩) | hh2
        · exact Or.inr ⟨x, hr2, rfl⟩
        · cases hEq
        · rcases mem_iUnion.mp hh2 with ⟨i₂, hi₂⟩
          exact Or.inl (Or.inl (Or.inl ⟨x, Or.inr (mem_iUnion.mpr ⟨i₂, hi₂⟩), rfl⟩))
      · by_cases h1d : i₁' = i₁d
        · subst h1d; exact Or.inl (Or.inr ⟨x, Or.inr hi₁', rfl⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨x, Or.inl (mem_iUnion₂.mpr ⟨i₁', ⟨h1, h1d⟩, hi₁'⟩), rfl⟩))
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨x, hxL, rfl⟩)))
  · exact Or.inl (Or.inl (Or.inr (Or.inr hxCol)))

omit [SecondCountableTopology M] in
/-- **Circle-Avoidance of `K_proj` (`fplus_Kproj_disj_of_openNbhd_circle`)**:
Given any closed set `Z` disjoint from the compact attaching circle
`C_A := Φ '' (r_par.chart '' ((r_par.sites.torusInclusion p_j.1 '' (f_dual.coordinateCircle '' univ)) ×ˢ {0}))`,
there exist `α_max > 0` and `ρ_max > 0` such that for ALL `0 < α ≤ α_max`, `0 < ρ ≤ sin α / 8`,
and `0 < ρ_tor ≤ ρ_max`, the projected linking annulus `K_proj` is **100% DISJOINT from `Z`**! -/
theorem fplus_Kproj_disj_of_openNbhd_circle
    {K : Set M}
    (r_par : FramedSurface) {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hr_W : r_par.image ⊆ W)
    (p_j : r_par.sites.sites) (f_tgt : TorusFactor)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hZ_disj_CA : Disjoint Z (Φ '' (r_par.chart ''
      ((r_par.sites.torusInclusion p_j.1 '' (Set.range (p1bStep3_swapFactor f_tgt).coordinateCircle)) ×ˢ
        ({(0 : ℂ)} : Set ℂ))))) :
    ∃ (α_max ρ_max : ℝ), 0 < α_max ∧ α_max ≤ 1 / 16 ∧ 0 < ρ_max ∧ ρ_max ≤ 1 / (16 * Real.pi) ∧
      ∀ {b₂ : FramedDiskBoundary M K} (S₂ : SmoothModelSurfaceStage4D b₂) (j : Fin S₂.toThickened.genus)
        {ρ_tor : ℝ}, 0 < ρ_tor → ρ_tor ≤ ρ_max →
        (∀ z : Euc4, S₂.torusMap j z =
          Φ (r_par.chart (Prod.map (r_par.sites.torusInclusion p_j.1) id
            (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z)))) →
        ∀ {α ρ : ℝ}, 0 < α → α ≤ α_max → 0 < ρ → ρ ≤ Real.sin α / 8 →
        let S₂' : SmoothModelSurfaceStage4D (match f_tgt with | .second => b₂ | .first => b₂.p1bStep3A_negV) :=
          match f_tgt with | .second => S₂ | .first => S₂.p1bStep3A_swapAB
        let j' : Fin S₂'.toThickened.genus := j.cast (by cases f_tgt <;> rfl)
        Disjoint Z
          (S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
            {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
              ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  classical
  obtain ⟨e_r, U_surf, _, O_tor, ρ_tube, _, _, he_eq, _, _, hρt0, htube_sub, _, _, _, _,
      hOtor_open, hpt_Otor, hOtor_src, hOtor_surf⟩ :=
    p1bStep3_oai_stage_openTube r_par hWo hr_W
  let G_tor : twoTorus × ℂ → M := fun p => Φ (r_par.chart (r_par.sites.torusInclusion p_j.1 p.1, p.2))
  let D_tor : Set (twoTorus × ℂ) := O_tor ×ˢ ball (0 : ℂ) ρ_tube
  have hDtor_open : IsOpen D_tor := hOtor_open.prod isOpen_ball
  have hGtor_cont : ContinuousOn G_tor D_tor := by
    have h1 : ContinuousOn (fun p : twoTorus × ℂ => (r_par.sites.torusInclusion p_j.1 p.1, p.2)) D_tor :=
      ((r_par.sites.diffeoOn_torusInclusion p_j.2).cont.mono hOtor_src).prodMap continuousOn_id
    have h2 : ContinuousOn (fun p : twoTorus × ℂ => r_par.chart (r_par.sites.torusInclusion p_j.1 p.1, p.2)) D_tor :=
      (he_eq ▸ e_r.continuousOn).comp h1 fun p hp =>
        (htube_sub ⟨hOtor_surf p_j.1 p_j.2 ⟨p.1, hp.1, rfl⟩, hp.2⟩).1
    exact hΦ_cd.continuousOn.comp h2 fun p hp =>
      (htube_sub ⟨hOtor_surf p_j.1 p_j.2 ⟨p.1, hp.1, rfl⟩, hp.2⟩).2
  let K_CA : Set (twoTorus × ℂ) := Set.range (p1bStep3_swapFactor f_tgt).coordinateCircle ×ˢ ({(0 : ℂ)} : Set ℂ)
  have hKCA_sub_D : K_CA ⊆ D_tor := by
    rintro ⟨t, w⟩ ⟨⟨ζ, rfl⟩, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨hpt_Otor (axes_subset_puncturedTorus (coordinateCircle_axes _ ζ)), mem_ball_self hρt0⟩
  have hKCA_cpt : IsCompact K_CA := by
    have hc : Continuous (p1bStep3_swapFactor f_tgt).coordinateCircle := by
      cases f_tgt
      · exact continuous_const.prodMk continuous_id
      · exact continuous_id.prodMk continuous_const
    exact (isCompact_range hc).prod isCompact_singleton
  have hO_tor_open : IsOpen (D_tor ∩ G_tor ⁻¹' Zᶜ) :=
    hGtor_cont.isOpen_inter_preimage hDtor_open hZ_cl.isOpen_compl
  have hKCA_sub_O : K_CA ⊆ D_tor ∩ G_tor ⁻¹' Zᶜ := fun p hp => by
    refine ⟨hKCA_sub_D hp, fun hZ => ?_⟩
    rcases hp with ⟨⟨ζ, hζ⟩, hw⟩
    have hw0 : p.2 = 0 := hw
    exact Set.disjoint_left.mp hZ_disj_CA hZ
      ⟨_, ⟨(r_par.sites.torusInclusion p_j.1 p.1, p.2), ⟨⟨_, ⟨ζ, hζ⟩, rfl⟩, hw0⟩, rfl⟩, rfl⟩
  obtain ⟨δ_t, hδt0, hδt_th⟩ := hKCA_cpt.exists_thickening_subset_open hO_tor_open hKCA_sub_O
  -- Notice: for `φ_ang ∈ [-1/4, 1/4]` and `lam ∈ (0, 1]`, `p1bStep3_pinchBridgeCircle lam (rotAngle2D φ_ang antiE0)`
  -- equals `circleParam (lam * (φ_ang / (2π)))`! Wait: check `circlePinchMap_rotAntiE0`!
  -- Actually `circlePinchMap_rotAntiE0` gives `oaiCircleBridge_A9 (pinchBridgeCircle lam (symm (rot φ_ang antiE0)))`
  -- `= symm (rot (lam * φ_ang) antiE0)`! So `dist (pinchBridgeCircle lam (symm (rot φ_ang antiE0))) (circleParam 0) ≤ |φ_ang|`!
  let α_max : ℝ := min (1 / 16) (δ_t / 4)
  let ρ_max : ℝ := min (1 / (16 * Real.pi)) (min (δ_t / 2) (ρ_tube / 2))
  have hαmax0 : 0 < α_max := lt_min (by norm_num) (by positivity)
  have hρmax0 : 0 < ρ_max := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨α_max, ρ_max, hαmax0, min_le_left _ _, hρmax0, min_le_left _ _,
    fun {b₂} S₂ j {ρ_tor} hρtor0 hρtor_le hS2_tor {α ρ} hα0 hα_le hρ0 hρ => ?_⟩
  intro S₂' j'
  have hα16 : α ≤ 1 / 16 := hα_le.trans (min_le_left _ _)
  have hα_δ : α ≤ δ_t / 4 := hα_le.trans (min_le_right _ _)
  have hρtor_pi : ρ_tor ≤ 1 / (16 * Real.pi) := hρtor_le.trans (min_le_left _ _)
  have hρtor_δ : ρ_tor ≤ δ_t / 2 := hρtor_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlam0 : 0 < 2 * Real.pi * ρ_tor := by positivity
  have hlam1 : 2 * Real.pi * ρ_tor ≤ 1 := by
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_pi (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  -- Bound `dist (p1bStep3_pinchBridgeCircle lam (symm (rot φ_ang antiE0))) (circleParam 0) ≤ |φ_ang|` for `|φ_ang| ≤ 1/4`:
  have hpb_close : ∀ {φ_ang : ℝ} (hφ : |φ_ang| ≤ 1 / 4),
      let φ_pt : BoundaryS1 := ⟨rotAngle2D φ_ang torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      dist (p1bStep3_pinchBridgeCircle (2 * Real.pi * ρ_tor) (unitCircleEquivBoundaryS1_A9.symm φ_pt))
        (circleParam 0) ≤ |φ_ang| := by
    intro φ_ang hφ φ_pt
    set lam := 2 * Real.pi * ρ_tor
    set w := p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm φ_pt)
    have hbr := p1bStep3_oaiCircleBridge_apply_pinchBridge lam (unitCircleEquivBoundaryS1_A9.symm φ_pt)
    have hcp := circlePinchMap_rotAntiE0 lam hφ
    -- `unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 w) = rot (lam * φ_ang) torusAntiE0`
    have hbr_eq : (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 w)).1 = rotAngle2D (lam * φ_ang) torusAntiE0 := by
      rw [hbr, Homeomorph.apply_symm_apply]
      dsimp only
      rw [Homeomorph.apply_symm_apply]
      exact hcp
    -- Also `rot (lam * φ_ang) torusAntiE0` has `x-coord = -cos (lam * φ_ang) < 0`, so `oaiCircleBridge_A9` is negation `-`!
    have hlamφ : |lam * φ_ang| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hlam0]; nlinarith [abs_nonneg φ_ang]
    have hcos_pos : 0 < Real.cos (lam * φ_ang) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := lam * φ_ang)
      have h2 : (lam * φ_ang) ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (lam * φ_ang)]
      linarith
    have hw_neg : w.val = -(euc2ToComplex_A9 (rotAngle2D (lam * φ_ang) torusAntiE0)) := by
      have h0 : (oaiCircleBridge_A9 w).val = euc2ToComplex_A9 (rotAngle2D (lam * φ_ang) torusAntiE0) := by
        have := congrArg (fun u : Euc2 => euc2ToComplex_A9 u) hbr_eq
        simpa [unitCircleEquivBoundaryS1_A9, euc2ToComplex_A9] using this
      have hre_neg : (oaiCircleBridge_A9 w).val.re < 0 := by
        rw [h0, rotAngle2D_torusAntiE0]; simp [euc2ToComplex_A9]; linarith
      -- Check `oaiCircleBridge_A9` on `re > 0`! Since `oaiCircleBridge_A9` is involutive/negation on `re < 0`,
      -- let's just verify `oaiCircleBridge_A9 (⟨-euc2ToComplex_A9 (rot (lam*φ_ang) antiE0), _⟩) = oaiCircleBridge_A9 w`!
      let w0 : unitCircle := ⟨-(euc2ToComplex_A9 (rotAngle2D (lam * φ_ang) torusAntiE0)),
        mem_unitCircleSet.mpr (by rw [norm_neg, euc2ToComplex_A9.norm_map, norm_rotAngle2D, norm_torusAntiE0])⟩
      have hw0_re : 0 < w0.val.re := by
        dsimp [w0]; rw [rotAngle2D_torusAntiE0]; simp; linarith
      have hbr0 : oaiCircleBridge_A9 w0 = oaiCircleBridge_A9 w := by
        apply Subtype.ext
        rw [oaiCircleBridge_A9_eq_neg_of_re_pos hw0_re, h0]
        simp [w0]
      exact congrArg Subtype.val (oaiCircleBridge_A9_bijective.1 hbr0).symm
    rw [Subtype.dist_eq, dist_eq_norm]
    have hcp0 : (circleParam 0).val = (1 : ℂ) := by rw [circleParam_zero]; rfl
    rw [hw_neg, hcp0, rotAngle2D_torusAntiE0]
    have hdiff_sq : ‖-(euc2ToComplex_A9 (WithLp.toLp 2 ![-Real.cos (lam * φ_ang), -Real.sin (lam * φ_ang)])) - 1‖ ^ 2 ≤
        (lam * φ_ang) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (-(euc2ToComplex_A9 (WithLp.toLp 2 ![-Real.cos (lam * φ_ang), -Real.sin (lam * φ_ang)])) - 1).re =
          Real.cos (lam * φ_ang) - 1 := by simp [euc2ToComplex_A9]
      have him : (-(euc2ToComplex_A9 (WithLp.toLp 2 ![-Real.cos (lam * φ_ang), -Real.sin (lam * φ_ang)])) - 1).im =
          Real.sin (lam * φ_ang) := by simp [euc2ToComplex_A9]
      rw [hre, him]
      have hcs : Real.cos (lam * φ_ang) ^ 2 + Real.sin (lam * φ_ang) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      have hcos_lb : 1 - (lam * φ_ang) ^ 2 / 2 ≤ Real.cos (lam * φ_ang) := Real.one_sub_sq_div_two_le_cos
      nlinarith
    have hle1 : ‖-(euc2ToComplex_A9 (WithLp.toLp 2 ![-Real.cos (lam * φ_ang), -Real.sin (lam * φ_ang)])) - 1‖ ≤ |lam * φ_ang| := by
      have : |lam * φ_ang| ^ 2 = (lam * φ_ang) ^ 2 := sq_abs _
      nlinarith [norm_nonneg (-(euc2ToComplex_A9 (WithLp.toLp 2 ![-Real.cos (lam * φ_ang), -Real.sin (lam * φ_ang)])) - 1),
        abs_nonneg (lam * φ_ang)]
    rw [abs_mul, abs_of_pos hlam0] at hle1
    nlinarith [abs_nonneg φ_ang]
  rw [Set.disjoint_left]
  rintro y hyZ ⟨_, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩
  set u := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
  set θ : Euc2 := ‖u‖⁻¹ • u
  set s : ℝ := 2 * (‖u‖ - 1)
  set φ_ang : ℝ := (1 / 8 : ℝ) * s * (Real.sin α + ρ * v 1)
  set ψ_ang : ℝ := Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * v 0
  have hu_pos : 0 < ‖u‖ := by linarith
  have hθ1 : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hφ1 : ‖rotAngle2D φ_ang torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hψ1 : ‖rotAngle2D ψ_ang torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hzv
  have hφ_le_α : |φ_ang| ≤ α / 4 := by
    have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hsin_le : |Real.sin α| ≤ α := by rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi]))]; exact Real.sin_le hα0.le
    have hsum : |Real.sin α + ρ * v 1| ≤ 2 * α := by
      calc |Real.sin α + ρ * v 1| ≤ |Real.sin α| + |ρ * v 1| := abs_add_le _ _
        _ = |Real.sin α| + ρ * |v 1| := by rw [abs_mul, abs_of_pos hρ0]
        _ ≤ α + (Real.sin α / 8) * 1 := add_le_add hsin_le (mul_le_mul hρ hv1 (abs_nonneg _) (by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.two_le_pi])]))
        _ ≤ 2 * α := by linarith [Real.sin_le hα0.le]
    dsimp only [φ_ang]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    nlinarith [abs_nonneg s, abs_nonneg (Real.sin α + ρ * v 1)]
  have hφ_4 : |φ_ang| ≤ 1 / 4 := by linarith
  have hw_eq := p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hα0 hα16 hρ0 hρ hz1 hz2 hzv
  let θ_c : unitCircle := p1bStep3_pinchBridgeCircle (2 * Real.pi * ρ_tor)
    (unitCircleEquivBoundaryS1_A9.symm ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩)
  let φ_c : unitCircle := p1bStep3_pinchBridgeCircle (2 * Real.pi * ρ_tor)
    (unitCircleEquivBoundaryS1_A9.symm ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩)
  have hdist_φ : dist φ_c (circleParam 0) ≤ |φ_ang| := hpb_close hφ_4
  cases f_tgt
  · -- `f_tgt = .first`, `swapFactor = .second` (`coordinateCircle ζ = (circleParam 0, ζ)`)
    change S₂.torusMap j (p1bStep3A_torusSwapInv (extRadUnitProj (modelLinkingAnnulus4D α ρ z))) = y at hEq
    rw [hw_eq, p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith : ‖rotAngle2D ψ_ang torusBaseE0‖ < 4), hS2_tor] at hEq
    have hneg0 : |(-(rotAngle2D ψ_ang torusBaseE0)) 0| < 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-(rotAngle2D ψ_ang torusBaseE0)) 0)
      rw [norm_neg, hψ1] at this; linarith
    have hneg1 : |(-(rotAngle2D ψ_ang torusBaseE0)) 1| < 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-(rotAngle2D ψ_ang torusBaseE0)) 1)
      rw [norm_neg, hψ1] at this; linarith
    rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hφ1 hθ1 hneg0 hneg1] at hEq
    set w_c : ℂ := p1bStep3_normalSign 1 (ρ_tor • euc2ToComplex_A9 (-(rotAngle2D ψ_ang torusBaseE0)))
    have hwc_n : ‖w_c‖ = ρ_tor := by
      dsimp only [w_c, p1bStep3_normalSign]; simp only [one_mul]
      change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 (-(rotAngle2D ψ_ang torusBaseE0))‖ = ρ_tor
      rw [norm_smul, Real.norm_of_nonneg hρtor0.le, euc2ToComplex_A9.norm_map, norm_neg, hψ1, mul_one]
    have hmem_O : ((φ_c, θ_c), w_c) ∈ D_tor ∩ G_tor ⁻¹' Zᶜ := by
      refine hδt_th (Metric.mem_thickening_iff.mpr ⟨((circleParam 0, θ_c), 0),
        ⟨⟨θ_c, by simp [p1bStep3_swapFactor, TorusFactor.coordinateCircle]⟩, rfl⟩, ?_⟩)
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right, hwc_n]
      exact max_lt (by linarith) (by linarith)
    have hEq' : G_tor ((φ_c, θ_c), w_c) = y := hEq
    exact hmem_O.2 (by show G_tor ((φ_c, θ_c), w_c) ∈ Z; rw [hEq']; exact hyZ)
  · -- `f_tgt = .second`, `swapFactor = .first` (`coordinateCircle ζ = (ζ, circleParam 0)`)
    change S₂.torusMap j (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) = y at hEq
    rw [hw_eq, hS2_tor] at hEq
    have hv0' : |(rotAngle2D ψ_ang torusBaseE0) 0| < 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ψ_ang torusBaseE0) 0)
      rw [hψ1] at this; linarith
    have hv1' : |(rotAngle2D ψ_ang torusBaseE0) 1| < 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ψ_ang torusBaseE0) 1)
      rw [hψ1] at this; linarith
    rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hθ1 hφ1 hv0' hv1'] at hEq
    set w_c : ℂ := p1bStep3_normalSign 1 (ρ_tor • euc2ToComplex_A9 (rotAngle2D ψ_ang torusBaseE0))
    have hwc_n : ‖w_c‖ = ρ_tor := by
      dsimp only [w_c, p1bStep3_normalSign]; simp only [one_mul]
      change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 (rotAngle2D ψ_ang torusBaseE0)‖ = ρ_tor
      rw [norm_smul, Real.norm_of_nonneg hρtor0.le, euc2ToComplex_A9.norm_map, hψ1, mul_one]
    have hmem_O : ((θ_c, φ_c), w_c) ∈ D_tor ∩ G_tor ⁻¹' Zᶜ := by
      refine hδt_th (Metric.mem_thickening_iff.mpr ⟨((θ_c, circleParam 0), 0),
        ⟨⟨θ_c, by simp [p1bStep3_swapFactor, TorusFactor.coordinateCircle]⟩, rfl⟩, ?_⟩)
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right, hwc_n]
      exact max_lt (by linarith) (by linarith)
    have hEq' : G_tor ((θ_c, φ_c), w_c) = y := hEq
    exact hmem_O.2 (by show G_tor ((θ_c, φ_c), w_c) ∈ Z; rw [hEq']; exact hyZ)

end Stage1BaseRestAndCircleAvoid

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_height4_grope_balanced_contract
#print axioms Poincare4DModern.Core.fplus_stage_polarBoundary
#print axioms Poincare4DModern.Core.fplus_stage1_baseRest_props
#print axioms Poincare4DModern.Core.fplus_Kproj_disj_of_openNbhd_circle
