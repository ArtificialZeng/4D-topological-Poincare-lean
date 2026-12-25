import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_04B_ModeIITowerLifts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A2B1:
# `c`-Independent Child Replacement (`3 → 2`) & Full-Support `bodyCarrier`-Avoiding Stage-2 Lift
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2B1_BodyAvoidStage2Lift4D`)

Provides the clean lifted-grope infrastructure for Prop. 18.1 Step 1 Phase A:
1. **`uniEngShiftedStageCover` & `p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2`**:
   - For any `G_A : SmoothModelGrope4D b 3` and any pre-contracted `c`-independent height-1 children
     `chA j`, `chB j` avoiding the `c`-independent compact stage cover `uniEngShiftedStageCover G_A`,
     assembles for EVERY `c ∈ (0, 1/32]` the rotated height-2 sub-grope `G_sub` ready for
     `p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory` (`04A2A`).
2. **`UniEngBodyAvoidFullSpec` & `p1bStep3_uniEng_lift_stage2_child_extCollar_bodyAvoidFull`**:
   - Upgrades `FPlus_01A/01B` + `RouteB_03C1` (replacing `fplus_towerBody_split` with
     `fplus_towerSupport_split` from `FPlus_04B`) to lift `dec.h₂ i₁ i₂` into `G_A : SmoothModelGrope4D b 3`
     with exact `extCollar` matching, certifying BOTH:
     - shifted `carrier` avoids `T6.Φ '' fplusTowerBody (dec.h₂ i₁ i₂)` (`r₃ ∪ r₄ ∪ r₅`), AND
     - shifted `bodyCarrier` avoids **FULL** `T6.Φ '' (dec.h₂ i₁ i₂).support` (`r₃ ∪ r₄ ∪ r₅ ∪ r₆`)!
   - Also exposes the exact child-to-outlet bijection `e_out : (Fin g ⊕ Fin g) ≃ (dec.r₃ i₁ i₂).Outlet`,
     pairwise disjointness of the rooms `(ch x).carrier ∪ T6.Φ '' (dec.h₃ i₁ i₂ (e_out x)).support`,
     and `c`-independent disjointness of `uniEngShiftedStageCover G_A` from `⋃ o, T6.Φ '' (dec.h₃ i₁ i₂ o).support`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section SubGropeReplace

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper boundary extractor matching `04A2A`'s `u04A2A_gropeBdry`. -/
abbrev uniEngGropeBdry {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (_G : SmoothModelGrope4D b a) : FramedDiskBoundary M K := b

/-- `c`-independent compact cover of `((G.shrinkOuterCollar c).1.rotNegPiDivTwo.stage.subStage α ρ).toThickened.thickening`:
the base image of `G.stage` united with the shifted torus images of `G.stage.rotNegPiDivTwo.subStage α ρ`. -/
def uniEngShiftedStageCover {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {α ρ : ℝ}
    (hα : |α| ≤ gropeShiftBound (a + 1)) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) : Set M :=
  (G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos)) ∪
  (⋃ j : Fin G.stage.toThickened.genus,
    (G.stage.rotNegPiDivTwo.subStage (hα.trans (gropeShiftBound_le_200 (a + 1))) hρ0 hρ32).torusMap j ''
      modelPuncturedTorus4D)

lemma isCompact_uniEngShiftedStageCover {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {α ρ : ℝ}
    (hα : |α| ≤ gropeShiftBound (a + 1)) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) :
    IsCompact (uniEngShiftedStageCover G hα hρ0 hρ32) := by
  have hbase : IsCompact (G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos)) :=
    ((isCompact_puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos).image
      isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      (G.stage.contMDiffOn_baseMap.continuousOn.mono G.stage.base_subset_dom)
  let S_sh := G.stage.rotNegPiDivTwo.subStage (hα.trans (gropeShiftBound_le_200 (a + 1))) hρ0 hρ32
  have htor : IsCompact (⋃ j : Fin G.stage.toThickened.genus, S_sh.torusMap j '' modelPuncturedTorus4D) :=
    isCompact_iUnion fun j =>
      step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((S_sh.contMDiffOn_torusMap j).continuousOn.mono (S_sh.torus_subset_dom j))
  exact hbase.union htor

lemma uniEngShiftedStageCover_subset_thickening {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {α ρ : ℝ}
    (hα : |α| ≤ gropeShiftBound (a + 1)) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) :
    uniEngShiftedStageCover G hα hρ0 hρ32 ⊆ G.stage.toThickened.thickening := by
  rintro y (hyB | hyT)
  · rw [G.stage.thickening_eq]; exact Or.inl hyB
  · have hα200 := hα.trans (gropeShiftBound_le_200 (a + 1))
    have hsub := G.stage.subStage_thickening_subset hα200 hρ0 hρ32
    have hEq : (G.stage.rotNegPiDivTwo.subStage hα200 hρ0 hρ32).torusMap =
        (G.stage.subStage hα200 hρ0 hρ32).torusMap := rfl
    rw [hEq] at hyT
    exact hsub (by rw [(G.stage.subStage hα200 hρ0 hρ32).thickening_eq]; exact Or.inr hyT)

private lemma u04A2B1_shrinkOuterCollar_stage_props
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    let G_cut := (G.shrinkOuterCollar hc0 hc).1
    (∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q)) ∧
    (∀ (j : Fin G.stage.toThickened.genus) (z : Euc4), G_cut.stage.torusMap j z = G.stage.torusMap j z) ∧
    G_cut.stage.toThickened.thickening ⊆ G.stage.toThickened.thickening := by
  intro G_cut
  have hbase : ∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q) := by
    intro p hp
    have hcs := (G.shrinkOuterCollar hc0 hc).2.2.2.2 p hp
    have hnf : ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ = collarShrink1D c ‖(p.1 : Euc2)‖ := by
      rw [collarShrink4D_norm_fst hc0.le hc, euc4ToEuc2Prod_handleToEuc4]
    have hle : collarShrink1D c ‖(p.1 : Euc2)‖ ≤ 1 - c := by
      rw [← collarShrink1D_one c]
      exact (strictMono_collarShrink1D hc0.le hc).monotone (mem_closedBall_zero_iff.mp p.1.2)
    let q_h : StandardHandle :=
      (⟨(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2)
    have hq_eq : handleToEuc4 q_h = collarShrink4D c (handleToEuc4 p) := by
      have hsnd : (p.2 : Euc2) = (euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).2 := by
        rw [collarShrink4D_snd, euc4ToEuc2Prod_handleToEuc4]
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, (p.2 : Euc2)) = _
      rw [hsnd]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
    have hq_pb : q_h ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos := by
      by_cases hle2 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
      · have hEq : handleToEuc4 q_h = handleToEuc4 p :=
          hq_eq.trans (collarShrink4D_eq_self (by simpa [handleToEuc4] using hle2))
        rwa [isEmbedding_handleToEuc4.injective hEq]
      · intro j; by_contra hlt; push Not at hlt
        have hq := punctureBall_norm_lt_quarter G.stage.genus_pos j hlt.le
        change ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ < 1 / 4 at hq
        rw [hnf] at hq
        have hgt := strictMono_collarShrink1D hc0.le hc (not_le.mp hle2)
        rw [collarShrink1D_eq_self le_rfl] at hgt; linarith
    exact ⟨q_h, hq_pb, rfl, hcs.trans (hq_eq ▸ rfl)⟩
  refine ⟨hbase, fun _ _ => rfl, ?_⟩
  rintro y (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT)
  · obtain ⟨q, hq, _, hEq⟩ := hbase p hp
    rw [G.stage.thickening_eq]; left
    exact ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, hEq.symm⟩
  · rw [G.stage.thickening_eq]; exact Or.inr hyT

lemma shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {α ρ : ℝ}
    (hα : |α| ≤ gropeShiftBound (a + 1)) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    ((G.shrinkOuterCollar hc0 hc).1.rotNegPiDivTwo.stage.subStage
      (hα.trans (gropeShiftBound_le_200 (a + 1))) hρ0 hρ32).toThickened.thickening ⊆
      uniEngShiftedStageCover G hα hρ0 hρ32 := by
  have hα200 := hα.trans (gropeShiftBound_le_200 (a + 1))
  let G_cut := (G.shrinkOuterCollar hc0 hc).1
  let S' := G_cut.rotNegPiDivTwo.stage.subStage hα200 hρ0 hρ32
  obtain ⟨hbase, htor, _⟩ := u04A2B1_shrinkOuterCollar_stage_props G hc0 hc
  rintro y hy
  rw [S'.thickening_eq] at hy
  rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT
  · left
    let v_strip : Euc2 := normalStripBlendMap α ρ p.1.1 p.2.1
    let v_rot_val : Euc2 := (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v_strip)))).2
    have hv_rot_norm : ‖v_rot_val‖ = ‖v_strip‖ := by
      dsimp [v_rot_val, collarRotMap]; simp [norm_rotAngle2D]
    let v' : ClosedD2 := ⟨v_rot_val, mem_closedBall_zero_iff.mpr (hv_rot_norm ▸
      normalStripBlendMap_maps_closedD2 (hα200.trans (by norm_num)) hρ0 hρ32 (mem_closedBall_zero_iff.mp p.2.2))⟩
    have harg : collarRotMap (-(Real.pi / 2)) (baseStripMap4D α ρ (handleToEuc4 p)) = handleToEuc4 (p.1, v') := by
      simp [baseStripMap4D, collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v', v_rot_val, v_strip]
    have hS'_eq : S'.baseMap (handleToEuc4 p) = G_cut.stage.baseMap (handleToEuc4 (p.1, v')) := by
      change G_cut.stage.baseMap (collarRotMap (-(Real.pi / 2)) (baseStripMap4D α ρ (handleToEuc4 p))) = _
      rw [harg]
    obtain ⟨q, hq, _, hEq⟩ := hbase (p.1, v') hp
    exact ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, (hS'_eq.trans hEq).symm⟩
  · right
    rcases mem_iUnion.mp hyT with ⟨j, ⟨z, hz, rfl⟩⟩
    refine mem_iUnion.mpr ⟨j, ⟨z, hz, ?_⟩⟩
    exact (htor j _).symm

private lemma u04A2B1_subGrope_bodyCarrier_eq
    {K : Set M} {b : FramedDiskBoundary M K} {d : ℕ}
    (H : SmoothModelGrope4D b (d + 1)) {α ρ : ℝ}
    (hα : |α| ≤ gropeShiftBound (d + 1)) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) :
    let hα200 : |α| ≤ 1 / 200 := hα.trans (gropeShiftBound_le_200 (d + 1))
    let hαA : |Real.arcsin (8 * α)| ≤ gropeShiftBound d := abs_arcsin_eight_le_gropeShiftBound hα
    let hαB : |-Real.arcsin (8 * α)| ≤ gropeShiftBound d := by rw [abs_neg]; exact hαA
    SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope H hα hρ0 hρ32).1 =
      (H.stage.subStage hα200 hρ0 hρ32).toThickened.thickening ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (H.childA j) hαA hρ0 hρ32).1) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (H.childB j) hαB hρ0 hρ32).1) :=
  rfl

private lemma u04A2B1_replace_children_general
    {K : Set M} {b : FramedDiskBoundary M K}
    (H : SmoothModelGrope4D b 3)
    {α ρ : ℝ} (hα : |α| ≤ gropeShiftBound 3) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (chA : ∀ j : Fin H.stage.toThickened.genus,
      SmoothModelGrope4D ((H.stage.toThickened.basisA j).subDisc
        (((abs_arcsin_eight_le_gropeShiftBound hα).trans (gropeShiftBound_le_200 2)).trans (by norm_num)) hρ0 hρ32) 1)
    (chB : ∀ j : Fin H.stage.toThickened.genus,
      SmoothModelGrope4D ((H.stage.toThickened.basisB j).subDisc
        ((((show |-Real.arcsin (8 * α)| ≤ gropeShiftBound 2 by
            rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hα)).trans
          (gropeShiftBound_le_200 2)).trans (by norm_num)) hρ0 hρ32) 1)
    (hchA_body : ∀ j, SmoothModelGrope4D.bodyCarrier (chA j) ⊆
      SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (H.childA j)
        (abs_arcsin_eight_le_gropeShiftBound hα) hρ0 hρ32).1)
    (hchB_body : ∀ j, SmoothModelGrope4D.bodyCarrier (chB j) ⊆
      SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (H.childB j)
        (show |-Real.arcsin (8 * α)| ≤ gropeShiftBound 2 by
          rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hα) hρ0 hρ32).1)
    {Z_cov : Set M}
    (hS'_sub_cov : (H.stage.subStage (hα.trans (gropeShiftBound_le_200 3)) hρ0 hρ32).toThickened.thickening ⊆ Z_cov)
    (hchA_open_disj : ∀ j, Disjoint (SmoothModelGrope4D.openCapsCarrier (chA j))
      (Z_cov ∪ (⋃ l, SmoothModelGrope4D.bodyCarrier (chA l)) ∪ (⋃ l, SmoothModelGrope4D.bodyCarrier (chB l))))
    (hchB_open_disj : ∀ j, Disjoint (SmoothModelGrope4D.openCapsCarrier (chB j))
      (Z_cov ∪ (⋃ l, SmoothModelGrope4D.bodyCarrier (chA l)) ∪ (⋃ l, SmoothModelGrope4D.bodyCarrier (chB l)))) :
    let hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 3)).trans (by norm_num)
    let hα200 : |α| ≤ 1 / 200 := hα.trans (gropeShiftBound_le_200 3)
    ∃ G_pre : SmoothModelGrope4D (b.subDisc hα16 hρ0 hρ32) 2,
      SmoothModelGrope4D.bodyCarrier G_pre ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope H hα hρ0 hρ32).1 ∧
      SmoothModelGrope4D.capsCarrier G_pre =
        (⋃ j, SmoothModelGrope4D.capsCarrier (chA j)) ∪ (⋃ j, SmoothModelGrope4D.capsCarrier (chB j)) ∧
      SmoothModelGrope4D.openCapsCarrier G_pre =
        (⋃ j, SmoothModelGrope4D.openCapsCarrier (chA j)) ∪ (⋃ j, SmoothModelGrope4D.openCapsCarrier (chB j)) ∧
      G_pre.carrier ⊆
        (H.stage.subStage hα200 hρ0 hρ32).toThickened.thickening ∪
          (⋃ j, (chA j).carrier) ∪ (⋃ j, (chB j).carrier) := by
  intro hα16 hα200
  let sub0 := SmoothModelGrope4D.subGrope H hα hρ0 hρ32
  let S' := H.stage.subStage hα200 hρ0 hρ32
  let G_pre : SmoothModelGrope4D (b.subDisc hα16 hρ0 hρ32) 2 :=
    { stage := S'
      childA := chA
      childB := chB
      childA_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ (hchA_body j)).trans (sub0.1.childA_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (chA j)) (S'.toThickened.basisA_subset j))
      childB_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ (hchB_body j)).trans (sub0.1.childB_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (chB j)) (S'.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · exact (sub0.1.child_body_pw hne).mono (hchA_body j₁) (hchA_body j₂)
        · exact (sub0.1.child_body_pw hne).mono (hchA_body j₁) (hchB_body j₂)
        · exact (sub0.1.child_body_pw hne).mono (hchB_body j₁) (hchA_body j₂)
        · exact (sub0.1.child_body_pw hne).mono (hchB_body j₁) (hchB_body j₂)
      child_openCaps_disj_body := by
        have hsub : S'.toThickened.thickening ∪
            (⋃ l, SmoothModelGrope4D.bodyCarrier (chA l)) ∪
            (⋃ l, SmoothModelGrope4D.bodyCarrier (chB l)) ⊆
            Z_cov ∪ (⋃ l, SmoothModelGrope4D.bodyCarrier (chA l)) ∪
            (⋃ l, SmoothModelGrope4D.bodyCarrier (chB l)) :=
          union_subset_union_left _ (union_subset_union_left _ hS'_sub_cov)
        rintro (j | j)
        · exact (hchA_open_disj j).mono_right hsub
        · exact (hchB_open_disj j).mono_right hsub }
  have hBody_sub : SmoothModelGrope4D.bodyCarrier G_pre ⊆
      SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope H hα hρ0 hρ32).1 := by
    rw [u04A2B1_subGrope_bodyCarrier_eq H hα hρ0 hρ32]
    exact union_subset_union (union_subset_union_right _ (iUnion_mono hchA_body)) (iUnion_mono hchB_body)
  refine ⟨G_pre, hBody_sub, rfl, rfl, ?_⟩
  rintro y (hyB | hyC)
  · rcases hyB with (hyS | hyA) | hyB
    · exact Or.inl (Or.inl hyS)
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩))
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩)
  · rcases hyC with hyA | hyB
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩))
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)

private lemma u04A2B1_replace_children_rot_general
    {K : Set M} {b : FramedDiskBoundary M K}
    (H : SmoothModelGrope4D b 3)
    {α ρ : ℝ} (hα : |α| ≤ gropeShiftBound 3) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (chA : ∀ j : Fin H.stage.toThickened.genus,
      SmoothModelGrope4D ((H.stage.toThickened.basisA j).subDisc
        (((abs_arcsin_eight_le_gropeShiftBound hα).trans (gropeShiftBound_le_200 2)).trans (by norm_num)) hρ0 hρ32) 1)
    (chB : ∀ j : Fin H.stage.toThickened.genus,
      SmoothModelGrope4D ((H.stage.toThickened.basisB j).subDisc
        ((((show |-Real.arcsin (8 * α)| ≤ gropeShiftBound 2 by
            rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hα)).trans
          (gropeShiftBound_le_200 2)).trans (by norm_num)) hρ0 hρ32) 1)
    (hchA_body : ∀ j, SmoothModelGrope4D.bodyCarrier (chA j) ⊆
      SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (H.childA j)
        (abs_arcsin_eight_le_gropeShiftBound hα) hρ0 hρ32).1)
    (hchB_body : ∀ j, SmoothModelGrope4D.bodyCarrier (chB j) ⊆
      SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (H.childB j)
        (show |-Real.arcsin (8 * α)| ≤ gropeShiftBound 2 by
          rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hα) hρ0 hρ32).1)
    {Z_cov : Set M}
    (hS'_sub_cov : (H.rotNegPiDivTwo.stage.subStage (hα.trans (gropeShiftBound_le_200 3)) hρ0 hρ32).toThickened.thickening ⊆ Z_cov)
    (hchA_open_disj : ∀ j, Disjoint (SmoothModelGrope4D.openCapsCarrier (chA j))
      (Z_cov ∪ (⋃ l, SmoothModelGrope4D.bodyCarrier (chA l)) ∪ (⋃ l, SmoothModelGrope4D.bodyCarrier (chB l))))
    (hchB_open_disj : ∀ j, Disjoint (SmoothModelGrope4D.openCapsCarrier (chB j))
      (Z_cov ∪ (⋃ l, SmoothModelGrope4D.bodyCarrier (chA l)) ∪ (⋃ l, SmoothModelGrope4D.bodyCarrier (chB l)))) :
    let hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 3)).trans (by norm_num)
    let hα200 : |α| ≤ 1 / 200 := hα.trans (gropeShiftBound_le_200 3)
    ∃ G_sub : SmoothModelGrope4D (b.subDiscRot hα16 hρ0 hρ32) 2,
      SmoothModelGrope4D.bodyCarrier G_sub ⊆
        SmoothModelGrope4D.bodyCarrier (H.subGropeRot hα hρ0 hρ32).1 ∧
      SmoothModelGrope4D.capsCarrier G_sub =
        (⋃ j, SmoothModelGrope4D.capsCarrier (chA j)) ∪ (⋃ j, SmoothModelGrope4D.capsCarrier (chB j)) ∧
      SmoothModelGrope4D.openCapsCarrier G_sub =
        (⋃ j, SmoothModelGrope4D.openCapsCarrier (chA j)) ∪ (⋃ j, SmoothModelGrope4D.openCapsCarrier (chB j)) ∧
      G_sub.carrier ⊆
        (H.rotNegPiDivTwo.stage.subStage hα200 hρ0 hρ32).toThickened.thickening ∪
          (⋃ j, (chA j).carrier) ∪ (⋃ j, (chB j).carrier) := by
  intro hα16 hα200
  obtain ⟨G_pre, hBody_pre, hCaps_pre, hOpen_pre, hCar_pre⟩ :=
    u04A2B1_replace_children_general H.rotNegPiDivTwo hα hρ0 hρ32
      chA chB hchA_body hchB_body hS'_sub_cov hchA_open_disj hchB_open_disj
  let hEqB := b.rotNegPiDivTwo_subDisc_eq_subDiscRot hα16 hρ0 hρ32
  let G_sub : SmoothModelGrope4D (b.subDiscRot hα16 hρ0 hρ32) 2 := hEqB ▸ G_pre
  have hBody_sub : SmoothModelGrope4D.bodyCarrier G_sub ⊆
      SmoothModelGrope4D.bodyCarrier (H.subGropeRot hα hρ0 hρ32).1 := by
    dsimp only [G_sub, SmoothModelGrope4D.subGropeRot]
    rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_bodyCarrier]
    exact hBody_pre
  have hCaps_eq : SmoothModelGrope4D.capsCarrier G_sub =
      (⋃ j, SmoothModelGrope4D.capsCarrier (chA j)) ∪ (⋃ j, SmoothModelGrope4D.capsCarrier (chB j)) := by
    dsimp only [G_sub]; rw [eqRec_smoothModelGrope4D_capsCarrier]; exact hCaps_pre
  have hOpen_eq : SmoothModelGrope4D.openCapsCarrier G_sub =
      (⋃ j, SmoothModelGrope4D.openCapsCarrier (chA j)) ∪ (⋃ j, SmoothModelGrope4D.openCapsCarrier (chB j)) := by
    dsimp only [G_sub]; rw [eqRec_smoothModelGrope4D_openCapsCarrier]; exact hOpen_pre
  have hCar_sub : G_sub.carrier ⊆
      (H.rotNegPiDivTwo.stage.subStage hα200 hρ0 hρ32).toThickened.thickening ∪
        (⋃ j, (chA j).carrier) ∪ (⋃ j, (chB j).carrier) := by
    dsimp only [SmoothModelGrope4D.carrier, G_sub]
    rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_capsCarrier]
    exact hCar_pre
  exact ⟨G_sub, hBody_sub, hCaps_eq, hOpen_eq, hCar_sub⟩

/-- **Uniform `c`-Independent Child Replacement on `shrinkOuterCollar.subGropeRot` (`3 → 2`)**:
Given `G_A : SmoothModelGrope4D b 3` and pre-contracted `c`-independent height-1 children `chA j`, `chB j`
matching the rotated Stage-2 children of `G_A` and avoiding `uniEngShiftedStageCover G_A hα hρ0 hρ32`,
assembles for EVERY `c ∈ (0, 1/32]` a height-2 grope `G_sub : SmoothModelGrope4D (b_cut.subDiscRot ...) 2`
ready to plug straight into `p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory` (`04A2A`)! -/
theorem p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2
    {K : Set M} {b : FramedDiskBoundary M K}
    (G_A : SmoothModelGrope4D b 3)
    {α ρ : ℝ} (hα : |α| ≤ gropeShiftBound 3) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (chA : ∀ j : Fin G_A.stage.toThickened.genus,
      SmoothModelGrope4D ((G_A.stage.toThickened.basisA j).subDisc
        (((abs_arcsin_eight_le_gropeShiftBound hα).trans (gropeShiftBound_le_200 2)).trans (by norm_num)) hρ0 hρ32) 1)
    (chB : ∀ j : Fin G_A.stage.toThickened.genus,
      SmoothModelGrope4D ((G_A.stage.toThickened.basisB j).subDisc
        ((((show |-Real.arcsin (8 * α)| ≤ gropeShiftBound 2 by
            rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hα)).trans
          (gropeShiftBound_le_200 2)).trans (by norm_num)) hρ0 hρ32) 1)
    (hchA_body : ∀ j, SmoothModelGrope4D.bodyCarrier (chA j) ⊆
      SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G_A.childA j)
        (abs_arcsin_eight_le_gropeShiftBound hα) hρ0 hρ32).1)
    (hchB_body : ∀ j, SmoothModelGrope4D.bodyCarrier (chB j) ⊆
      SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (G_A.childB j)
        (show |-Real.arcsin (8 * α)| ≤ gropeShiftBound 2 by
          rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hα) hρ0 hρ32).1)
    (hchA_open_disj : ∀ j, Disjoint (SmoothModelGrope4D.openCapsCarrier (chA j))
      (uniEngShiftedStageCover G_A hα hρ0 hρ32 ∪
        (⋃ l, SmoothModelGrope4D.bodyCarrier (chA l)) ∪
        (⋃ l, SmoothModelGrope4D.bodyCarrier (chB l))))
    (hchB_open_disj : ∀ j, Disjoint (SmoothModelGrope4D.openCapsCarrier (chB j))
      (uniEngShiftedStageCover G_A hα hρ0 hρ32 ∪
        (⋃ l, SmoothModelGrope4D.bodyCarrier (chA l)) ∪
        (⋃ l, SmoothModelGrope4D.bodyCarrier (chB l))))
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    let G_A_cut := (G_A.shrinkOuterCollar hc0 hc).1
    let b_cut := uniEngGropeBdry G_A_cut
    let hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 3)).trans (by norm_num)
    let hα200 : |α| ≤ 1 / 200 := hα.trans (gropeShiftBound_le_200 3)
    ∃ G_sub : SmoothModelGrope4D (b_cut.subDiscRot hα16 hρ0 hρ32) 2,
      SmoothModelGrope4D.bodyCarrier G_sub ⊆
        SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hα hρ0 hρ32).1 ∧
      SmoothModelGrope4D.capsCarrier G_sub =
        (⋃ j, SmoothModelGrope4D.capsCarrier (chA j)) ∪ (⋃ j, SmoothModelGrope4D.capsCarrier (chB j)) ∧
      SmoothModelGrope4D.openCapsCarrier G_sub =
        (⋃ j, SmoothModelGrope4D.openCapsCarrier (chA j)) ∪ (⋃ j, SmoothModelGrope4D.openCapsCarrier (chB j)) ∧
      G_sub.carrier ⊆
        (G_A_cut.rotNegPiDivTwo.stage.subStage hα200 hρ0 hρ32).toThickened.thickening ∪
          (⋃ j, (chA j).carrier) ∪ (⋃ j, (chB j).carrier) :=
  u04A2B1_replace_children_rot_general (G_A.shrinkOuterCollar hc0 hc).1 hα hρ0 hρ32
    chA chB hchA_body hchB_body
    (shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover G_A hα hρ0 hρ32 hc0 hc)
    hchA_open_disj hchB_open_disj

end SubGropeReplace

/-! ## Section 2 — Full-Support `bodyCarrier`-Avoiding Mode-I Lift Spec (`UniEngBodyAvoidFullSpec`) -/

section BodyAvoidFullLift

/-- Strengthens `FPlusPolarLiftCoreSpec` by certifying BOTH:
1. `(G.subGrope α ρ).1.carrier` and `(G.subGropeRot α ρ).1.carrier` avoid `Φ '' fplusTowerBody T`, AND
2. `(G.subGrope α ρ).1.bodyCarrier` and `(G.subGropeRot α ρ).1.bodyCarrier` avoid **FULL** `Φ '' T.support`! -/
def UniEngBodyAvoidFullSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (d : ℕ) (T : Tower) (W U_box : Set complexTwoSpace)
    (Φ : complexTwoSpace → M) : Prop :=
  ∃ η_max : ℝ, 0 < η_max ∧ η_max ≤ 1 / 2 ∧
    ∀ {η : ℝ}, 0 < η → η < η_max →
      ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
        0 < ρ_max ∧
        IsCompact K_body ∧ K_body ⊆ U_box ∧
        ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
          ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW)
            (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
            (_hTW_inj : Function.Injective TW)
            (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
            {sgn : ℝ} (_hsgn : |sgn| = 1),
            (∀ p : attachingRegion,
              b.map p = Φ (T.attachingBoundary.chart
                (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
            ∃ G : SmoothModelGrope4D b d,
              SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
              (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.capsCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.openCapsCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ {α ρ : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ gropeShiftBound d)
                (hρs0 : 0 < ρ) (hρs : ρ ≤ |Real.sin α| / 4),
                have hρ32 : ρ ≤ 1 / 32 :=
                  fplus_rho_le_32 ((hα.trans (gropeShiftBound_le_200 d)).trans (by norm_num)) hρs
                Disjoint (G.subGrope hα hρs0 hρ32).1.carrier (Φ '' fplusTowerBody T) ∧
                Disjoint (G.subGropeRot hα hρs0 hρ32).1.carrier (Φ '' fplusTowerBody T) ∧
                Disjoint (G.subGrope hα hρs0 hρ32).1.bodyCarrier (Φ '' T.support) ∧
                Disjoint (G.subGropeRot hα hρs0 hρ32).1.bodyCarrier (Φ '' T.support))

set_option maxHeartbeats 1200000 in
/-- Base Case `d = 0` for `UniEngBodyAvoidFullSpec` on any admissible `.partiallyCapped` Stage-6 tower. -/
theorem u04A2B1_lift_oaiStage6_framedDisk_bodyAvoidFull
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (hadm : (Tower.attach r₆ h₆).Admissible)
    (d_cap : ambientSelfMap)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hT_W : (Tower.attach r₆ h₆).support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    (hd : FramedDisk d_cap U_box)
    (hgerm : SameBoundaryGerm d_cap r₆.surface.attachingBoundary.chart) :
    UniEngBodyAvoidFullSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ := by
  classical
  let g := r₆.surface.attachingBoundary
  have hg_W : g.support ⊆ W :=
    (r₆.surface.attachingBoundary_subset_image.trans (subset_union_left.trans (Tower.stage h₆))).trans hT_W
  obtain ⟨e_g, hg_src, _, hg_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hV_o : IsOpen (e_g.source ∩ g.chart ⁻¹' W) :=
    (hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source hWo
  have hV_sub : attachingCircle ⊆ e_g.source ∩ g.chart ⁻¹' W :=
    fun w hw => ⟨hg_src hw, hg_W ⟨w, hw, rfl⟩⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV_o hV_sub
  obtain ⟨K_in, hKin_cpt, hKin_int, hKin_split⟩ :=
    fplus_towerSupport_split hadm (show 0 < min (ε₀ / 4) (1 / 2) by positivity)
  have hKin_disj_g : Disjoint K_in g.support :=
    Set.disjoint_left.mpr fun x hx hxg => (hKin_int hx).2 hxg
  have hV1_o : IsOpen (e_g.source ∩ g.chart ⁻¹' (W ∩ K_inᶜ)) :=
    (hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source (hWo.inter hKin_cpt.isClosed.isOpen_compl)
  have hV1_sub : attachingCircle ⊆ e_g.source ∩ g.chart ⁻¹' (W ∩ K_inᶜ) := fun w hw =>
    ⟨hg_src hw, hg_W ⟨w, hw, rfl⟩, fun hK => Set.disjoint_left.mp hKin_disj_g hK ⟨w, hw, rfl⟩⟩
  obtain ⟨ε₁_raw, hε₁r_pos, hε₁r_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV1_o hV1_sub
  let ε₁ : ℝ := min ε₀ ε₁_raw
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos hε₁r_pos
  have hε₁_thick : Metric.thickening ε₁ attachingCircle ⊆ e_g.source ∩ g.chart ⁻¹' (W ∩ K_inᶜ) :=
    (Metric.thickening_mono (min_le_right _ _) _).trans hε₁r_thick
  refine ⟨min (1 / 2) (2 * ε₁), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun {η} hη0 hη_lt => ?_⟩
  have hη1 : η < 1 / 2 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_eps : η < 2 * ε₁ := lt_of_lt_of_le hη_lt (min_le_right _ _)
  obtain ⟨K_cap, ρ_cap, hKcap_cpt, hKcap_sub, hρc_pos, hCap⟩ :=
    p1bStep3_framedDisk_to_smoothCap g d_cap hWo hΦ_cd hΦ_bij hΦ_inj hW_K
      hUbox_o hUbox_W hg_W hUbox_disj_bdy hd hgerm hη0 hη1
  refine ⟨min ρ_cap (min (ε₁ / 8) (1 / 8)), K_cap,
    lt_min hρc_pos (lt_min (by positivity) (by norm_num)), hKcap_cpt, hKcap_sub,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_c : ρ_base < ρ_cap := lt_of_lt_of_le hρ_lt (min_le_left _ _)
  have hρ_e : ρ_base < ε₁ / 8 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨C, hCrng, hCzone⟩ :=
    hCap ρ_base hρ0 hρ_c hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  have hcol_avoid_supp : ∀ q : StandardHandle, 1 - η / 8 ≤ ‖(q.1 : Euc2)‖ → q.2.1 ≠ 0 →
      Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q)))) ∉
        Φ '' (Tower.attach r₆ h₆).support := by
    intro q hge hq_ne ⟨x, hx_supp, hEq⟩
    set ztw := TW (handleToEuc4 q)
    set pc := p1bStep3_polarCollarMap η ρ_base sgn ztw
    have hv_eq : (euc4ToEuc2Prod ztw).2 = q.2.1 := by
      dsimp [ztw]; rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hv_le : ‖(euc4ToEuc2Prod ztw).2‖ ≤ 1 := by rw [hv_eq]; exact mem_closedBall_zero_iff.mp q.2.2
    have hpc2_ne : pc.2 ≠ 0 := fplus_polarCollarMap_snd_ne_zero hρ0 hsgn hv_le (hv_eq ▸ hq_ne)
    have hpc2_le : ‖pc.2‖ ≤ 2 * ρ_base := fplus_polarCollarMap_snd_norm_le hρ0 hsgn hv_le
    set ut := (euc4ToEuc2Prod ztw).1
    have hut_lo : 1 - η / 8 ≤ ‖ut‖ := by
      dsimp [ut, ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hge
    have hut_le : ‖ut‖ ≤ 1 := by
      dsimp [ut, ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact mem_closedBall_zero_iff.mp q.1.2
    have hgt : 1 - η / 2 < ‖ut‖ := by linarith
    have hpc1_eq : pc.1 = ((‖ut‖ - ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8)) / ‖ut‖) •
        euc2ToComplex_A9 ut := by
      change (p1bStep3_polarCollarMap η ρ_base sgn ztw).1 = _
      rw [p1bStep3_polarCollarMap_eq_outer hgt]
      simp [p1bStep3_radNorm2D, p1bStep3_collarChi_one hη0 hut_lo, ut]
    have hcos_pos : 0 ≤ Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod ztw).2 1 / 8)
      have hv1 : |(euc4ToEuc2Prod ztw).2 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod ztw).2 (1 : Fin 2)).trans hv_le
      have h2 : ((euc4ToEuc2Prod ztw).2 1) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod ztw).2 1)]
      nlinarith
    have hcos_le : Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) ≤ 1 := Real.cos_le_one _
    let udir : ℂ := (‖ut‖⁻¹ : ℝ) • euc2ToComplex_A9 ut
    have hudir1 : ‖udir‖ = 1 := by
      dsimp only [udir]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        LinearIsometryEquiv.norm_map, inv_mul_cancel₀ (by linarith)]
    have hpc_th : pc ∈ Metric.thickening ε₁ attachingCircle := by
      refine Metric.mem_thickening_iff.mpr ⟨(udir, 0), attachingCircle_iff.mpr ⟨hudir1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, hpc1_eq]
        have hsub : ((‖ut‖ - ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8)) / ‖ut‖) • euc2ToComplex_A9 ut -
            udir = ((‖ut‖ - ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) - 1) / ‖ut‖) • euc2ToComplex_A9 ut := by
          dsimp only [udir]; rw [← sub_smul]; congr 1; ring
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < ‖ut‖),
          LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖ut‖ ≠ 0),
          abs_of_nonpos (by nlinarith)]
        nlinarith
      · rw [dist_zero_right]; linarith
    have hpc_src := hε₁_thick hpc_th
    have hx_eq : x = g.chart pc := hΦ_inj (hT_W hx_supp) hpc_src.2.1 hEq
    rcases hKin_split x hx_supp with hxK | ⟨zc, hlo, hhi, hxeq⟩
    · exact hpc_src.2.2 (hx_eq ▸ hxK)
    · have hzc_pos : 0 < ‖zc‖ := by linarith [min_le_right (ε₀ / 4) (1 / 2)]
      let zdir : ℂ := (‖zc‖⁻¹ : ℝ) • zc
      have hzdir1 : ‖zdir‖ = 1 := by
        dsimp only [zdir]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzc_pos.le), inv_mul_cancel₀ hzc_pos.ne']
      have hzc_th : (zc, (0 : ℂ)) ∈ Metric.thickening ε₀ attachingCircle := by
        refine Metric.mem_thickening_iff.mpr ⟨(zdir, 0), attachingCircle_iff.mpr ⟨hzdir1, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : zc - zdir = ((1 - ‖zc‖⁻¹ : ℝ) : ℂ) * zc := by
          dsimp only [zdir]; rw [Complex.real_smul]; push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr (one_le_inv₀ hzc_pos |>.mpr hhi)),
          neg_sub, sub_mul, inv_mul_cancel₀ hzc_pos.ne', one_mul]
        linarith [min_le_left (ε₀ / 4) (1 / 2)]
      have hzc_src := hε₀_thick hzc_th
      have hpair := e_g.injOn hzc_src.1 hpc_src.1
        (by rw [congrFun hg_eq, congrFun hg_eq]; exact hxeq.symm.trans hx_eq)
      exact hpc2_ne (congrArg Prod.snd hpair).symm
  have hq_avoid_g : ∀ q : StandardHandle, q.2.1 ≠ 0 → C.disc.framing q ∉ Φ '' g.support := by
    intro q hq_ne hmem
    have hmem_supp : C.disc.framing q ∈ Φ '' (Tower.attach r₆ h₆).support :=
      image_mono (r₆.surface.attachingBoundary_subset_image.trans (subset_union_left.trans (Tower.stage h₆))) hmem
    by_cases hlt : ‖(q.1 : Euc2)‖ < 1
    · rcases hCzone q hlt with ⟨x, hx, hEq⟩ | ⟨hge, hEq⟩
      · rcases hmem with ⟨y, hy, hxy⟩
        have he := hΦ_inj (hg_W hy) (hUbox_W (hKcap_sub hx)) (hxy.trans hEq.symm)
        exact Set.disjoint_left.mp hUbox_disj_bdy (hKcap_sub hx) (he ▸ hy)
      · rw [hEq] at hmem_supp; exact hcol_avoid_supp q hge hq_ne hmem_supp
    · have h1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hlt)
      have hb : C.disc.framing q = b.map ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩ :=
        C.disc.agrees_boundary ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩
      rw [hb, hb_eq ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩] at hmem_supp
      exact hcol_avoid_supp q (by linarith) hq_ne hmem_supp
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; rw [← C.disc.agrees_boundary p]; exact hCrng ⟨p.1, rfl⟩
  · rintro _ ⟨p, rfl⟩; exact Or.inr ⟨p.1, by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith, hb_eq p⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · rcases hCzone p hlt with hK | ⟨hge, hEq⟩
      · exact Or.inl hK
      · exact Or.inr ⟨p, hge, hEq⟩
    · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      exact Or.inr ⟨p, by linarith, (C.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩).trans (hb_eq _)⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    rcases hCzone p hlt with hK | ⟨hge, hEq⟩
    · exact Or.inl hK
    · exact Or.inr ⟨p, hge, hlt, hEq⟩
  · intro α ρ hα0 hα hρs0 hρs
    have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
    have hcarrier_sub : ∀ {b' : FramedDiskBoundary M K} (D : SmoothCap4D b'),
        SmoothModelGrope4D.carrier (h := 0) D = Set.range D.disc.framing := fun D => by
      change Set.range _ ∪ Set.range D.disc.framing = Set.range D.disc.framing
      exact union_eq_right.mpr (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, D.disc.agrees_boundary p⟩)
    have hv_sub : ∀ p : StandardHandle,
        ∃ v' : ClosedD2, v'.1 ≠ 0 ∧ (C.subCap hα16 hρs0 hρ32).disc.framing p = C.disc.framing (p.1, v') := by
      intro p
      let v' : ClosedD2 := ⟨WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1],
        mem_closedBall_zero_iff.mpr (by
          have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
            (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
          rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this)⟩
      have hv'_ne : v'.1 ≠ 0 := fun h0 =>
        fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
          (by simpa [v'] using congrFun (congrArg (fun w : Euc 2 => (w : Fin 2 → ℝ)) h0) 1)
      refine ⟨v', hv'_ne, ?_⟩
      rw [← (C.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C.disc.extMap_eq (p.1, v')]; rfl
    have hv_rot : ∀ p : StandardHandle,
        ∃ v2 : ClosedD2, v2.1 ≠ 0 ∧
          (C.rotNegPiDivTwo.subCap hα16 hρs0 hρ32).disc.framing p = C.disc.framing (p.1, v2) := by
      intro p
      let v1 : Euc 2 := WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1]
      have hv1_le : ‖v1‖ ≤ 1 := by
        have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
          (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
        rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this
      have hv1_ne : v1 ≠ 0 := fun h0 =>
        fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
          (by simpa [v1] using congrFun (congrArg (fun w : Euc 2 => (w : Fin 2 → ℝ)) h0) 1)
      let zc := collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v1))
      have hnv2 : ‖(euc4ToEuc2Prod zc).2‖ = ‖v1‖ := by
        simp only [zc, collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
      let v2 : ClosedD2 := ⟨(euc4ToEuc2Prod zc).2, mem_closedBall_zero_iff.mpr (hnv2.symm ▸ hv1_le)⟩
      have hv2_ne : v2.1 ≠ 0 := norm_pos_iff.mp (hnv2 ▸ norm_pos_iff.mpr hv1_ne)
      refine ⟨v2, hv2_ne, ?_⟩
      rw [← (C.rotNegPiDivTwo.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C.disc.extMap_eq (p.1, v2)]
      apply congrArg C.disc.extMap
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v2, zc, collarRotMap, v1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Disjoint (SmoothModelGrope4D.carrier (h := 0) (C.subCap hα16 hρs0 hρ32)) _
      rw [hcarrier_sub, Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      obtain ⟨v', hv'_ne, heq⟩ := hv_sub p; rw [heq]; exact hq_avoid_g (p.1, v') hv'_ne
    · unfold SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.carrier
      dsimp only
      rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_capsCarrier]
      change Disjoint (SmoothModelGrope4D.carrier (h := 0) (C.rotNegPiDivTwo.subCap hα16 hρs0 hρ32)) _
      rw [hcarrier_sub, Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      obtain ⟨v2, hv2_ne, heq⟩ := hv_rot p; rw [heq]; exact hq_avoid_g (p.1, v2) hv2_ne
    · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      have h1 : (b.subDisc hα16 hρs0 hρ32).map p = (C.subCap hα16 hρs0 hρ32).disc.framing p.1 :=
        ((C.subCap hα16 hρs0 hρ32).disc.agrees_boundary p).symm
      obtain ⟨v', hv'_ne, heq⟩ := hv_sub p.1
      rw [h1, heq, C.disc.agrees_boundary ⟨(p.1.1, v'), p.2⟩, hb_eq]
      exact hcol_avoid_supp (p.1.1, v') (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith) hv'_ne
    · unfold SmoothModelGrope4D.subGropeRot
      dsimp only
      rw [eqRec_smoothModelGrope4D_bodyCarrier]
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      have h1 : (b.rotNegPiDivTwo.subDisc hα16 hρs0 hρ32).map p =
          (C.rotNegPiDivTwo.subCap hα16 hρs0 hρ32).disc.framing p.1 :=
        ((C.rotNegPiDivTwo.subCap hα16 hρs0 hρ32).disc.agrees_boundary p).symm
      obtain ⟨v2, hv2_ne, heq⟩ := hv_rot p.1
      rw [h1, heq, C.disc.agrees_boundary ⟨(p.1.1, v2), p.2⟩, hb_eq]
      exact hcol_avoid_supp (p.1.1, v2) (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith) hv2_ne

set_option maxHeartbeats 2800000 in
/-- Inductive Step `d → d + 1` for `UniEngBodyAvoidFullSpec` (upgrading `FPlus_01B` by using
`fplus_towerSupport_split` on every child `h o`). -/
theorem u04A2B1_lift_oaiTower_step_bodyAvoidFull
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {d : ℕ}
    (r : TowerStage .uncapped) (h : r.Outlet → Tower)
    (hne : r.surface.sites.sites.Nonempty)
    (hadm : (Tower.attach r h).Admissible)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hT_W : (Tower.attach r h).support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : (Tower.attach r h).interiorSupport ⊆ U_box)
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      UniEngBodyAvoidFullSpec (K := K) d (h o) W U_c Φ) :
    UniEngBodyAvoidFullSpec (K := K) (d + 1) (Tower.attach r h) W U_box Φ := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  have hr_supp_eq : r.support = r.surface.image := by
    ext x; constructor
    · rintro (h1 | ⟨hEq, _⟩); exact h1; cases hEq
    · exact Or.inl
  obtain ⟨U_c, ρ_side, hρside_pos, hUc_o, hUc_sub, hUc_int, hUc_disj, hUc_pw, hUc_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj o').mono_right ((hadm.entry o').framedCircle_image_eq ▸
      ((r.tips o').trans r.nostrict))
  have hUc_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (U_c o₁) (h o₂).support := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (h o₂).attachingBoundary.support
    · exact Set.disjoint_left.mp (hUc_disj o₁) hx1
        (((hadm.entry o₂).framedCircle_image_eq ▸ (r.tips o₂).trans r.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc_pw hne') hx1 (hUc_int o₂ ⟨hx2, hb⟩)
  choose η_max_c hηc_pos _ hLift_c using fun o : r.Outlet =>
    hChild o (U_c o) (hUc_o o) (hUc_sub o) (hUc_int o) (hUc_disj_bdy o)
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r.surface.sites
  obtain ⟨e_r, U_surf, _, _, ρ_tube0, _, _, he_eq, _, hsurf_sub, hρt0_pos, htube_sub0, _⟩ :=
    p1bStep3_oai_stage_openTube r.surface hWo hr_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    fplus_towerSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube0 / 2))
  choose ρ_sep_ho hρsho_pos hSep_ho using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKho_cpt o)
      ((hUc_disj o).mono ((hKho_int o).trans (hUc_int o)) subset_union_left)
  refine ⟨η₀, hη₀_pos, hη₀_half.le, fun {η} hη0 hη_lt => ?_⟩
  have hη1 : η < 1 / 2 := lt_trans hη_lt hη₀_half
  have hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
    fun p hp => by linarith [hη₀_sites p hp]
  obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface r.surface hne hWo hΦ_cd hΦ_bij hΦ_inj hr_W hW_K
      hη0 hη1 hη_sites
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.surface.chart ''
    ((r.surface.sites.planeInclusion '' (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  have hKs0_sub_U : K_s0 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩))
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  let S_η : Finset ℝ :=
    insert (1 / 4 : ℝ) (insert (ρ_tube / 2) (insert (ρ_tube0 / 2) (insert (4 * ρ_Os)
      (insert (4 * ρ_side)
        ((Finset.univ.image fun o : r.Outlet => η_max_c o / 2) ∪
         (Finset.univ.image fun o : r.Outlet => δ_germ o / 2))))))
  let η_c : ℝ := S_η.min' (Finset.insert_nonempty _ _)
  have hηc0 : 0 < η_c := by
    dsimp only [η_c]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
    · norm_num
    · positivity
    · positivity
    · positivity
    · positivity
    · linarith [hηc_pos o]
    · linarith [hδg_pos o]
  have hηc_4 : η_c ≤ 1 / 4 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_tube : η_c ≤ ρ_tube / 2 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_tube0 : η_c ≤ ρ_tube0 / 2 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_Os : η_c ≤ 4 * ρ_Os := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_side : η_c ≤ 4 * ρ_side := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := fun o => by
    have h1 : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩))))))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := fun o => by
    have h1 : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩))))))
    linarith [hδg_pos o]
  choose ρ_c K_c hρc_pos hKc_cpt hKc_sub hGc using fun o : r.Outlet => hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert (ρ_tube0 / 2) (insert ρ_Os (insert ρ_side (insert (4 * (1 - η_c / 8))
        ((Finset.univ.image fun o : r.Outlet => 8 * ρ_c o) ∪
         (Finset.univ.image fun o : r.Outlet => 8 * δ_germ o) ∪
         (Finset.univ.image ρ_sep_b) ∪
         (Finset.univ.image ρ_sep_ho))))))))))
  let ρ_max : ℝ := R_all.min' (Finset.insert_nonempty _ _)
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        ((⟨o, rfl⟩ | ⟨o, rfl⟩) | ⟨o, rfl⟩) | ⟨o, rfl⟩
    · exact hρsurf_pos
    · positivity
    · positivity
    · exact hδpt_pos
    · positivity
    · positivity
    · exact hρOs_pos
    · exact hρside_pos
    · linarith
    · linarith [hρc_pos o]
    · linarith [hδg_pos o]
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, hρmax_pos,
    hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt),
    union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o)),
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_eta : ρ_base < η / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube0 : ρ_base < ρ_tube0 / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_c_lt : ∀ o, ρ_base < 8 * ρ_c o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inl ⟨o, rfl⟩)))))))))))))
  have hρ_g_lt : ∀ o, ρ_base < 8 * δ_germ o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inr ⟨o, rfl⟩)))))))))))))
  have hρ_sb_lt : ∀ o, ρ_base < ρ_sep_b o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inr ⟨o, rfl⟩))))))))))))
  have hρ_sho_lt : ∀ o, ρ_base < ρ_sep_ho o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨o, rfl⟩)))))))))))
  obtain ⟨e, S, hG, hS_W, hS_tube, hS_twoZone, _, hS_torNorm, hS_basis, hS_torus, _, hS_base⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor, ρ_tor]
    have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
    linarith
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  let outOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → r.Outlet :=
    Sum.elim (fun j => ⟨(e (j.cast hG), .first), Or.inl rfl⟩)
      (fun j => ⟨(e (j.cast hG), .second), Or.inl rfl⟩)
  let sgnOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → ℝ :=
    Sum.elim (fun _ => sgn) (fun _ => -sgn)
  let bdyOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → FramedDiskBoundary M K :=
    Sum.elim S.toThickened.basisA S.toThickened.basisB
  have houtOf_inj : Function.Injective outOf := by
    rintro (j₁ | j₁) (j₂ | j₂) hEq
    · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
  have hsgnOf : ∀ x, |sgnOf x| = 1 := by rintro (j | j) <;> simp [sgnOf, hsgn]
  have hOutChart_eq : ∀ o : r.Outlet,
      (r.outletCircle o).chart = r.surface.chart ∘ r.surface.sites.outletChart o.1.1.1 o.1.2 1 := fun o => by
    rw [TowerStage.outletCircle, r.surface.outgoingBoundary_eq, r.freeFactorUntwisted o.1 o.2]
  have hb_match : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : attachingRegion),
      (bdyOf x).map p = Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p.1)))) := by
    rintro (j | j) p
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).1
      rw [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h1
      have hg := hδg_eq (outOf (Sum.inl j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inl j))])
        hsgn hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      simp only [bdyOf, sgnOf, Sum.elim_inl]
      rw [h1, hg, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).2
      rw [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h1
      have hg := hδg_eq (outOf (Sum.inr j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inr j))])
        (by rwa [abs_neg]) hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      simp only [bdyOf, sgnOf, Sum.elim_inr]
      rw [h1, hg, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
  choose G_x hGx_W hGx_body hGx_caps hGx_open hGx_avoid using fun x =>
    hGc (outOf x) ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_c_lt (outOf x)])
      hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (hsgnOf x) (hb_match x)
  have hCol_props : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : StandardHandle),
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := outOf x
      let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (h o).attachingBoundary.chart w_pol = r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_Os ∧
      ‖w‖ < ρ_tube ∧ ‖w‖ < ρ_tube0 ∧
      (o.1.2 = .first → 0 < w.re) ∧ (o.1.2 = .second → w.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖w‖) := by
    intro x p hge o w_pol t w
    set u_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1
    set v_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2
    have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_le : ‖u_t‖ ≤ 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hv0 : |v_t 0| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 0).trans hp2_le]
    have hv1 : |v_t 1| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 1).trans hp2_le]
    have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
    have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (euc2ProdToEuc4 (u_t, v_t)) := by
      simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (hsgnOf x)
      hρtor_rad hu_lo hu_le hv0 hv1 o.1.2
    have hwnorm : ‖w‖ ≤ η_c / 8 + ρ_base / 4 := by
      dsimp only [w]; rw [hw_eq]; have h1 := hout.2.2.1; dsimp only [ρ_tor] at h1; linarith
    have hgerm_eq : (h o).attachingBoundary.chart w_pol =
        r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) := by
      rw [hδg_eq o hηc0 (hηc_germ o) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt o])
        (hsgnOf x) hTWn_norm hTWn_snd p hge, hOutChart_eq o]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    refine ⟨hgerm_eq, ?_, by linarith, by linarith, by linarith, by linarith,
      by dsimp [w]; rw [hw_eq]; exact hout.1, by dsimp [w]; rw [hw_eq]; exact hout.2.1, fun hlt => ?_⟩
    · dsimp only [t]; rw [hw_eq]
      exact hδpt o.1.2 _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
    · dsimp only [w]; rw [hw_eq]
      exact p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (hsgnOf x)
        hρtor_rad hu_lo (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt) hv1 o.1.2
  have hCol_in_Osurf : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      (h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))) ∈ O_surf := by
    intro x p hge
    obtain ⟨heq, ht, _, hOs, _, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact hρOs_sub ⟨_, ⟨Or.inr (mem_iUnion₂.mpr ⟨(outOf x).1.1.1, (outOf x).1.1.2, _, ht, rfl⟩),
      mem_closedBall_zero_iff.mpr hOs⟩, rfl⟩
  have hCol_pw_disj : ∀ x₁ x₂ (p₁ p₂ : StandardHandle), x₁ ≠ x₂ →
      1 - η_c / 8 ≤ ‖(p₁.1 : Euc2)‖ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₁)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₁) (TW_n (handleToEuc4 p₁)))) ≠
        Φ ((h (outOf x₂)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) := by
    intro x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
    obtain ⟨heq₁, ht₁, _, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol_props x₁ p₁ hge₁
    obtain ⟨heq₂, ht₂, _, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    have h1 := hΦ_inj (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₁ p₁ hge₁))))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    rw [heq₁, heq₂] at h1
    have h1_src : (r.surface.sites.torusInclusion (outOf x₁).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₁).1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩).1
    have h2_src : (r.surface.sites.torusInclusion (outOf x₂).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₂).1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩).1
    have h2 := e_r.injOn h1_src h2_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h3 := r.surface.sites.torusInclusion_eq (outOf x₁).1.1.2 (outOf x₂).1.1.2
      (puncturedTorus_subset_chart ht₁) (puncturedTorus_subset_chart ht₂) (congrArg Prod.fst h2)
    have hf_ne : (outOf x₁).1.2 ≠ (outOf x₂).1.2 := fun hf =>
      hne' (houtOf_inj (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf)))
    cases hf1 : (outOf x₁).1.2 <;> cases hf2 : (outOf x₂).1.2
    · exact hf_ne (hf1.trans hf2.symm)
    · linarith [hpos₁ hf1, hneg₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · linarith [hneg₁ hf1, hpos₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · exact hf_ne (hf1.trans hf2.symm)
  have hKc_disj_col : ∀ o₁ x₂ (p₂ : StandardHandle), o₁ ≠ outOf x₂ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₂)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) ∉ Φ '' U_c o₁ := by
    intro o₁ x₂ p₂ hne' hge₂ ⟨y, hy, hEq⟩
    have h1 := hΦ_inj (hUbox_W (hUc_sub _ hy))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    obtain ⟨heq₂, ht₂, hside₂, _, _, _, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    rw [heq₂] at h1
    exact hUc_side o₁ (outOf x₂) hne' _ _ ht₂ hside₂ hpos₂ hneg₂ (h1 ▸ hy)
  have hChild_inter_stage : ∀ x,
      SmoothModelGrope4D.bodyCarrier (G_x x) ∩ S.toThickened.thickening = Set.range (bdyOf x).map := by
    intro x
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_x x))
      (by rcases x with j | j; exact S.toThickened.basisA_subset j; exact S.toThickened.basisB_subset j))
    rintro y ⟨hy_b, hy_S⟩
    rcases hGx_body x _ hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, htube, _, _, _, hexit⟩ := hCol_props x p hge
        rw [heq] at hy_S
        have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
          (by rcases x with j | j <;> exact hy_S) htube
        have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, by simpa [TW_n] using hb_match x ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hChild_pw : Pairwise (fun x₁ x₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_x x₁)) (SmoothModelGrope4D.bodyCarrier (G_x x₂))) := by
    intro x₁ x₂ hne'; rw [Set.disjoint_left]; intro y hy₁ hy₂
    rcases hGx_body x₁ _ hy₁ with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hGx_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact Set.disjoint_left.mp (hUc_pw fun h => hne' (houtOf_inj h)) (hKc_sub _ hz₁)
          ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
      · exact hKc_disj_col (outOf x₁) x₂ p₂ (fun h => hne' (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
    · rcases hGx_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact hKc_disj_col (outOf x₂) x₁ p₁ (fun h => hne'.symm (houtOf_inj h)) hge₁ ⟨z₂, hKc_sub _ hz₂, hEq⟩
      · exact hCol_pw_disj x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
  have hChild_open_disj_S : ∀ x,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_x x)) S.toThickened.thickening := by
    intro x; rw [Set.disjoint_left]; intro y hy_o hy_S
    rcases hGx_open x _ hy_o with ⟨z, hz, rfl⟩ | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · obtain ⟨heq, ht, _, _, htube, _, _, _, hexit⟩ := hCol_props x p hge
      rw [heq] at hy_S
      have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
        (by rcases x with j | j <;> exact hy_S) htube
      have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
  have hChild_open_disj_one : ∀ x y_idx,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_x x)) (SmoothModelGrope4D.bodyCarrier (G_x y_idx)) := by
    intro x y_idx
    by_cases hxy : x = y_idx
    · rw [hxy]; exact p1bStep3_grope_openCaps_disj_body (G_x y_idx)
    · rw [Set.disjoint_left]; intro y hy_o hy_b
      rcases hGx_open x _ hy_o with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
            ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact hKc_disj_col (outOf y_idx) x p₁ (fun h => Ne.symm hxy (houtOf_inj h)) hge₁ ⟨z₂, hKc_sub _ hz₂, hEq⟩
        · exact hCol_pw_disj x y_idx p₁ p₂ hxy hge₁ hge₂ hEq
  let G : SmoothModelGrope4D b (d + 1) :=
    { stage := S
      childA := fun j => G_x (Sum.inl j)
      childB := fun j => G_x (Sum.inr j)
      childA_inter_stage := fun j => hChild_inter_stage (Sum.inl j)
      childB_inter_stage := fun j => hChild_inter_stage (Sum.inr j)
      child_body_pw := by rintro (j₁ | j₁) (j₂ | j₂) hne <;> exact hChild_pw hne
      child_openCaps_disj_body := by
        rintro (j | j) <;>
        exact Disjoint.union_right (Disjoint.union_right (hChild_open_disj_S _)
          (disjoint_iUnion_right.mpr fun k => hChild_open_disj_one _ (Sum.inl k)))
          (disjoint_iUnion_right.mpr fun k => hChild_open_disj_one _ (Sum.inr k)) }
  have hS_zone_K : ∀ y ∈ S.toThickened.thickening, y ∈ Φ '' K_body ∨
      ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ (r.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))) := by
    intro y hy
    rcases hS_twoZone y hy with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | hcol
    · refine Or.inl ⟨_, Or.inl (subset_closure (hρOs_sub ⟨(s, w), ⟨hs, ?_⟩, rfl⟩)), rfl⟩
      exact closedBall_subset_closedBall (by linarith) hw
    · exact Or.inr hcol
  have hGx_in_K : ∀ x y, (y ∈ Φ '' K_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      y ∈ Φ '' K_body := by
    rintro x y (⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩)
    · exact ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf x, hz⟩), rfl⟩
    · exact ⟨_, Or.inl (subset_closure (hCol_in_Osurf x p hge)), rfl⟩
  have hCol_avoid_r : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Φ '' r.surface.image := by
    intro x p hge ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    obtain ⟨heq, ht, _, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
    have h1 := hΦ_inj (hr_W ⟨s, hs, rfl⟩) (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x p hge)))) hEq
    rw [heq] at h1
    have hs_src : (s, (0 : ℂ)) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hρt0_pos)⟩).1
    have ht_src : (r.surface.sites.torusInclusion (outOf x).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).1
    have h2 := e_r.injOn hs_src ht_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have hre := congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2
    cases hf : (outOf x).1.2
    · linarith [hpos hf, Complex.zero_re]
    · linarith [hneg hf, Complex.zero_re]
  have hCol_avoid_sib_supp : ∀ x (o' : r.Outlet) (p : StandardHandle), outOf x ≠ o' →
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Φ '' (h o').support := by
    intro x o' p hne' hge ⟨z_b, hzb, hEq⟩
    rcases hKho_split o' z_b hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
    · exact hKc_disj_col o' x p hne'.symm hge ⟨z_b, hUc_int o' (hKho_int o' hzK), hEq⟩
    · have hg0 : (h o').attachingBoundary.chart (zc, 0) =
          r.surface.chart (r.surface.sites.outletChart o'.1.1.1 o'.1.2 1 (zc, 0)) := by
        rw [hδz_eq o' zc (by linarith [min_le_left (δ_z o') (ρ_tube0 / 2)]) hhi, hOutChart_eq o']; rfl
      rw [hg0, fplus_outletChart_zero_eq] at hEq
      obtain ⟨heq, ht, _, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
      have hpt := axes_subset_puncturedTorus (coordinateCircle_axes o'.1.2 (radialDirection zc))
      have hwn : ‖toComplex (o'.1.2.signedDistance (1 - ‖zc‖)) 0‖ < ρ_tube0 := by
        rw [fplus_signedDistance_norm hhi]; linarith [min_le_right (δ_z o') (ρ_tube0 / 2)]
      have ho_src : (r.surface.sites.torusInclusion o'.1.1.1 (o'.1.2.coordinateCircle (radialDirection zc)),
          toComplex (o'.1.2.signedDistance (1 - ‖zc‖)) 0) ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
        htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface o'.1.1.2 _ hpt), mem_ball_zero_iff.mpr hwn⟩
      have h1 := hΦ_inj ho_src.2 (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x p hge)))) hEq
      rw [heq] at h1
      have ht_src : (r.surface.sites.torusInclusion (outOf x).1.1.1 _, _) ∈ e_r.source :=
        (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).1
      have h2 := e_r.injOn ho_src.1 ht_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      have h3 := r.surface.sites.torusInclusion_eq o'.1.1.2 (outOf x).1.1.2
        (puncturedTorus_subset_chart hpt) (puncturedTorus_subset_chart ht) (congrArg Prod.fst h2)
      have hf_ne : o'.1.2 ≠ (outOf x).1.2 := fun hf =>
        hne'.symm (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf))
      have hre := congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2
      cases hfo : o'.1.2 <;> cases hfx : (outOf x).1.2
      · exact hf_ne (hfo.trans hfx.symm)
      · have hge0 : 0 ≤ (toComplex (TorusFactor.first.signedDistance (1 - ‖zc‖)) 0).re := by
          simp [TorusFactor.signedDistance, toComplex]; linarith
        rw [hfo] at hre; linarith [hneg hfx]
      · have hle0 : (toComplex (TorusFactor.second.signedDistance (1 - ‖zc‖)) 0).re ≤ 0 := by
          simp [TorusFactor.signedDistance, toComplex]; linarith
        rw [hfo] at hre; linarith [hpos hfx]
      · exact hf_ne (hfo.trans hfx.symm)
  have hGx_avoid_other_supp : ∀ x, Disjoint (SmoothModelGrope4D.carrier (G_x x)) (Φ '' r.support) ∧
      ∀ o', outOf x ≠ o' → Disjoint (SmoothModelGrope4D.carrier (G_x x)) (Φ '' (h o').support) := by
    intro x
    have hmem_case : ∀ y ∈ SmoothModelGrope4D.carrier (G_x x),
        y ∈ Φ '' K_c (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro y (hb | hc); exact hGx_body x y hb; exact hGx_caps x y hc
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact hCol_avoid_sib_supp x o' p hne' hge ho'
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_caps _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_caps _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      refine Or.inl (hGx_in_K (Sum.inl j) y ?_)
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      refine Or.inl (hGx_in_K (Sum.inr j) y ?_)
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
  · intro α ρ hα0 hα hρs0 hρs
    have hα200 : |α| ≤ 1 / 200 := hα.trans (gropeShiftBound_le_200 (d + 1))
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 (hα200.trans (by norm_num)) hρs
    obtain ⟨hαA0, hαA, hρA⟩ := fplus_arcsin_eight_shift hα0 hα hρs
    have hαB0 : 0 < |-Real.arcsin (8 * α)| := by rwa [abs_neg]
    have hαB : |-Real.arcsin (8 * α)| ≤ gropeShiftBound d := by rwa [abs_neg]
    have hρB : ρ ≤ |Real.sin (-Real.arcsin (8 * α))| / 4 := by rwa [Real.sin_neg, abs_neg]
    have hst := fplus_oaiStage_subStage_avoid r.surface hΦ_inj he_eq hsurf_sub htube_sub0
      hη0 hη1 hρ0 hsgn (by linarith) hρ_eta hTW_norm hTW_snd hTW_id hη_sites hlam1 e S hG
      hS_torus hS_base hα0 hα200 hρs0 hρs
    have hS_disj_Kho : ∀ o, Disjoint S.toThickened.thickening (Φ '' K_ho o) := by
      intro o; rw [Set.disjoint_left]; rintro y hyS ⟨z, hz, rfl⟩
      rcases hS_tube hyS with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_ho o)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sho_lt o])))
      exact Set.disjoint_left.mp (hSep_ho o) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hUc_int o (hKho_int o hz)))) hz'W hEq.symm) ▸ hsub hz')
    have hsupp_eq : Φ '' (Tower.attach r h).support =
        Φ '' r.support ∪ ⋃ o : r.Outlet, Φ '' (h o).support := by
      change Φ '' (r.support ∪ ⋃ o, (h o).support) = _
      rw [image_union, image_iUnion]
    have hbody_eq : Φ '' fplusTowerBody (Tower.attach r h) =
        Φ '' r.support ∪ ⋃ o : r.Outlet, Φ '' fplusTowerBody (h o) := by
      change Φ '' (r.support ∪ ⋃ o, fplusTowerBody (h o)) = _
      rw [image_union, image_iUnion]
    have hstage_disj_supp : ∀ {b' : FramedDiskBoundary M K} (S' : SmoothModelSurfaceStage4D b'),
        S'.toThickened.thickening ⊆ S.toThickened.thickening →
        Disjoint S'.toThickened.thickening (Φ '' r.surface.image) →
        (∀ (p : ScaledDisk) (_hp : p ∈ r.surface.sites.sites) (f : TorusFactor) (z : ℂ),
          1 - ρ_tube0 < ‖z‖ → ‖z‖ ≤ 1 →
          Φ (r.surface.chart (r.surface.sites.outletChart p f 1 (z, 0))) ∉ S'.toThickened.thickening) →
        Disjoint S'.toThickened.thickening (Φ '' (Tower.attach r h).support) := by
      intro _ S' hsub hdisj_r hdisj_ex
      rw [hsupp_eq]
      refine Disjoint.union_right (hr_supp_eq ▸ hdisj_r) (disjoint_iUnion_right.mpr fun o => ?_)
      rw [Set.disjoint_left]; rintro y hyS ⟨zb, hzb, rfl⟩
      rcases hKho_split o zb hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
      · exact Set.disjoint_left.mp (hS_disj_Kho o) (hsub hyS) ⟨zb, hzK, rfl⟩
      · have hg0 : (h o).attachingBoundary.chart (zc, 0) =
            r.surface.chart (r.surface.sites.outletChart o.1.1.1 o.1.2 1 (zc, 0)) := by
          rw [hδz_eq o zc (by linarith [min_le_left (δ_z o) (ρ_tube0 / 2)]) hhi, hOutChart_eq o]; rfl
        rw [hg0] at hyS
        exact hdisj_ex o.1.1.1 o.1.1.2 o.1.2 zc (by linarith [min_le_right (δ_z o) (ρ_tube0 / 2)]) hhi hyS
    have hchild_disj_body : ∀ (j : Fin S.toThickened.genus),
        Disjoint ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).1.carrier (Φ '' fplusTowerBody (Tower.attach r h)) ∧
        Disjoint ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).1.carrier (Φ '' fplusTowerBody (Tower.attach r h)) ∧
        Disjoint ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).1.bodyCarrier (Φ '' (Tower.attach r h).support) ∧
        Disjoint ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).1.bodyCarrier (Φ '' (Tower.attach r h).support) := by
      intro j
      have hsubA : ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inl j)).carrier :=
        union_subset_union ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).2.1
          ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).2.2.1
      have hsubB : ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inr j)).carrier :=
        union_subset_union ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).2.1
          ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).2.2.1
      have hsubA_b : ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).1.bodyCarrier ⊆ (G_x (Sum.inl j)).carrier :=
        subset_union_left.trans hsubA
      have hsubB_b : ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).1.bodyCarrier ⊆ (G_x (Sum.inr j)).carrier :=
        subset_union_left.trans hsubB
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hbody_eq]
        refine Disjoint.union_right ((hGx_avoid_other_supp _).1.mono_left hsubA)
          (disjoint_iUnion_right.mpr fun o' => ?_)
        by_cases he : outOf (Sum.inl j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inl j) hαA0 hαA hρs0 hρA).1
        · exact (((hGx_avoid_other_supp _).2 o' he).mono_left hsubA).mono_right (image_mono (fplusTowerBody_subset_support _))
      · rw [hbody_eq]
        refine Disjoint.union_right ((hGx_avoid_other_supp _).1.mono_left hsubB)
          (disjoint_iUnion_right.mpr fun o' => ?_)
        by_cases he : outOf (Sum.inr j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inr j) hαB0 hαB hρs0 hρB).1
        · exact (((hGx_avoid_other_supp _).2 o' he).mono_left hsubB).mono_right (image_mono (fplusTowerBody_subset_support _))
      · rw [hsupp_eq]
        refine Disjoint.union_right ((hGx_avoid_other_supp _).1.mono_left hsubA_b)
          (disjoint_iUnion_right.mpr fun o' => ?_)
        by_cases he : outOf (Sum.inl j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inl j) hαA0 hαA hρs0 hρA).2.2.1
        · exact ((hGx_avoid_other_supp _).2 o' he).mono_left hsubA_b
      · rw [hsupp_eq]
        refine Disjoint.union_right ((hGx_avoid_other_supp _).1.mono_left hsubB_b)
          (disjoint_iUnion_right.mpr fun o' => ?_)
        by_cases he : outOf (Sum.inr j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inr j) hαB0 hαB hρs0 hρB).2.2.1
        · exact ((hGx_avoid_other_supp _).2 o' he).mono_left hsubB_b
    have hcarrier_union : ∀ {b' : FramedDiskBoundary M K} (H : SmoothModelGrope4D b' (d + 1)),
        H.carrier ⊆ H.stage.toThickened.thickening ∪
          (⋃ j, SmoothModelGrope4D.carrier (H.childA j)) ∪
          (⋃ j, SmoothModelGrope4D.carrier (H.childB j)) := by
      intro _ H y hy
      rcases hy with ((h1 | h2) | h3) | (h4 | h5)
      · exact Or.inl (Or.inl h1)
      · rcases mem_iUnion.mp h2 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩))
      · rcases mem_iUnion.mp h3 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩)
      · rcases mem_iUnion.mp h4 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩))
      · rcases mem_iUnion.mp h5 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
    have hSt1 := hstage_disj_supp _ (S.subStage_thickening_subset hα200 hρs0 hρ32) hst.1.1 hst.1.2
    have hSt2 := hstage_disj_supp _ (S.rotNegPiDivTwo.subStage_thickening_subset hα200 hρs0 hρ32) hst.2.1 hst.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Disjoint.mono_left (hcarrier_union _) (Disjoint.union_left (Disjoint.union_left
        (hSt1.mono_right (image_mono (fplusTowerBody_subset_support _)))
        (disjoint_iUnion_left.mpr fun j => (hchild_disj_body j).1))
        (disjoint_iUnion_left.mpr fun j => (hchild_disj_body j).2.1))
    · unfold SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.carrier
      dsimp only
      rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_capsCarrier]
      refine Disjoint.mono_left (hcarrier_union _) (Disjoint.union_left (Disjoint.union_left
        (hSt2.mono_right (image_mono (fplusTowerBody_subset_support _)))
        (disjoint_iUnion_left.mpr fun j => (hchild_disj_body j).1))
        (disjoint_iUnion_left.mpr fun j => (hchild_disj_body j).2.1))
    · exact Disjoint.union_left (Disjoint.union_left hSt1
        (disjoint_iUnion_left.mpr fun j => (hchild_disj_body j).2.2.1))
        (disjoint_iUnion_left.mpr fun j => (hchild_disj_body j).2.2.2)
    · unfold SmoothModelGrope4D.subGropeRot
      dsimp only
      rw [eqRec_smoothModelGrope4D_bodyCarrier]
      exact Disjoint.union_left (Disjoint.union_left hSt2
        (disjoint_iUnion_left.mpr fun j => (hchild_disj_body j).2.2.1))
        (disjoint_iUnion_left.mpr fun j => (hchild_disj_body j).2.2.2)

/-- Stage-1 child selector for a grope of height `d + 1`, avoiding `let`/`have` in theorem signatures. -/
abbrev uniEngStageChild
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {d : ℕ}
    (G : SmoothModelGrope4D b (d + 1))
    (x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :
    SmoothModelGrope4D (Sum.elim G.stage.toThickened.basisA G.stage.toThickened.basisB x) d :=
  match x with
  | Sum.inl j => G.childA j
  | Sum.inr j => G.childB j

set_option maxHeartbeats 3200000 in
/-- **`extCollar` Full-Support `bodyCarrier`-Avoiding Tower Step**:
Upgrades `RouteB_03C1.p1bStep3A_lift_oaiTower_step_extCollar_coreAvoid` using `fplus_towerSupport_split`
and `UniEngBodyAvoidFullSpec`, additionally exposing:
- the exact child-to-outlet bijection `e_out : (Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) ≃ r.Outlet`,
- pairwise disjointness of the rooms `(ch x).carrier ∪ Φ '' (h (e_out x)).support`,
- `c`-independent disjointness of `uniEngShiftedStageCover G` from `⋃ o, Φ '' (h o).support`,
- `c`-dependent stage avoidance `Disjoint (G_cut.rotNegPiDivTwo.stage.subStage ...).thickening (Φ '' (Tower.attach r h).support)`,
- AND per-child shifted `carrier` (avoiding `r.support ∪ fplusTowerBody (h o)`) and `bodyCarrier`
  (avoiding FULL `r.support ∪ (h o).support`)! -/
theorem u04A2B1_lift_oaiTower_step_extCollar_bodyAvoidFull
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {d : ℕ}
    (r : TowerStage .uncapped) (h : r.Outlet → Tower)
    (hne : r.surface.sites.sites.Nonempty)
    (hadm : (Tower.attach r h).Admissible)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hT_W : (Tower.attach r h).support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : (Tower.attach r h).interiorSupport ⊆ U_box)
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      UniEngBodyAvoidFullSpec (K := K) d (h o) W U_c Φ)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = Φ (r.surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G : SmoothModelGrope4D b (d + 1)) (η_col : ℝ)
            (e_out : (Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) ≃ r.Outlet),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G.stage.baseMap (handleToEuc4 p) =
                Φ (r.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = Φ (r.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ Φ '' K_body ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ Φ '' K_body ∧
            (∀ x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus,
              (uniEngStageChild G x).carrier ⊆ Φ '' K_body) ∧
            Pairwise (fun x₁ x₂ : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus =>
              Disjoint ((uniEngStageChild G x₁).carrier ∪ Φ '' (h (e_out x₁)).interiorSupport)
                ((uniEngStageChild G x₂).carrier ∪ Φ '' (h (e_out x₂)).interiorSupport)) ∧
            (∀ x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus,
              Disjoint (uniEngStageChild G x).carrier (Φ '' r.support) ∧
              ∀ o' : r.Outlet, e_out x ≠ o' → Disjoint (uniEngStageChild G x).carrier (Φ '' (h o').support)) ∧
            (∀ (x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus)
              {α' ρ_s : ℝ} (_hα'0 : 0 < |α'|) (hα' : |α'| ≤ gropeShiftBound d)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α'| / 4),
              have hρ32 : ρ_s ≤ 1 / 32 :=
                fplus_rho_le_32 ((hα'.trans (gropeShiftBound_le_200 d)).trans (by norm_num)) hρs
              Disjoint ((uniEngStageChild G x).subGrope hα' hρs0 hρ32).1.carrier (Φ '' (r.support ∪ fplusTowerBody (h (e_out x)))) ∧
              Disjoint ((uniEngStageChild G x).subGrope hα' hρs0 hρ32).1.bodyCarrier (Φ '' (r.support ∪ (h (e_out x)).support))) ∧
            (∀ {β ρ_s : ℝ} (_hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound (d + 1))
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 (d + 1)))
                linarith
              Disjoint (uniEngShiftedStageCover G hβ hρs0 hρ32) (⋃ o : r.Outlet, Φ '' (h o).support) ∧
              ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32),
                Disjoint ((G.shrinkOuterCollar hc0 hc).1.rotNegPiDivTwo.stage.subStage
                  (hβ.trans (gropeShiftBound_le_200 (d + 1))) hρs0 hρ32).toThickened.thickening
                  (Φ '' (Tower.attach r h).support)) := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  have hr_supp_eq : r.support = r.surface.image := by
    ext x; constructor
    · rintro (h1 | ⟨hEq, _⟩); exact h1; cases hEq
    · exact Or.inl
  obtain ⟨U_c, ρ_side, hρside_pos, hUc_o, hUc_sub, hUc_int, hUc_disj, hUc_pw, hUc_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj o').mono_right ((hadm.entry o').framedCircle_image_eq ▸
      ((r.tips o').trans r.nostrict))
  have hUc_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (U_c o₁) (h o₂).support := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (h o₂).attachingBoundary.support
    · exact Set.disjoint_left.mp (hUc_disj o₁) hx1
        (((hadm.entry o₂).framedCircle_image_eq ▸ (r.tips o₂).trans r.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc_pw hne') hx1 (hUc_int o₂ ⟨hx2, hb⟩)
  choose η_max_c hηc_pos _ hLift_c using fun o : r.Outlet =>
    hChild o (U_c o) (hUc_o o) (hUc_sub o) (hUc_int o) (hUc_disj_bdy o)
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨e_r, U_surf, ρ_surf, ρ_tube, he_eq, hsurf_sub, htube_sub, hρsurf_pos, hρtube_pos, h2ρ_le, hSurf⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar r.surface hne hWo hΦ_cd hΦ_bij hΦ_inj
      hr_W hW_K hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    fplus_towerSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube / 2))
  choose ρ_sep_ho hρsho_pos hSep_ho using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKho_cpt o)
      ((hUc_disj o).mono ((hKho_int o).trans (hUc_int o)) subset_union_left)
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.surface.chart ''
    ((r.surface.sites.planeInclusion '' (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  have hKs0_sub_U : K_s0 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩))
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  let S_η : Finset ℝ :=
    insert (1 / 4 : ℝ) (insert (ρ_tube / 2) (insert (4 * ρ_Os)
      (insert (4 * ρ_side)
        ((Finset.univ.image fun o : r.Outlet => η_max_c o / 2) ∪
         (Finset.univ.image fun o : r.Outlet => δ_germ o / 2)))))
  let η_c : ℝ := S_η.min' (Finset.insert_nonempty _ _)
  have hηc0 : 0 < η_c := by
    dsimp only [η_c]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
    · norm_num
    · positivity
    · positivity
    · positivity
    · linarith [hηc_pos o]
    · linarith [hδg_pos o]
  have hηc_4 : η_c ≤ 1 / 4 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_tube : η_c ≤ ρ_tube / 2 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_Os : η_c ≤ 4 * ρ_Os := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_side : η_c ≤ 4 * ρ_side := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := fun o => by
    have h1 : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩)))))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := fun o => by
    have h1 : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩)))))
    linarith [hδg_pos o]
  choose ρ_c K_c hρc_pos hKc_cpt hKc_sub hGc using fun o : r.Outlet => hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert ρ_Os (insert ρ_side (insert (4 * (1 - η_c / 8))
        ((Finset.univ.image fun o : r.Outlet => 8 * ρ_c o) ∪
         (Finset.univ.image fun o : r.Outlet => 8 * δ_germ o) ∪
         (Finset.univ.image ρ_sep_b) ∪
         (Finset.univ.image ρ_sep_ho)))))))))
  let ρ_max : ℝ := R_all.min' (Finset.insert_nonempty _ _)
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        ((⟨o, rfl⟩ | ⟨o, rfl⟩) | ⟨o, rfl⟩) | ⟨o, rfl⟩
    · exact hρsurf_pos
    · positivity
    · positivity
    · exact hδpt_pos
    · positivity
    · exact hρOs_pos
    · exact hρside_pos
    · linarith
    · linarith [hρc_pos o]
    · linarith [hδg_pos o]
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, hρmax_pos,
    hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt),
    union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o)),
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_c_lt : ∀ o, ρ_base < 8 * ρ_c o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inl ⟨o, rfl⟩))))))))))))
  have hρ_g_lt : ∀ o, ρ_base < 8 * δ_germ o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inr ⟨o, rfl⟩))))))))))))
  have hρ_sb_lt : ∀ o, ρ_base < ρ_sep_b o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inr ⟨o, rfl⟩)))))))))))
  have hρ_sho_lt : ∀ o, ρ_base < ρ_sep_ho o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨o, rfl⟩))))))))))
  obtain ⟨g, e, S, hG, hS_W, hS_tube, hS_twoZone, hS_torNorm, hS_basis, _,
      ⟨η_col, hηcol0, hηcol_le, hS_col⟩, hS_base, hS_tor⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor, ρ_tor]
    have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
    linarith
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  let outOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → r.Outlet :=
    Sum.elim (fun j => ⟨(e (j.cast hG), .first), Or.inl rfl⟩)
      (fun j => ⟨(e (j.cast hG), .second), Or.inl rfl⟩)
  let sgnOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → ℝ :=
    Sum.elim (fun _ => sgn) (fun _ => -sgn)
  let bdyOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → FramedDiskBoundary M K :=
    Sum.elim S.toThickened.basisA S.toThickened.basisB
  have houtOf_inj : Function.Injective outOf := by
    rintro (j₁ | j₁) (j₂ | j₂) hEq
    · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
  have houtOf_surj : Function.Surjective outOf := by
    intro o
    let j : Fin S.toThickened.genus := (e.symm o.1.1).cast hG.symm
    cases hf : o.1.2
    · refine ⟨Sum.inl j, Subtype.ext (Prod.ext ?_ hf.symm)⟩
      dsimp only [outOf, j, Sum.elim_inl]
      rw [show ((e.symm o.1.1).cast hG.symm).cast hG = e.symm o.1.1 from Fin.ext rfl, e.apply_symm_apply]
    · refine ⟨Sum.inr j, Subtype.ext (Prod.ext ?_ hf.symm)⟩
      dsimp only [outOf, j, Sum.elim_inr]
      rw [show ((e.symm o.1.1).cast hG.symm).cast hG = e.symm o.1.1 from Fin.ext rfl, e.apply_symm_apply]
  let e_out : (Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) ≃ r.Outlet :=
    Equiv.ofBijective outOf ⟨houtOf_inj, houtOf_surj⟩
  have hsgnOf : ∀ x, |sgnOf x| = 1 := by rintro (j | j) <;> simp [sgnOf, hsgn]
  have hOutChart_eq : ∀ o : r.Outlet,
      (r.outletCircle o).chart = r.surface.chart ∘ r.surface.sites.outletChart o.1.1.1 o.1.2 1 := fun o => by
    rw [TowerStage.outletCircle, r.surface.outgoingBoundary_eq, r.freeFactorUntwisted o.1 o.2]
  have hb_match : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : attachingRegion),
      (bdyOf x).map p = Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p.1)))) := by
    rintro (j | j) p
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).1
      rw [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h1
      have hg := hδg_eq (outOf (Sum.inl j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inl j))])
        hsgn hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      simp only [bdyOf, sgnOf, Sum.elim_inl]
      rw [h1, hg, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).2
      rw [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h1
      have hg := hδg_eq (outOf (Sum.inr j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inr j))])
        (by rwa [abs_neg]) hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      simp only [bdyOf, sgnOf, Sum.elim_inr]
      rw [h1, hg, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
  choose G_x hGx_W hGx_body hGx_caps hGx_open hGx_avoid using fun x =>
    hGc (outOf x) ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_c_lt (outOf x)])
      hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (hsgnOf x) (hb_match x)
  have hCol_props : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : StandardHandle),
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := outOf x
      let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (h o).attachingBoundary.chart w_pol = r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_Os ∧
      ‖w‖ < ρ_tube ∧
      (o.1.2 = .first → 0 < w.re) ∧ (o.1.2 = .second → w.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖w‖) := by
    intro x p hge o w_pol t w
    set u_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1
    set v_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2
    have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_le : ‖u_t‖ ≤ 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hv0 : |v_t 0| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 0).trans hp2_le]
    have hv1 : |v_t 1| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 1).trans hp2_le]
    have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
    have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (euc2ProdToEuc4 (u_t, v_t)) := by
      simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (hsgnOf x)
      hρtor_rad hu_lo hu_le hv0 hv1 o.1.2
    have hwnorm : ‖w‖ ≤ η_c / 8 + ρ_base / 4 := by
      dsimp only [w]; rw [hw_eq]; have h1 := hout.2.2.1; dsimp only [ρ_tor] at h1; linarith
    have hgerm_eq : (h o).attachingBoundary.chart w_pol =
        r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) := by
      rw [hδg_eq o hηc0 (hηc_germ o) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt o])
        (hsgnOf x) hTWn_norm hTWn_snd p hge, hOutChart_eq o]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    refine ⟨hgerm_eq, ?_, by linarith, by linarith, by linarith,
      by dsimp [w]; rw [hw_eq]; exact hout.1, by dsimp [w]; rw [hw_eq]; exact hout.2.1, fun hlt => ?_⟩
    · dsimp only [t]; rw [hw_eq]
      exact hδpt o.1.2 _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
    · dsimp only [w]; rw [hw_eq]
      exact p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (hsgnOf x)
        hρtor_rad hu_lo (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt) hv1 o.1.2
  have hCol_in_Osurf : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      (h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))) ∈ O_surf := by
    intro x p hge
    obtain ⟨heq, ht, _, hOs, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact hρOs_sub ⟨_, ⟨Or.inr (mem_iUnion₂.mpr ⟨(outOf x).1.1.1, (outOf x).1.1.2, _, ht, rfl⟩),
      mem_closedBall_zero_iff.mpr hOs⟩, rfl⟩
  have hCol_pw_disj : ∀ x₁ x₂ (p₁ p₂ : StandardHandle), x₁ ≠ x₂ →
      1 - η_c / 8 ≤ ‖(p₁.1 : Euc2)‖ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₁)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₁) (TW_n (handleToEuc4 p₁)))) ≠
        Φ ((h (outOf x₂)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) := by
    intro x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
    obtain ⟨heq₁, ht₁, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol_props x₁ p₁ hge₁
    obtain ⟨heq₂, ht₂, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    have h1 := hΦ_inj (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₁ p₁ hge₁))))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    rw [heq₁, heq₂] at h1
    have h1_src : (r.surface.sites.torusInclusion (outOf x₁).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₁).1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩).1
    have h2_src : (r.surface.sites.torusInclusion (outOf x₂).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₂).1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩).1
    have h2 := e_r.injOn h1_src h2_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h3 := r.surface.sites.torusInclusion_eq (outOf x₁).1.1.2 (outOf x₂).1.1.2
      (puncturedTorus_subset_chart ht₁) (puncturedTorus_subset_chart ht₂) (congrArg Prod.fst h2)
    have hf_ne : (outOf x₁).1.2 ≠ (outOf x₂).1.2 := fun hf =>
      hne' (houtOf_inj (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf)))
    cases hf1 : (outOf x₁).1.2 <;> cases hf2 : (outOf x₂).1.2
    · exact hf_ne (hf1.trans hf2.symm)
    · linarith [hpos₁ hf1, hneg₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · linarith [hneg₁ hf1, hpos₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · exact hf_ne (hf1.trans hf2.symm)
  have hKc_disj_col : ∀ o₁ x₂ (p₂ : StandardHandle), o₁ ≠ outOf x₂ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₂)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) ∉ Φ '' U_c o₁ := by
    intro o₁ x₂ p₂ hne' hge₂ ⟨y, hy, hEq⟩
    have h1 := hΦ_inj (hUbox_W (hUc_sub _ hy))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    obtain ⟨heq₂, ht₂, hside₂, _, _, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    rw [heq₂] at h1
    exact hUc_side o₁ (outOf x₂) hne' _ _ ht₂ hside₂ hpos₂ hneg₂ (h1 ▸ hy)
  have hChild_inter_stage : ∀ x,
      SmoothModelGrope4D.bodyCarrier (G_x x) ∩ S.toThickened.thickening = Set.range (bdyOf x).map := by
    intro x
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_x x))
      (by rcases x with j | j; exact S.toThickened.basisA_subset j; exact S.toThickened.basisB_subset j))
    rintro y ⟨hy_b, hy_S⟩
    rcases hGx_body x _ hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, htube, _, _, hexit⟩ := hCol_props x p hge
        rw [heq] at hy_S
        have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
          (by rcases x with j | j <;> exact hy_S) htube
        have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, by simpa [TW_n] using hb_match x ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hGx_mem_case : ∀ x y, y ∈ (G_x x).carrier →
      y ∈ Φ '' K_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
    rintro x y (hb | hc); exact hGx_body x y hb; exact hGx_caps x y hc
  have hChild_carrier_pw : Pairwise (fun x₁ x₂ => Disjoint (G_x x₁).carrier (G_x x₂).carrier) := by
    intro x₁ x₂ hne'; rw [Set.disjoint_left]; intro y hy₁ hy₂
    rcases hGx_mem_case x₁ _ hy₁ with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hGx_mem_case x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact Set.disjoint_left.mp (hUc_pw fun h => hne' (houtOf_inj h)) (hKc_sub _ hz₁)
          ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
      · exact hKc_disj_col (outOf x₁) x₂ p₂ (fun h => hne' (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
    · rcases hGx_mem_case x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact hKc_disj_col (outOf x₂) x₁ p₁ (fun h => hne'.symm (houtOf_inj h)) hge₁ ⟨z₂, hKc_sub _ hz₂, hEq⟩
      · exact hCol_pw_disj x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
  have hChild_pw : Pairwise (fun x₁ x₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_x x₁)) (SmoothModelGrope4D.bodyCarrier (G_x x₂))) :=
    fun _ _ hne' => (hChild_carrier_pw hne').mono subset_union_left subset_union_left
  have hChild_open_disj_S : ∀ x,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_x x)) S.toThickened.thickening := by
    intro x; rw [Set.disjoint_left]; intro y hy_o hy_S
    rcases hGx_open x _ hy_o with ⟨z, hz, rfl⟩ | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · obtain ⟨heq, ht, _, _, htube, _, _, hexit⟩ := hCol_props x p hge
      rw [heq] at hy_S
      have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
        (by rcases x with j | j <;> exact hy_S) htube
      have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
  have hOpen_sub_caps : ∀ {a : ℕ} {b' : FramedDiskBoundary M K} (H : SmoothModelGrope4D b' a),
      SmoothModelGrope4D.openCapsCarrier H ⊆ SmoothModelGrope4D.capsCarrier H := by
    intro a; induction a with
    | zero => intro _ C; exact image_subset_range _ _
    | succ a ih =>
        intro _ H
        exact union_subset_union
          (iUnion_mono fun j => ih (H.childA j))
          (iUnion_mono fun j => ih (H.childB j))
  have hChild_open_disj_one : ∀ x y_idx,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_x x)) (SmoothModelGrope4D.bodyCarrier (G_x y_idx)) := by
    intro x y_idx
    by_cases hxy : x = y_idx
    · rw [hxy]; exact p1bStep3_grope_openCaps_disj_body (G_x y_idx)
    · exact (hChild_carrier_pw hxy).mono
        ((hOpen_sub_caps (G_x x)).trans subset_union_right) subset_union_left
  let G : SmoothModelGrope4D b (d + 1) :=
    { stage := S
      childA := fun j => G_x (Sum.inl j)
      childB := fun j => G_x (Sum.inr j)
      childA_inter_stage := fun j => hChild_inter_stage (Sum.inl j)
      childB_inter_stage := fun j => hChild_inter_stage (Sum.inr j)
      child_body_pw := by rintro (j₁ | j₁) (j₂ | j₂) hne <;> exact hChild_pw hne
      child_openCaps_disj_body := by
        rintro (j | j) <;>
        exact Disjoint.union_right (Disjoint.union_right (hChild_open_disj_S _)
          (disjoint_iUnion_right.mpr fun k => hChild_open_disj_one _ (Sum.inl k)))
          (disjoint_iUnion_right.mpr fun k => hChild_open_disj_one _ (Sum.inr k)) }
  have hS_zone_K : ∀ y ∈ S.toThickened.thickening, y ∈ Φ '' K_body ∨
      ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ (r.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p)))) := by
    intro y hy
    rcases hS_twoZone y hy with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | hcol
    · refine Or.inl ⟨_, Or.inl (subset_closure (hρOs_sub ⟨(s, w), ⟨hs, ?_⟩, rfl⟩)), rfl⟩
      exact closedBall_subset_closedBall (by linarith) hw
    · exact Or.inr hcol
  have hGx_in_K : ∀ x y, (y ∈ Φ '' K_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      y ∈ Φ '' K_body := by
    rintro x y (⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩)
    · exact ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf x, hz⟩), rfl⟩
    · exact ⟨_, Or.inl (subset_closure (hCol_in_Osurf x p hge)), rfl⟩
  have hCol_avoid_r : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Φ '' r.surface.image := by
    intro x p hge ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    obtain ⟨heq, ht, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
    have h1 := hΦ_inj (hr_W ⟨s, hs, rfl⟩) (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x p hge)))) hEq
    rw [heq] at h1
    have hs_src : (s, (0 : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hρtube_pos)⟩).1
    have ht_src : (r.surface.sites.torusInclusion (outOf x).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).1
    have h2 := e_r.injOn hs_src ht_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have hre := congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2
    cases hf : (outOf x).1.2
    · linarith [hpos hf, Complex.zero_re]
    · linarith [hneg hf, Complex.zero_re]
  have hCol_avoid_sib_supp : ∀ x (o' : r.Outlet) (p : StandardHandle), outOf x ≠ o' →
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Φ '' (h o').support := by
    intro x o' p hne' hge ⟨z_b, hzb, hEq⟩
    rcases hKho_split o' z_b hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
    · exact hKc_disj_col o' x p hne'.symm hge ⟨z_b, hUc_int o' (hKho_int o' hzK), hEq⟩
    · have hg0 : (h o').attachingBoundary.chart (zc, 0) =
          r.surface.chart (r.surface.sites.outletChart o'.1.1.1 o'.1.2 1 (zc, 0)) := by
        rw [hδz_eq o' zc (by linarith [min_le_left (δ_z o') (ρ_tube / 2)]) hhi, hOutChart_eq o']; rfl
      rw [hg0, fplus_outletChart_zero_eq] at hEq
      obtain ⟨heq, ht, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
      have hpt := axes_subset_puncturedTorus (coordinateCircle_axes o'.1.2 (radialDirection zc))
      have hwn : ‖toComplex (o'.1.2.signedDistance (1 - ‖zc‖)) 0‖ < ρ_tube := by
        rw [fplus_signedDistance_norm hhi]; linarith [min_le_right (δ_z o') (ρ_tube / 2)]
      have ho_src : (r.surface.sites.torusInclusion o'.1.1.1 (o'.1.2.coordinateCircle (radialDirection zc)),
          toComplex (o'.1.2.signedDistance (1 - ‖zc‖)) 0) ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
        htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface o'.1.1.2 _ hpt), mem_ball_zero_iff.mpr hwn⟩
      have h1 := hΦ_inj ho_src.2 (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x p hge)))) hEq
      rw [heq] at h1
      have ht_src : (r.surface.sites.torusInclusion (outOf x).1.1.1 _, _) ∈ e_r.source :=
        (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).1
      have h2 := e_r.injOn ho_src.1 ht_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      have h3 := r.surface.sites.torusInclusion_eq o'.1.1.2 (outOf x).1.1.2
        (puncturedTorus_subset_chart hpt) (puncturedTorus_subset_chart ht) (congrArg Prod.fst h2)
      have hf_ne : o'.1.2 ≠ (outOf x).1.2 := fun hf =>
        hne'.symm (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf))
      have hre := congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2
      cases hfo : o'.1.2 <;> cases hfx : (outOf x).1.2
      · exact hf_ne (hfo.trans hfx.symm)
      · have hge0 : 0 ≤ (toComplex (TorusFactor.first.signedDistance (1 - ‖zc‖)) 0).re := by
          simp [TorusFactor.signedDistance, toComplex]; linarith
        rw [hfo] at hre; linarith [hneg hfx]
      · have hle0 : (toComplex (TorusFactor.second.signedDistance (1 - ‖zc‖)) 0).re ≤ 0 := by
          simp [TorusFactor.signedDistance, toComplex]; linarith
        rw [hfo] at hre; linarith [hpos hfx]
      · exact hf_ne (hfo.trans hfx.symm)
  have hGx_avoid_other_supp : ∀ x, Disjoint (SmoothModelGrope4D.carrier (G_x x)) (Φ '' r.support) ∧
      ∀ o', outOf x ≠ o' → Disjoint (SmoothModelGrope4D.carrier (G_x x)) (Φ '' (h o').support) := by
    intro x
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hGx_mem_case x y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hGx_mem_case x y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact hCol_avoid_sib_supp x o' p hne' hge ho'
  have hho_pw : Pairwise (fun o₁ o₂ : r.Outlet => Disjoint (Φ '' (h o₁).interiorSupport) (Φ '' (h o₂).interiorSupport)) := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz : z₁ = z₂ := hΦ_inj (hT_W (Tower.child_subset h o₁ hz₁.1)) (hT_W (Tower.child_subset h o₂ hz₂.1)) hEq.symm
    exact Set.disjoint_left.mp (hadm.2.2.2 hne') hz₁ (hz ▸ hz₂)
  have hS_disj_Kho : ∀ o, Disjoint S.toThickened.thickening (Φ '' K_ho o) := by
    intro o; rw [Set.disjoint_left]; rintro y hyS ⟨z, hz, rfl⟩
    rcases hS_tube hyS with ⟨z', hz', hEq⟩
    have hz'W : z' ∈ W := by
      rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
    have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
        r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_ho o)) :=
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sho_lt o])))
    exact Set.disjoint_left.mp (hSep_ho o) hz
      ((hΦ_inj (hUbox_W (hUc_sub _ (hUc_int o (hKho_int o hz)))) hz'W hEq.symm) ▸ hsub hz')
  refine ⟨G, η_col, e_out, hηcol0, hηcol_le, hS_col, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact hGx_in_K (Sum.inl j) y (hGx_caps _ y hj)
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact hGx_in_K (Sum.inr j) y (hGx_caps _ y hj)
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      refine hGx_in_K (Sum.inl j) y ?_
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      refine hGx_in_K (Sum.inr j) y ?_
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
  · intro x y hy
    have hy' : y ∈ (G_x x).carrier := by rcases x with j | j <;> exact hy
    exact hGx_in_K x y (hGx_mem_case x y hy')
  · intro x₁ x₂ hne'
    have ho_ne : outOf x₁ ≠ outOf x₂ := fun h => hne' (houtOf_inj h)
    have hd11 : Disjoint (G_x x₁).carrier (G_x x₂).carrier := hChild_carrier_pw hne'
    have hd12 : Disjoint (G_x x₁).carrier (Φ '' (h (outOf x₂)).interiorSupport) :=
      ((hGx_avoid_other_supp x₁).2 (outOf x₂) ho_ne).mono_right (image_mono (by exact fun _ hx => hx.1))
    have hd21 : Disjoint (Φ '' (h (outOf x₁)).interiorSupport) (G_x x₂).carrier :=
      (((hGx_avoid_other_supp x₂).2 (outOf x₁) ho_ne.symm).mono_right (image_mono (by exact fun _ hx => hx.1))).symm
    have hd22 : Disjoint (Φ '' (h (outOf x₁)).interiorSupport) (Φ '' (h (outOf x₂)).interiorSupport) :=
      hho_pw ho_ne
    have hdisj := (hd11.union_right hd12).union_left (hd21.union_right hd22)
    rcases x₁ with j₁ | j₁ <;> rcases x₂ with j₂ | j₂ <;> exact hdisj
  · intro x
    rcases x with j | j <;> exact hGx_avoid_other_supp _
  · intro x α' ρ_s hα'0 hα' hρs0 hρs
    have hρ32 : ρ_s ≤ 1 / 32 :=
      fplus_rho_le_32 ((hα'.trans (gropeShiftBound_le_200 d)).trans (by norm_num)) hρs
    have hav := hGx_avoid x hα'0 hα' hρs0 hρs
    have hsub : ((G_x x).subGrope hα' hρs0 hρ32).1.carrier ⊆ (G_x x).carrier :=
      union_subset_union ((G_x x).subGrope hα' hρs0 hρ32).2.1 ((G_x x).subGrope hα' hρs0 hρ32).2.2.1
    have hsub_b : ((G_x x).subGrope hα' hρs0 hρ32).1.bodyCarrier ⊆ (G_x x).carrier :=
      subset_union_left.trans hsub
    have h1 : Disjoint ((G_x x).subGrope hα' hρs0 hρ32).1.carrier (Φ '' (r.support ∪ fplusTowerBody (h (outOf x)))) := by
      rw [image_union]; exact Disjoint.union_right ((hGx_avoid_other_supp x).1.mono_left hsub) hav.1
    have h2 : Disjoint ((G_x x).subGrope hα' hρs0 hρ32).1.bodyCarrier (Φ '' (r.support ∪ (h (outOf x)).support)) := by
      rw [image_union]; exact Disjoint.union_right ((hGx_avoid_other_supp x).1.mono_left hsub_b) hav.2.2.1
    rcases x with j | j <;> exact ⟨h1, h2⟩
  · intro β ρ_s hβ0 hβ hρs0 hρs
    have hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    have hρ32 : ρ_s ≤ 1 / 32 := by
      have h1 : |Real.sin β| ≤ 1 / 200 := Real.abs_sin_le_abs.trans hβ200; linarith
    have hcov_disj_ex : ∀ (p_s : ScaledDisk) (_hp : p_s ∈ r.surface.sites.sites) (f : TorusFactor) (z_c : ℂ),
        1 - ρ_tube < ‖z_c‖ → ‖z_c‖ ≤ 1 →
        Φ (r.surface.chart (r.surface.sites.outletChart p_s f 1 (z_c, 0))) ∉
          uniEngShiftedStageCover G hβ hρs0 hρ32 := by
      intro p_s hp_s f z_c hzc_lo hzc_hi hyC
      rw [fplus_outletChart_zero_eq] at hyC
      have hpt_c := axes_subset_puncturedTorus (coordinateCircle_axes f (radialDirection z_c))
      have hwn_c : ‖toComplex (f.signedDistance (1 - ‖z_c‖)) 0‖ < ρ_tube := by
        rw [fplus_signedDistance_norm hzc_hi]; linarith
      have hsrc_c : (r.surface.sites.torusInclusion p_s (f.coordinateCircle (radialDirection z_c)),
          toComplex (f.signedDistance (1 - ‖z_c‖)) 0) ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
        htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface hp_s _ hpt_c), mem_ball_zero_iff.mpr hwn_c⟩
      rcases hyC with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyTor
      · obtain ⟨u', -, hq_pd, hq_n, hbase_eq⟩ := hS_base p hp
        rw [hbase_eq] at hEq
        set q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
        have hsrc_q : r.surface.sites.thickenedBase q ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
          htube_sub ⟨hsurf_sub (r.surface.sites.plane_mem_surface hq_pd),
            mem_ball_zero_iff.mpr (by change ‖q.2‖ < ρ_tube; linarith)⟩
        have hch := hΦ_inj hsrc_q.2 hsrc_c.2 hEq
        have hpair := e_r.injOn hsrc_q.1 hsrc_c.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hch)
        exact fplus_planeInclusion_ne_coordinateCircle hp_s hq_pd f (radialDirection z_c) (congrArg Prod.fst hpair)
      · have hdisj := p1bStep3A_subStage_disj_zeroImSlice r.surface hWo hΦ_inj hr_W he_eq hsurf_sub htube_sub
          S hη0 hδ0 hρ0 (by linarith) hΛ0 hΛ2 hsgn hTW_norm hTW_snd hS_base hS_tor
          hβ0 hβ200 hρs0 hρs
        dsimp only at hdisj
        have hsub : (S.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).torusMap =
            (S.subStage hβ200 hρs0 hρ32).torusMap := rfl
        exact Set.disjoint_left.mp hdisj
          (by rw [(S.subStage hβ200 hρs0 hρ32).thickening_eq]; exact Or.inr (hsub ▸ hyTor))
          ⟨_, ⟨(_, toComplex (f.signedDistance (1 - ‖z_c‖)) 0),
            ⟨hsurf_sub (r.surface.sites.torus_mem_surface hp_s _ hpt_c), hwn_c, rfl⟩, rfl⟩, rfl⟩
    have hcov_disj_h : Disjoint (uniEngShiftedStageCover G hβ hρs0 hρ32) (⋃ o : r.Outlet, Φ '' (h o).support) := by
      refine disjoint_iUnion_right.mpr fun o => Set.disjoint_left.mpr fun y hyC ⟨zb, hzb, hEq⟩ => ?_
      subst hEq
      rcases hKho_split o zb hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
      · exact Set.disjoint_left.mp (hS_disj_Kho o)
          (uniEngShiftedStageCover_subset_thickening G hβ hρs0 hρ32 hyC) ⟨zb, hzK, rfl⟩
      · have hg0 : (h o).attachingBoundary.chart (zc, 0) =
            r.surface.chart (r.surface.sites.outletChart o.1.1.1 o.1.2 1 (zc, 0)) := by
          rw [hδz_eq o zc (by linarith [min_le_left (δ_z o) (ρ_tube / 2)]) hhi, hOutChart_eq o]; rfl
        rw [hg0] at hyC
        exact hcov_disj_ex o.1.1.1 o.1.1.2 o.1.2 zc (by linarith [min_le_right (δ_z o) (ρ_tube / 2)]) hhi hyC
    refine ⟨hcov_disj_h, fun {c} hc0 hc => ?_⟩
    let G_cut := (G.shrinkOuterCollar hc0 hc).1
    obtain ⟨hScut_base_rel, hScut_tor_eq, _⟩ := u04A2B1_shrinkOuterCollar_stage_props G hc0 hc
    have hScut_base : ∀ p : StandardHandle, p ∈ puncturedDiscBase G_cut.stage.toThickened.genus G_cut.stage.genus_pos →
        ∃ u' : ClosedD2, euc2ToComplex_A9 u'.1 ∈ r.surface.sites.planeChartSource ∧
          let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
          q.1 ∈ r.surface.sites.puncturedDisk ∧ ‖q.2‖ ≤ 2 * ρ_base ∧
          G_cut.stage.baseMap (handleToEuc4 p) = Φ (r.surface.chart (r.surface.sites.thickenedBase q)) := by
      intro p hp
      obtain ⟨q_h, hq_pb, hq_snd, hbase_eq⟩ := hScut_base_rel p hp
      obtain ⟨u', hu'_src, hq_pd, hq_n, hEq⟩ := hS_base q_h hq_pb
      exact ⟨u', hu'_src, by rwa [← hq_snd], by rwa [← hq_snd], by rw [hbase_eq, hEq, hq_snd]⟩
    have hScut_tor : ∀ (j : Fin G_cut.stage.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
        ∃ (s_t : r.surface.sites.sites) (t : twoTorus),
          t ∈ puncturedTorus ∧
          let v := torusThickInvV z
          let w : ℂ := ⟨(ρ_base / 8) * v 0, sgn * ((ρ_base / 8) * v 1)⟩
          ‖w‖ ≤ ρ_base / 4 ∧
          G_cut.stage.torusMap j z = Φ (r.surface.chart (r.surface.sites.torusInclusion s_t.1 t, w)) := fun j z hz => by
      obtain ⟨s_t, t, ht, hw, hEq⟩ := hS_tor j z hz
      exact ⟨s_t, t, ht, hw, (hScut_tor_eq j z).trans hEq⟩
    have hScut_rot_disj_r : Disjoint (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening
        (Φ '' r.surface.image) :=
      p1bStep3A_rotSubStage_disj_oaiImage r.surface hWo hΦ_inj hr_W he_eq hsurf_sub htube_sub
        G_cut.stage hη0 hδ0 hρ0 (by linarith) hΛ0 hΛ2 hsgn hTW_norm hTW_snd hScut_base hScut_tor
        hβ0 hβ200 hρs0 hρs
    have hsupp_eq : Φ '' (Tower.attach r h).support = Φ '' r.support ∪ ⋃ o : r.Outlet, Φ '' (h o).support := by
      change Φ '' (r.support ∪ ⋃ o, (h o).support) = _; rw [image_union, image_iUnion]
    rw [hsupp_eq]
    exact Disjoint.union_right (hr_supp_eq ▸ hScut_rot_disj_r)
      (hcov_disj_h.mono_left (shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover G hβ hρs0 hρ32 hc0 hc))

/-! ## Section 3 — Concrete Stage-2 Child `extCollar` Full-Support `bodyCarrier`-Avoiding Lift (`d = 3`) -/

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Concrete Stage-2 Child `extCollar` Full-Support `bodyCarrier`-Avoiding Lift (`d = 3`)**:
Lifts `dec.h₂ i₁ i₂` inside `U_box ⊆ T6.W` (for Step 1, `U_box := T6.W ∩ T6.Φ ⁻¹' P0.U_clean k i₁`)
into `G_A : SmoothModelGrope4D b 3` with exact `extCollar`, pairwise-disjoint Stage-2 child rooms,
`c`-independent stage cover `uniEngShiftedStageCover G_A`, and full-support `bodyCarrier` avoidance! -/
theorem p1bStep3_uniEng_lift_stage2_child_extCollar_bodyAvoidFull
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_box : Set complexTwoSpace}
    (hUo : IsOpen U_box) (hUW : U_box ⊆ T6.W)
    (hSub : (dec.h₂ i₁ i₂).interiorSupport ⊆ U_box)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ (dec.r₃ i₁ i₂).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M OG.obstacleWExt} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = T6.Φ ((dec.r₃ i₁ i₂).surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G : SmoothModelGrope4D b 3) (η_col : ℝ)
            (e_out : (Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) ≃ (dec.r₃ i₁ i₂).Outlet),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G.stage.baseMap (handleToEuc4 p) =
                T6.Φ ((dec.r₃ i₁ i₂).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G ⊆ T6.Φ '' T6.W ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ T6.Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = T6.Φ ((dec.r₃ i₁ i₂).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ T6.Φ '' K_body ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ T6.Φ '' K_body ∧
            (∀ x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus,
              (uniEngStageChild G x).carrier ⊆ T6.Φ '' K_body) ∧
            Pairwise (fun x₁ x₂ : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus =>
              Disjoint ((uniEngStageChild G x₁).carrier ∪ T6.Φ '' (dec.h₃ i₁ i₂ (e_out x₁)).interiorSupport)
                ((uniEngStageChild G x₂).carrier ∪ T6.Φ '' (dec.h₃ i₁ i₂ (e_out x₂)).interiorSupport)) ∧
            (∀ x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus,
              Disjoint (uniEngStageChild G x).carrier (T6.Φ '' (dec.r₃ i₁ i₂).support) ∧
              ∀ o' : (dec.r₃ i₁ i₂).Outlet, e_out x ≠ o' → Disjoint (uniEngStageChild G x).carrier (T6.Φ '' (dec.h₃ i₁ i₂ o').support)) ∧
            (∀ (x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus)
              {α' ρ_s : ℝ} (_hα'0 : 0 < |α'|) (hα' : |α'| ≤ gropeShiftBound 2)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α'| / 4),
              have hρ32 : ρ_s ≤ 1 / 32 :=
                fplus_rho_le_32 ((hα'.trans (gropeShiftBound_le_200 2)).trans (by norm_num)) hρs
              Disjoint ((uniEngStageChild G x).subGrope hα' hρs0 hρ32).1.carrier
                (T6.Φ '' ((dec.r₃ i₁ i₂).support ∪ fplusTowerBody (dec.h₃ i₁ i₂ (e_out x)))) ∧
              Disjoint ((uniEngStageChild G x).subGrope hα' hρs0 hρ32).1.bodyCarrier
                (T6.Φ '' ((dec.r₃ i₁ i₂).support ∪ (dec.h₃ i₁ i₂ (e_out x)).support))) ∧
            (∀ {β ρ_s : ℝ} (_hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
                linarith
              Disjoint (uniEngShiftedStageCover G hβ hρs0 hρ32)
                (⋃ o : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ o).support) ∧
              ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32),
                Disjoint ((G.shrinkOuterCollar hc0 hc).1.rotNegPiDivTwo.stage.subStage
                  (hβ.trans (gropeShiftBound_le_200 3)) hρs0 hρ32).toThickened.thickening
                  (T6.Φ '' (dec.h₂ i₁ i₂).support)) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have hW_K : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    disjoint_compl_left.mono_left (T6.image_sub.trans (H5.U_sub_ext k))
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hh₂_W : (dec.h₂ i₁ i₂).support ⊆ T6.W :=
    (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂
  rw [dec.eq₃ i₁ i₂] at hSub hh₂_W
  have hChild : ∀ (i₃ : (dec.r₃ i₁ i₂).Outlet) (U₃ : Set complexTwoSpace),
      IsOpen U₃ → U₃ ⊆ U_box → (dec.h₃ i₁ i₂ i₃).interiorSupport ⊆ U₃ →
      Disjoint U₃ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support →
      UniEngBodyAvoidFullSpec (K := OG.obstacleWExt) 2 (dec.h₃ i₁ i₂ i₃) T6.W U₃ T6.Φ := by
    intro i₃ U₃ hU₃_o hU₃_sub hU₃_int _
    have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
      dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
    have hh₃_W : (dec.h₃ i₁ i₂ i₃).support ⊆ T6.W :=
      (Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hh₂_W
    rw [dec.eq₄ i₁ i₂ i₃] at hU₃_int hh₃_W ⊢
    refine u04A2B1_lift_oaiTower_step_bodyAvoidFull (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)
      (by obtain ⟨x⟩ := dec.ne₄ i₁ i₂ i₃; exact ⟨x.1, x.2⟩) ha₄ T6.openW T6.smooth T6.regular T6.injective
      hh₃_W hW_K hU₃_o (hU₃_sub.trans hUW) hU₃_int ?_
    intro i₄ U₄ hU₄_o hU₄_sub hU₄_int _
    have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
      dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
    have hh₄_W : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ T6.W :=
      (Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans hh₃_W
    rw [dec.eq₅ i₁ i₂ i₃ i₄] at hU₄_int hh₄_W ⊢
    refine u04A2B1_lift_oaiTower_step_bodyAvoidFull (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)
      (by obtain ⟨x⟩ := dec.ne₅ i₁ i₂ i₃ i₄; exact ⟨x.1, x.2⟩) ha₅ T6.openW T6.smooth T6.regular T6.injective
      hh₄_W hW_K hU₄_o (hU₄_sub.trans (hU₃_sub.trans hUW)) hU₄_int ?_
    intro i₅ U₅ hU₅_o hU₅_sub hU₅_int hU₅_disj
    have ha₆ : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
      dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
    have hh₅_W : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ T6.W :=
      (Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅).trans hh₄_W
    rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅] at hU₅_int hU₅_disj hh₅_W ⊢
    obtain ⟨d_cap, hgerm, hd⟩ := p1bStep3_stage6_innerContract (dec.r₆ i₁ i₂ i₃ i₄ i₅) hU₅_o
      ((Tower.stageInterior_subset _).trans hU₅_int)
    exact u04A2B1_lift_oaiStage6_framedDisk_bodyAvoidFull (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)
      ha₆ d_cap T6.openW T6.smooth T6.regular T6.injective hh₅_W hW_K hU₅_o
      (hU₅_sub.trans (hU₄_sub.trans (hU₃_sub.trans hUW))) hU₅_disj hd hgerm
  obtain ⟨ρ_max, K_body, hρm, hKc, hKs, hLift⟩ :=
    u04A2B1_lift_oaiTower_step_extCollar_bodyAvoidFull (d := 2) (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)
      (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂; exact ⟨x.1, x.2⟩) ha₃ T6.openW T6.smooth T6.regular T6.injective
      hh₂_W hW_K hUo hUW hSub hChild hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  refine ⟨ρ_max, K_body, hρm, hKc, hKs, fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq => ?_⟩
  obtain ⟨G, η_col, e_out, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    hLift ρ_base hρ0 hρ_lt hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  refine ⟨G, η_col, e_out, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun {β ρ_s} hβ0 hβ hρs0 hρs =>
      ⟨(h12 hβ0 hβ hρs0 hρs).1, fun hc0 hc => by rw [dec.eq₃ i₁ i₂]; exact (h12 hβ0 hβ hρs0 hρs).2 hc0 hc⟩⟩

end BodyAvoidFullLift

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_lift_stage2_child_extCollar_bodyAvoidFull
