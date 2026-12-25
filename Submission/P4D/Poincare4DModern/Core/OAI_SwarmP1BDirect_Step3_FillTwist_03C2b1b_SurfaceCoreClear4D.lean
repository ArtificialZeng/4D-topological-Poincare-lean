import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1a_TorusSlabAndSqExpel4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03B2a_PrecleanDual4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PuncturedBaseArc4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SingleCrossingPushDown4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 03C2b1b:
# Surface-Stage `A/B`-Slab & Core-Surface Clearing (`OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1b_SurfaceCoreClear4D`)

Clears a generic 2-disc core `C : SmoothCap4D b_C` off ALL of `S.toThickened.coreSurface`
AND all torus `A/B` radial slabs of a `SmoothModelSurfaceStage4D b_S` `S` via pure ambient
diffeomorphisms supported compactly inside `Ω_S \ K_prot`:
1. **`ft03c2b1b_torusSqMap` / `ft03c2b1b_torusSqInv`**: global flat angle-square chart
   `(-π, π)² × B(0, 2) → torusThickOpenDom` with explicit 1-line `C^∞` inverse via `torusUnitAngle (-θ)`.
2. **`ft03c2b1b_exists_radial_inward_arc_avoiding_fin`**: smooth embedded quadratic arc in `(-π, π)²`
   sliding any torus-core crossing radially inward across `∂B°` (`d = 1/16`) to `d < 1/16`, avoiding
   finitely many other crossings.
3. **`p1bStep3_clear_surfaceStage_core_and_slabs`**:
   - Step S-1: clears `A_slab(j, w₀) ∪ B_slab(j, w₀)` on every torus `j` (`03C2b1a`).
   - Step S-2a: localized ambient transversality + flat-chart inward arc slides clear every
     `S.torusMap j '' modelPuncturedTorusCore` (hence automatically all `g` puncture seams!) while
     keeping `K_prot ∪ ⋃ l, A_slab(l, w₀/2) ∪ B_slab(l, w₀/2)` disjoint.
   - Step S-2b: avoids `∂D² × {0}`, achieves localized ambient transversality on `S.baseMap`, and
     slides every base-core hit out past `‖u‖ = 1` via `exists_puncturedBase_arc_to_boundary` +
     `exists_singleCrossing_pushDown_of_flatArc`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real InnerProductSpace
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop Poincare4DModern.Outer

open private ft03c2_contDiff_torusThickMap ft03c2_contDiffOn_torusThickInv
  ft03c2_norm_torusAntiE0 ft03c2_norm_torusBaseE0 ft03c2_abs_le_norm ft03c2_mkEuc2_cd
  from Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2a_RadialExpelAndOpenEmb4D

open private ft03c2b_euc2_norm_sq ft03c2b_torusDist_ge_of_neg_half
  from Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1a_TorusSlabAndSqExpel4D

section SurfaceCoreClear

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Torus `A/B` Slabs, Flat Angle-Square Chart & Radial-Inward Arcs -/

/-- The `A`-slab on torus handle `j` of width `w`: `{|torusUnitAngle φ| ≤ w, |v₁| ≤ w, 0 ≤ v₀, ‖v‖ ≤ 1}`. -/
def p1bStep3_torusSlabA {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) (w : ℝ) : Set M :=
  S.torusMap j '' {z : Euc4 | ∃ θ φ v : Euc2,
    ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ φ 0 < 1 ∧ |torusUnitAngle φ| ≤ w ∧ |v 1| ≤ w ∧
    0 ≤ v 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v}

/-- The `B`-slab on torus handle `j` of width `w`: `{|torusUnitAngle θ| ≤ w, |v₁| ≤ w, v₀ ≤ 0, ‖v‖ ≤ 1}`. -/
def p1bStep3_torusSlabB {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) (w : ℝ) : Set M :=
  S.torusMap j '' {z : Euc4 | ∃ θ φ v : Euc2,
    ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ θ 0 < 1 ∧ |torusUnitAngle θ| ≤ w ∧ |v 1| ≤ w ∧
    v 0 ≤ 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v}

lemma p1bStep3_torusSlabA_mono {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) {w₁ w₂ : ℝ} (h : w₁ ≤ w₂) :
    p1bStep3_torusSlabA S j w₁ ⊆ p1bStep3_torusSlabA S j w₂ :=
  image_mono fun _ ⟨θ, φ, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨θ, φ, v, h1, h2, h3, h4.trans h, h5.trans h, h6, h7, h8⟩

lemma p1bStep3_torusSlabB_mono {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) {w₁ w₂ : ℝ} (h : w₁ ≤ w₂) :
    p1bStep3_torusSlabB S j w₁ ⊆ p1bStep3_torusSlabB S j w₂ :=
  image_mono fun _ ⟨θ, φ, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨θ, φ, v, h1, h2, h3, h4.trans h, h5.trans h, h6, h7, h8⟩

lemma p1bStep3_torusSlabA_isCompact_and_sub {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) {w : ℝ}
    (hw0 : 0 ≤ w) (hw8 : w ≤ 1 / 8) :
    IsCompact (p1bStep3_torusSlabA S j w) ∧
    p1bStep3_torusSlabA S j w ⊆ S.torusMap j '' modelPuncturedTorus4D ∧
    Disjoint (p1bStep3_torusSlabA S j w)
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  let V_A : Set ClosedD2 := {v : ClosedD2 | |(v.1 : Euc2) 1| ≤ w ∧ 0 ≤ (v.1 : Euc2) 0}
  have hVA_cpt : IsCompact V_A :=
    ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).abs
      continuous_const).inter
      (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        continuous_subtype_val))).isCompact
  let P_A : Set ((BoundaryS1 × ℝ) × ClosedD2) := (Set.univ ×ˢ Icc (-w) w) ×ˢ V_A
  have hPA_cpt : IsCompact P_A := (isCompact_univ.prod isCompact_Icc).prod hVA_cpt
  let gA : (BoundaryS1 × ℝ) × ClosedD2 → Euc4 := fun p =>
    torusThickMap p.1.1.1 (rotAngle2D p.1.2 torusAntiE0) p.2.1
  have hgA_cont : Continuous gA :=
    ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (contDiff_rotAngle2D.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const))).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hZ_eq : {z : Euc4 | ∃ θ φ v : Euc2, ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ φ 0 < 1 ∧
      |torusUnitAngle φ| ≤ w ∧ |v 1| ≤ w ∧ 0 ≤ v 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v} = gA '' P_A := by
    ext z; constructor
    · rintro ⟨θ, φ, v, hθn, hφn, hφ0, hβ, hv1, hv0, hvn, rfl⟩
      refine ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, torusUnitAngle φ),
        ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨⟨trivial, abs_le.mp hβ⟩, hv1, hv0⟩, ?_⟩
      dsimp [gA]; rw [rotAngle2D_torusUnitAngle hφn hφ0]
    · rintro ⟨⟨⟨θ, β⟩, v⟩, ⟨⟨-, hβ⟩, hv1, hv0⟩, rfl⟩
      have hφn : ‖rotAngle2D β torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hβ_abs : |β| ≤ w := abs_le.mpr hβ
      have hφ0 : (rotAngle2D β torusAntiE0) 0 < 1 := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hβ2 : β ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
        linarith [Real.one_sub_sq_div_two_le_cos (x := β)]
      exact ⟨θ.1, rotAngle2D β torusAntiE0, v.1, mem_sphere_zero_iff_norm.mp θ.2, hφn, hφ0,
        by rw [torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])]; exact hβ_abs,
        hv1, hv0, mem_closedBall_zero_iff.mp v.2, rfl⟩
  have hZ_sub : gA '' P_A ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨⟨⟨θ, β⟩, v⟩, ⟨⟨-, hβ⟩, -, -⟩, rfl⟩
    have hφn : ‖rotAngle2D β torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hβ_abs : |β| ≤ 1 / 8 := (abs_le.mpr hβ).trans hw8
    have hφ_neg : (rotAngle2D β torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
      simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hβ2 : β ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
      linarith [Real.one_sub_sq_div_two_le_cos (x := β)]
    have hdist : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖rotAngle2D β torusAntiE0 - torusBaseE0‖ ^ 2 := by
      have h1 := ft03c2b_torusDist_ge_of_neg_half hφ_neg
      nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
    exact ⟨((θ, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩), v), ⟨hdist, trivial⟩, rfl⟩
  have hsub : p1bStep3_torusSlabA S j w ⊆ S.torusMap j '' modelPuncturedTorus4D := by
    unfold p1bStep3_torusSlabA; rw [hZ_eq]; exact image_mono hZ_sub
  have hcpt : IsCompact (p1bStep3_torusSlabA S j w) := by
    unfold p1bStep3_torusSlabA; rw [hZ_eq]
    exact (hPA_cpt.image hgA_cont).image_of_continuousOn
      ((S.contMDiffOn_torusMap j).continuousOn.mono (hZ_sub.trans (S.torus_subset_dom j)))
  refine ⟨hcpt, hsub, ?_⟩
  rw [disjoint_left]; intro y hyA hyB
  have hmem : y ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
      (S.torusMap j '' modelPuncturedTorus4D) := ⟨hyB, hsub hyA⟩
  rw [S.base_inter_torus j] at hmem
  rcases hmem with ⟨_, ⟨p, hp, rfl⟩, hEq_b⟩
  let θ_u : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ • (p.1.1 - punctureCenter S.toThickened.genus j),
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos),
        show ‖p.1.1 - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus from hp,
        inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩
  let q : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
  have hp_eq : punctureSeamMap S.toThickened.genus S.genus_pos j q = p := by
    ext <;> simp [punctureSeamMap, q, θ_u, smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne']
  have hglue := S.seam_glue j q
  rw [hp_eq] at hglue
  rcases hyA with ⟨_, ⟨θ, φ, v, hθn, hφn, hφ0, hβ, -, -, hvn, rfl⟩, hEq_t⟩
  have hφ_neg : φ 0 ≤ -(1 / 2 : ℝ) := ft03c2_theta0_le_neg_half hφn hφ0 (hβ.trans (by linarith))
  have hdist1 : (1 / 16 : ℝ) < ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
    have h1 := ft03c2b_torusDist_ge_of_neg_half hφ_neg
    nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
  have hmod1 : torusThickMap θ φ v ∈ modelPuncturedTorus4D :=
    ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist1.le, trivial⟩, rfl⟩
  let sp := S.seamParam j ⟨q.1.1.1, q.2⟩
  have hsp_eq : ‖sp.1.1.1 - torusBaseE0‖ ^ 2 + ‖sp.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
  have hmod2 : torusThickMap sp.1.1.1 sp.1.2.1 q.1.2.1 ∈ modelPuncturedTorus4D :=
    ⟨(sp.1, q.1.2), ⟨hsp_eq.ge, trivial⟩, rfl⟩
  have hz_eq : torusThickMap θ φ v = torusThickMap sp.1.1.1 sp.1.2.1 q.1.2.1 :=
    S.injOn_torus j hmod1 hmod2 (hEq_t.trans (hEq_b.symm.trans hglue))
  have hi1 := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
  have hi2 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
    (mem_sphere_zero_iff_norm.mp sp.1.2.2) (show ‖q.1.2.1‖ < 2 by linarith [mem_closedBall_zero_iff.mp q.1.2.2])
  have hθe : θ = sp.1.1.1 := by rw [← hi1.1, hz_eq, hi2.1]
  have hφe : φ = sp.1.2.1 := by rw [← hi1.2.1, hz_eq, hi2.2.1]
  rw [hθe, hφe] at hdist1; linarith

lemma p1bStep3_torusSlabB_isCompact_and_sub {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) {w : ℝ}
    (hw0 : 0 ≤ w) (hw8 : w ≤ 1 / 8) :
    IsCompact (p1bStep3_torusSlabB S j w) ∧
    p1bStep3_torusSlabB S j w ⊆ S.torusMap j '' modelPuncturedTorus4D ∧
    Disjoint (p1bStep3_torusSlabB S j w)
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  let V_B : Set ClosedD2 := {v : ClosedD2 | |(v.1 : Euc2) 1| ≤ w ∧ (v.1 : Euc2) 0 ≤ 0}
  have hVB_cpt : IsCompact V_B :=
    ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).abs
      continuous_const).inter
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)
        continuous_const)).isCompact
  let P_B : Set ((BoundaryS1 × ℝ) × ClosedD2) := (Set.univ ×ˢ Icc (-w) w) ×ˢ V_B
  have hPB_cpt : IsCompact P_B := (isCompact_univ.prod isCompact_Icc).prod hVB_cpt
  let gB : (BoundaryS1 × ℝ) × ClosedD2 → Euc4 := fun p =>
    torusThickMap (rotAngle2D p.1.2 torusAntiE0) p.1.1.1 p.2.1
  have hgB_cont : Continuous gB :=
    ft03c2_contDiff_torusThickMap.continuous.comp
      (((contDiff_rotAngle2D.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const)).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hZ_eq : {z : Euc4 | ∃ θ φ v : Euc2, ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ θ 0 < 1 ∧
      |torusUnitAngle θ| ≤ w ∧ |v 1| ≤ w ∧ v 0 ≤ 0 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v} = gB '' P_B := by
    ext z; constructor
    · rintro ⟨θ, φ, v, hθn, hφn, hθ0, hα, hv1, hv0, hvn, rfl⟩
      refine ⟨((⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩, torusUnitAngle θ),
        ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨⟨trivial, abs_le.mp hα⟩, hv1, hv0⟩, ?_⟩
      dsimp [gB]; rw [rotAngle2D_torusUnitAngle hθn hθ0]
    · rintro ⟨⟨⟨φ, α⟩, v⟩, ⟨⟨-, hα⟩, hv1, hv0⟩, rfl⟩
      have hθn : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hα_abs : |α| ≤ w := abs_le.mpr hα
      have hθ0 : (rotAngle2D α torusAntiE0) 0 < 1 := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hα2 : α ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
        linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
      exact ⟨rotAngle2D α torusAntiE0, φ.1, v.1, hθn, mem_sphere_zero_iff_norm.mp φ.2, hθ0,
        by rw [torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])]; exact hα_abs,
        hv1, hv0, mem_closedBall_zero_iff.mp v.2, rfl⟩
  have hZ_sub : gB '' P_B ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨⟨⟨φ, α⟩, v⟩, ⟨⟨-, hα⟩, -, -⟩, rfl⟩
    have hθn : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hα_abs : |α| ≤ 1 / 8 := (abs_le.mpr hα).trans hw8
    have hθ_neg : (rotAngle2D α torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
      simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hα2 : α ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
      linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
    have hdist : (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      have h1 := ft03c2b_torusDist_ge_of_neg_half hθ_neg
      nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
    exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, φ), v), ⟨hdist, trivial⟩, rfl⟩
  have hsub : p1bStep3_torusSlabB S j w ⊆ S.torusMap j '' modelPuncturedTorus4D := by
    unfold p1bStep3_torusSlabB; rw [hZ_eq]; exact image_mono hZ_sub
  have hcpt : IsCompact (p1bStep3_torusSlabB S j w) := by
    unfold p1bStep3_torusSlabB; rw [hZ_eq]
    exact (hPB_cpt.image hgB_cont).image_of_continuousOn
      ((S.contMDiffOn_torusMap j).continuousOn.mono (hZ_sub.trans (S.torus_subset_dom j)))
  refine ⟨hcpt, hsub, ?_⟩
  rw [disjoint_left]; intro y hyB' hyB
  have hmem : y ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
      (S.torusMap j '' modelPuncturedTorus4D) := ⟨hyB, hsub hyB'⟩
  rw [S.base_inter_torus j] at hmem
  rcases hmem with ⟨_, ⟨p, hp, rfl⟩, hEq_b⟩
  let θ_u : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ • (p.1.1 - punctureCenter S.toThickened.genus j),
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos),
        show ‖p.1.1 - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus from hp,
        inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩
  let q : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
  have hp_eq : punctureSeamMap S.toThickened.genus S.genus_pos j q = p := by
    ext <;> simp [punctureSeamMap, q, θ_u, smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne']
  have hglue := S.seam_glue j q
  rw [hp_eq] at hglue
  rcases hyB' with ⟨_, ⟨θ, φ, v, hθn, hφn, hθ0, hα, -, -, hvn, rfl⟩, hEq_t⟩
  have hθ_neg : θ 0 ≤ -(1 / 2 : ℝ) := ft03c2_theta0_le_neg_half hθn hθ0 (hα.trans (by linarith))
  have hdist1 : (1 / 16 : ℝ) < ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
    have h1 := ft03c2b_torusDist_ge_of_neg_half hθ_neg
    nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
  have hmod1 : torusThickMap θ φ v ∈ modelPuncturedTorus4D :=
    ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist1.le, trivial⟩, rfl⟩
  let sp := S.seamParam j ⟨q.1.1.1, q.2⟩
  have hsp_eq : ‖sp.1.1.1 - torusBaseE0‖ ^ 2 + ‖sp.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
  have hmod2 : torusThickMap sp.1.1.1 sp.1.2.1 q.1.2.1 ∈ modelPuncturedTorus4D :=
    ⟨(sp.1, q.1.2), ⟨hsp_eq.ge, trivial⟩, rfl⟩
  have hz_eq : torusThickMap θ φ v = torusThickMap sp.1.1.1 sp.1.2.1 q.1.2.1 :=
    S.injOn_torus j hmod1 hmod2 (hEq_t.trans (hEq_b.symm.trans hglue))
  have hi1 := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
  have hi2 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
    (mem_sphere_zero_iff_norm.mp sp.1.2.2) (show ‖q.1.2.1‖ < 2 by linarith [mem_closedBall_zero_iff.mp q.1.2.2])
  have hθe : θ = sp.1.1.1 := by rw [← hi1.1, hz_eq, hi2.1]
  have hφe : φ = sp.1.2.1 := by rw [← hi1.2.1, hz_eq, hi2.2.1]
  rw [hθe, hφe] at hdist1; linarith

/-- Puncture-seam core `S.baseMap '' (punctureSeam g j ∩ {v = 0})` is contained in
`S.torusMap j '' modelPuncturedTorusCore`. -/
lemma p1bStep3_baseSeamCore_subset_torusCore {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) :
    S.baseMap '' (handleToEuc4 '' (punctureSeam S.toThickened.genus j ∩
      {p : StandardHandle | (p.2 : Euc2) = 0})) ⊆
    S.torusMap j '' modelPuncturedTorusCore := by
  rintro _ ⟨_, ⟨p, ⟨hp, hv0⟩, rfl⟩, rfl⟩
  let θ_u : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ • (p.1.1 - punctureCenter S.toThickened.genus j),
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos),
        show ‖p.1.1 - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus from hp,
        inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩
  let q : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
  have hp_eq : punctureSeamMap S.toThickened.genus S.genus_pos j q = p := by
    ext <;> simp [punctureSeamMap, q, θ_u, smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne']
  have hglue := S.seam_glue j q
  rw [hp_eq] at hglue
  rw [hglue]
  let sp := S.seamParam j ⟨q.1.1.1, q.2⟩
  have hq2 : q.1.2.1 = 0 := hv0
  rw [hq2]
  exact ⟨torusThickMap sp.1.1.1 sp.1.2.1 0, ⟨sp.1, sp.2.ge, rfl⟩, rfl⟩

/-- Flat angle-square coordinate map `(-π, π)² × B(0, 2) → torusThickOpenDom`. -/
private def ft03c2b1b_torusSqMap (z : Euc4) : Euc4 :=
  torusThickMap
    (rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0)
    (rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0)
    (euc4ToEuc2Prod z).2

/-- Explicit `C^∞` inverse of `ft03c2b1b_torusSqMap` via `torusUnitAngle (-θ)`. -/
private def ft03c2b1b_torusSqInv (w : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (mkEuc2 (torusUnitAngle (-torusThickInvTheta w)) (torusUnitAngle (-torusThickInvPhi w)),
     torusThickInvV w)

/-- Squared puncture-distance function `d(a, b) = ‖rot a e₀ - e₀‖² + ‖rot b e₀ - e₀‖²` in angle coordinates. -/
private def ft03c2b1b_sqDist (u : Euc2) : ℝ :=
  ‖rotAngle2D (u 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
    ‖rotAngle2D (u 1) torusBaseE0 - torusBaseE0‖ ^ 2

private lemma ft03c2b1b_neg_rotAngle2D_base (t : ℝ) :
    -(rotAngle2D t torusBaseE0) = rotAngle2D t torusAntiE0 := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]

private lemma ft03c2b1b_sqDist_eq (u : Euc2) :
    ft03c2b1b_sqDist u = (2 - 2 * Real.cos (u 0)) + (2 - 2 * Real.cos (u 1)) := by
  have h1 (t : ℝ) : ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos t := by
    rw [ft03c2b_euc2_norm_sq]
    simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs := Real.sin_sq_add_cos_sq t; nlinarith
  dsimp [ft03c2b1b_sqDist]; rw [h1 (u 0), h1 (u 1)]

private lemma ft03c2b1b_contDiff_torusSqMap : ContDiff ℝ ∞ ft03c2b1b_torusSqMap := by
  have hr_eq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => mkEuc2 (Real.cos t) (Real.sin t) := by
    funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, mkEuc2]
  have hr : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    rw [hr_eq]; exact ft03c2_mkEuc2_cd.comp (Real.contDiff_cos.prodMk Real.contDiff_sin)
  have hf : ContDiff ℝ ∞ (fun z : Euc4 =>
      ((rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0,
        rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0),
       (euc4ToEuc2Prod z).2)) :=
    ((hr.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff)).prodMk
      (hr.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff))).prodMk
      euc4SndCLM.contDiff
  exact ft03c2_contDiff_torusThickMap.comp hf

private lemma ft03c2b1b_contDiffOn_torusSqInv :
    ContDiffOn ℝ ∞ ft03c2b1b_torusSqInv
      {w : Euc4 | w ∈ torusThickOpenDom ∧ -(torusThickInvTheta w) 0 < 1 ∧ -(torusThickInvPhi w) 0 < 1} := by
  have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
  have h1 : ContDiffOn ℝ ∞ (fun w => torusUnitAngle (-torusThickInvTheta w))
      {w : Euc4 | w ∈ torusThickOpenDom ∧ -(torusThickInvTheta w) 0 < 1 ∧ -(torusThickInvPhi w) 0 < 1} :=
    contDiffOn_torusUnitAngle.comp (hθc.mono (by exact fun _ h => h.1)).neg fun w hw => by
      show (-torusThickInvTheta w) 0 < 1; simpa using hw.2.1
  have h2 : ContDiffOn ℝ ∞ (fun w => torusUnitAngle (-torusThickInvPhi w))
      {w : Euc4 | w ∈ torusThickOpenDom ∧ -(torusThickInvTheta w) 0 < 1 ∧ -(torusThickInvPhi w) 0 < 1} :=
    contDiffOn_torusUnitAngle.comp (hφc.mono (by exact fun _ h => h.1)).neg fun w hw => by
      show (-torusThickInvPhi w) 0 < 1; simpa using hw.2.2
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((ft03c2_mkEuc2_cd.comp_contDiffOn (h1.prodMk h2)).prodMk (hvc.mono fun _ h => h.1))

private lemma ft03c2b1b_torusSq_leftInv {z : Euc4}
    (ha : |(euc4ToEuc2Prod z).1 0| < Real.pi) (hb : |(euc4ToEuc2Prod z).1 1| < Real.pi)
    (hv : ‖(euc4ToEuc2Prod z).2‖ < 2) :
    ft03c2b1b_torusSqInv (ft03c2b1b_torusSqMap z) = z := by
  have hθn : ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
  have hφn : ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
  have hi := ft03c2_torusThickInv_leftInverse hθn hφn hv
  dsimp [ft03c2b1b_torusSqInv, ft03c2b1b_torusSqMap]
  rw [hi.1, hi.2.1, hi.2.2, ft03c2b1b_neg_rotAngle2D_base, ft03c2b1b_neg_rotAngle2D_base,
    torusUnitAngle_rotAngle2D ha, torusUnitAngle_rotAngle2D hb]
  have hmk : mkEuc2 ((euc4ToEuc2Prod z).1 0) ((euc4ToEuc2Prod z).1 1) = (euc4ToEuc2Prod z).1 := by
    ext i; fin_cases i <;> simp [mkEuc2]
  rw [hmk, euc2ProdToEuc4_euc4ToEuc2Prod]

private lemma ft03c2b1b_torusSq_rightInv {w : Euc4}
    (hw : w ∈ torusThickOpenDom) (hθ : -(torusThickInvTheta w) 0 < 1)
    (hφ : -(torusThickInvPhi w) 0 < 1) :
    ft03c2b1b_torusSqMap (ft03c2b1b_torusSqInv w) = w := by
  have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hw
  dsimp [ft03c2b1b_torusSqMap, ft03c2b1b_torusSqInv]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : rotAngle2D (torusUnitAngle (-torusThickInvTheta w)) torusBaseE0 = torusThickInvTheta w := by
    have h := rotAngle2D_torusUnitAngle (θ := -torusThickInvTheta w) (by rwa [norm_neg]) (by simpa using hθ)
    rw [← ft03c2b1b_neg_rotAngle2D_base] at h; exact neg_inj.mp h
  have h2 : rotAngle2D (torusUnitAngle (-torusThickInvPhi w)) torusBaseE0 = torusThickInvPhi w := by
    have h := rotAngle2D_torusUnitAngle (θ := -torusThickInvPhi w) (by rwa [norm_neg]) (by simpa using hφ)
    rw [← ft03c2b1b_neg_rotAngle2D_base] at h; exact neg_inj.mp h
  rw [h1, h2, torusThickMap_rightInverse hw]

private lemma ft03c2b1b_neg_cos_lt_one {t : ℝ} (ht : |t| < Real.pi) : -Real.cos t < 1 := by
  have hlt : -(1 : ℝ) < Real.cos t := by
    by_contra hle; push Not at hle
    have heq : Real.cos t = -1 := le_antisymm hle (Real.neg_one_le_cos t)
    have hcos_pos : Real.cos (t / 2) = 0 := by
      have h := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring, heq] at h
      nlinarith
    have hgt : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩
    linarith
  linarith

private lemma ft03c2b1b_angle_of_not_slab {u : Euc2} (hun : ‖u‖ = 1) {w : ℝ}
    (hw0 : 0 < w) (hw8 : w ≤ 1 / 8)
    (hnot : ¬(u 0 < 1 ∧ |torusUnitAngle u| ≤ w)) :
    -(u 0) < 1 ∧ |torusUnitAngle (-u)| < Real.pi - w / 2 := by
  have hu0_ne_neg1 : u 0 ≠ -1 := by
    intro heq
    have hu1 : u 1 = 0 := by
      have hsq := ft03c2b_euc2_norm_sq u; rw [hun, heq] at hsq; nlinarith [sq_nonneg (u 1)]
    have hueq : u = torusAntiE0 := by ext i; fin_cases i; simp [torusAntiE0, heq]; simp [torusAntiE0, hu1]
    apply hnot; refine ⟨by rw [heq]; norm_num, ?_⟩
    have h0 : torusUnitAngle torusAntiE0 = 0 := by
      have := torusUnitAngle_rotAngle2D (by rw [abs_zero]; exact Real.pi_pos : |(0 : ℝ)| < Real.pi)
      simpa [rotAngle2D] using this
    rw [hueq, h0, abs_zero]; exact hw0.le
  have hneg1 : -1 < u 0 := lt_of_le_of_ne (by linarith [(abs_le.mp ((ft03c2_abs_le_norm u 0).trans hun.le)).1]) hu0_ne_neg1.symm
  refine ⟨by linarith, ?_⟩
  let a := torusUnitAngle (-u)
  have ha_eq : rotAngle2D a torusBaseE0 = u := by
    have h := rotAngle2D_torusUnitAngle (by rwa [norm_neg]) (by simpa using (show -u 0 < 1 by linarith))
    rw [← ft03c2b1b_neg_rotAngle2D_base] at h; exact neg_inj.mp h
  have hu0_cos : u 0 = Real.cos a := by
    have := congrArg (fun x : Euc2 => x 0) ha_eq; simpa [rotAngle2D, torusBaseE0] using this.symm
  have hu1_sin : u 1 = Real.sin a := by
    have := congrArg (fun x : Euc2 => x 1) ha_eq; simpa [rotAngle2D, torusBaseE0] using this.symm
  have ha_lt_pi : |a| < Real.pi := by
    unfold a torusUnitAngle
    rw [abs_lt]
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (-(-u) 1 / (1 - (-u) 0))],
      by linarith [Real.arctan_lt_pi_div_two (-(-u) 1 / (1 - (-u) 0))]⟩
  by_contra hbig; push Not at hbig
  -- `π - w/2 ≤ |a| < π` ⇒ let `b = a - π` (if `a > 0`) or `b = a + π` (if `a < 0`); then `|b| ≤ w/2 ≤ w` and `rotAngle2D b (-e₀) = u`!
  have hsub : ∃ b : ℝ, |b| ≤ w / 2 ∧ rotAngle2D b torusAntiE0 = u := by
    rcases le_or_gt 0 a with ha0 | ha0
    · refine ⟨a - Real.pi, ?_, ?_⟩
      · rw [abs_of_nonpos (by linarith [(abs_lt.mp ha_lt_pi).2]), neg_sub]
        rw [abs_of_nonneg ha0] at hbig; linarith
      · ext i; fin_cases i
        · simp [rotAngle2D, torusAntiE0, Real.cos_sub_pi, hu0_cos]
        · simp [rotAngle2D, torusAntiE0, Real.sin_sub_pi, hu1_sin]
    · refine ⟨a + Real.pi, ?_, ?_⟩
      · rw [abs_of_nonneg (by linarith [(abs_lt.mp ha_lt_pi).1])]
        rw [abs_of_neg ha0] at hbig; linarith
      · ext i; fin_cases i
        · simp [rotAngle2D, torusAntiE0, Real.cos_add_pi, hu0_cos]
        · simp [rotAngle2D, torusAntiE0, Real.sin_add_pi, hu1_sin]
  obtain ⟨b, hb_le, hb_eq⟩ := hsub
  have hb_lt_pi : |b| < Real.pi := by linarith [Real.pi_gt_three]
  have hang : torusUnitAngle u = b := by rw [← hb_eq]; exact torusUnitAngle_rotAngle2D hb_lt_pi
  have hu0_lt1 : u 0 < 1 := by
    rw [← hb_eq]; simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hb2 : b ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
    linarith [Real.one_sub_sq_div_two_le_cos (x := b)]
  exact hnot ⟨hu0_lt1, by rw [hang]; linarith⟩

/-- Converse angle bound: if `|a| ≤ π - w_sq` (`0 < w_sq ≤ 1/4`), then `u := rotAngle2D a torusBaseE0`
cannot satisfy `u 0 < 1 ∧ |torusUnitAngle u| ≤ w_sq / 2`. -/
private lemma ft03c2b1b_not_slab_of_angle_le {a w_sq : ℝ}
    (hw0 : 0 < w_sq) (hw4 : w_sq ≤ 1 / 4) (ha : |a| ≤ Real.pi - w_sq) :
    ¬((rotAngle2D a torusBaseE0) 0 < 1 ∧ |torusUnitAngle (rotAngle2D a torusBaseE0)| ≤ w_sq / 2) := by
  rintro ⟨hu1, hle⟩
  let u := rotAngle2D a torusBaseE0
  have hun : ‖u‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
  have hrot := rotAngle2D_torusUnitAngle hun hu1
  have hu0_a : u 0 = Real.cos a := by simp [u, rotAngle2D, torusBaseE0]
  have hu0_b : u 0 = -Real.cos (torusUnitAngle u) := by
    have := congrArg (fun x : Euc2 => x 0) hrot
    simpa [rotAngle2D, torusAntiE0] using this.symm
  have hcos_a : -Real.cos w_sq ≤ Real.cos a := by
    rw [← Real.cos_abs a, ← Real.cos_pi_sub w_sq]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg a, by linarith⟩
      ⟨by linarith [Real.pi_gt_three], by linarith⟩ ha
  have hcos_b : Real.cos w_sq < Real.cos (torusUnitAngle u) := by
    rw [← Real.cos_abs (torusUnitAngle u)]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_gt_three]⟩
      ⟨hw0.le, by linarith [Real.pi_gt_three]⟩ (by linarith)
  linarith

/-- Smooth embedded quadratic arc in `Euc2` sliding a point `p₀` with `1/16 ≤ ft03c2b1b_sqDist p₀`
and `|p₀ 0|, |p₀ 1| < π` radially inward across `d = 1/16` to a point `q` with
`1/16 - δ_p < ft03c2b1b_sqDist q < 1/16`, staying inside an open neighborhood `U_ok` of the
radial segment `[p₀, q]` and avoiding any finite set `B` with `p₀ ∉ B`! -/
private lemma ft03c2b1b_exists_radial_inward_arc_avoiding_fin
    {p₀ : Euc2} (ha : |p₀ 0| < Real.pi) (hb : |p₀ 1| < Real.pi)
    (hd : (1 / 16 : ℝ) ≤ ft03c2b1b_sqDist p₀)
    {δ_p : ℝ} (hδ0 : 0 < δ_p) (hδ32 : δ_p < 1 / 32)
    {U_ok : Set Euc2} (hUok_o : IsOpen U_ok)
    (hRay_ok : ∀ s ∈ Icc (0 : ℝ) 1,
      (1 / 16 : ℝ) - 2 * δ_p ≤ ft03c2b1b_sqDist ((1 - s) • p₀) → (1 - s) • p₀ ∈ U_ok)
    {B : Set Euc2} (hB_fin : B.Finite) (hp0B : p₀ ∉ B) :
    ∃ γ : ℝ → Euc2,
      ContDiff ℝ ∞ γ ∧ γ 0 = p₀ ∧ ft03c2b1b_sqDist (γ 1) < 1 / 16 ∧
      Injective γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
      γ '' Icc (0 : ℝ) 1 ⊆ U_ok ∧ Disjoint (γ '' Icc (0 : ℝ) 1) B := by
  classical
  let f : ℝ → ℝ := fun s => ft03c2b1b_sqDist ((1 - s) • p₀)
  have hf_cont : Continuous f := by
    have heq : f = fun s => (2 - 2 * Real.cos ((1 - s) * p₀ 0)) + (2 - 2 * Real.cos ((1 - s) * p₀ 1)) := by
      funext s; simp [f, ft03c2b1b_sqDist_eq]
    rw [heq]; fun_prop
  have hf_anti : StrictAntiOn f (Icc (0 : ℝ) 1) := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hcos_lt (c : ℝ) (hc : |c| < Real.pi) (hcn : c ≠ 0) :
        Real.cos ((1 - s₁) * c) < Real.cos ((1 - s₂) * c) := by
      have habs : |(1 - s₂) * c| < |(1 - s₁) * c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs₂.2), abs_of_nonneg (sub_nonneg.mpr hs₁.2)]
        exact mul_lt_mul_of_pos_right (by linarith) (abs_pos.mpr hcn)
      have h1 : |(1 - s₁) * c| ≤ Real.pi := by
        rw [abs_mul, abs_of_nonneg (by linarith [hs₁.2])]
        nlinarith [hs₁.1, hs₁.2, abs_nonneg c]
      rw [← Real.cos_abs ((1 - s₁) * c), ← Real.cos_abs ((1 - s₂) * c)]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, habs.le.trans h1⟩ ⟨abs_nonneg _, h1⟩ habs
    have hcos_le (c : ℝ) (hc : |c| < Real.pi) :
        Real.cos ((1 - s₁) * c) ≤ Real.cos ((1 - s₂) * c) := by
      by_cases hcn : c = 0
      · simp [hcn]
      · exact (hcos_lt c hc hcn).le
    have hne0 : p₀ 0 ≠ 0 ∨ p₀ 1 ≠ 0 := by
      by_contra hno; push Not at hno
      have hd0 : ft03c2b1b_sqDist p₀ = 0 := by rw [ft03c2b1b_sqDist_eq, hno.1, hno.2]; norm_num
      linarith
    dsimp [f]; rw [ft03c2b1b_sqDist_eq, ft03c2b1b_sqDist_eq]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rcases hne0 with h0 | h1
    · linarith [hcos_lt (p₀ 0) ha h0, hcos_le (p₀ 1) hb]
    · linarith [hcos_le (p₀ 0) ha, hcos_lt (p₀ 1) hb h1]
  have hf0 : (1 / 16 : ℝ) ≤ f 0 := by simpa [f] using hd
  have hf1 : f 1 = 0 := by simp [f, ft03c2b1b_sqDist_eq]
  -- By IVT on `[0, 1]`, find `s_a < s_b` in `(0, 1)` where `f s_a = 1/16 - δ_p/2` and `f s_b = 1/16 - 3*δ_p/2`:
  obtain ⟨s_a, hsaI, hfsa⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn
    (show (1 / 16 - δ_p / 2 : ℝ) ∈ Icc (f 1) (f 0) from ⟨by linarith [hf1], by linarith [hf0]⟩)
  obtain ⟨s_b, hsbI, hfsb⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn
    (show (1 / 16 - 3 * δ_p / 2 : ℝ) ∈ Icc (f 1) (f 0) from ⟨by linarith [hf1], by linarith [hf0]⟩)
  have hsab : s_a < s_b := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · linarith [hf_anti hsbI hsaI hlt]
  have hp0_ne : p₀ ≠ 0 := fun h0 => by rw [h0, ft03c2b1b_sqDist_eq] at hd; simp at hd; norm_num at hd
  have hfin_s : {s : ℝ | s ∈ Ioo s_a s_b ∧ (1 - s) • p₀ ∈ B}.Finite := by
    have hinj : Injective (fun s : ℝ => (1 - s) • p₀) := fun s₁ s₂ hEq => by
      have : (s₂ - s₁) • p₀ = 0 := by
        calc (s₂ - s₁) • p₀ = (1 - s₁) • p₀ - (1 - s₂) • p₀ := by module
          _ = 0 := sub_eq_zero.mpr hEq
      rcases smul_eq_zero.mp this with h | h; linarith; exact absurd h hp0_ne
    exact (hB_fin.preimage hinj.injOn).subset fun _ h => h.2
  obtain ⟨s_q, hsq_o, hsq_nB⟩ := (Set.Ioo_infinite hsab).exists_notMem_finite hfin_s
  have hsq_nB' : (1 - s_q) • p₀ ∉ B := fun h => hsq_nB ⟨hsq_o, h⟩
  have hsqI : s_q ∈ Icc (0 : ℝ) 1 := ⟨hsaI.1.trans hsq_o.1.le, hsq_o.2.le.trans hsbI.2⟩
  have hsq_pos : 0 < s_q := by
    have h0_lt : 0 < s_a := lt_of_le_of_ne hsaI.1 fun h0 => by rw [← h0] at hfsa; linarith
    linarith [hsq_o.1]
  have hfsq_lt : f s_q < 1 / 16 := by linarith [hf_anti hsaI hsqI hsq_o.1]
  have hfsq_gt : 1 / 16 - 3 * δ_p / 2 < f s_q := by linarith [hf_anti hsqI hsbI hsq_o.2]
  let q : Euc2 := (1 - s_q) • p₀
  let d : Euc2 := q - p₀
  have hd_eq : d = (-s_q) • p₀ := by dsimp [d, q]; module
  have hd_ne : d ≠ 0 := by rw [hd_eq]; exact smul_ne_zero (by linarith) hp0_ne
  have hd_norm_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  let w_perp : Euc2 := mkEuc2 (-(d 1)) (d 0)
  have hwp_orth : ⟪w_perp, d⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [w_perp, mkEuc2]; ring
  have hwp_norm : ⟪w_perp, w_perp⟫_ℝ = ‖d‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, ft03c2b_euc2_norm_sq]
    simp [w_perp, mkEuc2]; ring
  let γ_lam (lam : ℝ) (t : ℝ) : Euc2 := p₀ + t • d + (lam * t * (1 - t)) • w_perp
  -- Straight segment (`lam = 0`) lies inside `U_ok`:
  have hseg_ok : ∀ t ∈ Icc (0 : ℝ) 1, γ_lam 0 t ∈ U_ok := fun t ht => by
    have hpt : γ_lam 0 t = (1 - t * s_q) • p₀ := by
      dsimp [γ_lam]; rw [hd_eq]; module
    rw [hpt]
    have htsI : t * s_q ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hsq_pos.le, by nlinarith [ht.2, hsqI.2]⟩
    have hts_le : t * s_q ≤ s_q := by nlinarith [ht.2, hsq_pos]
    have hge : 1 / 16 - 2 * δ_p ≤ f (t * s_q) := by
      rcases eq_or_lt_of_le hts_le with heq | hlt
      · rw [heq]; linarith
      · linarith [hf_anti htsI hsqI hlt]
    exact hRay_ok (t * s_q) htsI hge
  -- Compactness gives `λ₀ > 0` such that `|lam| < λ₀ ⇒ γ_lam lam '' [0, 1] ⊆ U_ok`:
  have hL_cpt : IsCompact (γ_lam 0 '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (by dsimp [γ_lam]; fun_prop)
  obtain ⟨η, hη0, hη_sub⟩ := hL_cpt.exists_thickening_subset_open hUok_o (by
    rintro _ ⟨t, ht, rfl⟩; exact hseg_ok t ht)
  let lam₀ : ℝ := η / (‖w_perp‖ + 1)
  have hlam0 : 0 < lam₀ := by positivity
  -- Only finitely many `lam ∈ Ioo (-lam₀) lam₀` can hit `B`:
  let hitLam : Set ℝ := {lam : ℝ | lam ∈ Ioo (-lam₀) lam₀ ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ_lam lam t ∈ B}
  have hhit_fin : hitLam.Finite := by
    let g_b : Euc2 → ℝ := fun b =>
      let t := ⟪b - p₀, d⟫_ℝ / ‖d‖ ^ 2
      ⟪b - p₀, w_perp⟫_ℝ / (t * (1 - t) * ‖d‖ ^ 2)
    refine (hB_fin.image g_b).subset fun lam hlam => ?_
    obtain ⟨-, t, htI, hγB⟩ := hlam
    refine ⟨γ_lam lam t, hγB, ?_⟩
    have hinner_d : ⟪γ_lam lam t - p₀, d⟫_ℝ = t * ‖d‖ ^ 2 := by
      have heq : γ_lam lam t - p₀ = t • d + (lam * t * (1 - t)) • w_perp := by dsimp [γ_lam]; abel
      rw [heq, inner_add_left, inner_smul_left, inner_smul_left, hwp_orth, real_inner_self_eq_norm_sq]
      simp
    have ht_eq : ⟪γ_lam lam t - p₀, d⟫_ℝ / ‖d‖ ^ 2 = t := by
      rw [hinner_d, mul_div_cancel_right₀ _ hd_norm_pos.ne']
    have ht_ne0 : t ≠ 0 := fun h0 => by
      subst h0; simp [γ_lam] at hγB; exact hp0B hγB
    have ht_ne1 : t ≠ 1 := fun h1 => by
      subst h1; have : γ_lam lam 1 = q := by simp [γ_lam, d]
      rw [this] at hγB; exact hsq_nB' hγB
    have hinner_w : ⟪γ_lam lam t - p₀, w_perp⟫_ℝ = lam * t * (1 - t) * ‖d‖ ^ 2 := by
      have heq : γ_lam lam t - p₀ = t • d + (lam * t * (1 - t)) • w_perp := by dsimp [γ_lam]; abel
      rw [heq, inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm w_perp d, hwp_orth, hwp_norm]
      simp [mul_assoc]
    dsimp [g_b]; rw [ht_eq, hinner_w]
    have hden : t * (1 - t) * ‖d‖ ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero ht_ne0 (sub_ne_zero.mpr ht_ne1.symm)) hd_norm_pos.ne'
    rw [show lam * t * (1 - t) * ‖d‖ ^ 2 = lam * (t * (1 - t) * ‖d‖ ^ 2) by ring,
      mul_div_cancel_right₀ _ hden]
  obtain ⟨lam, hlam_o, hlam_nh⟩ := (Set.Ioo_infinite (by linarith : -lam₀ < lam₀)).exists_notMem_finite hhit_fin
  refine ⟨γ_lam lam, ?_, by simp [γ_lam], by
    have : γ_lam lam 1 = q := by simp [γ_lam, d]
    rw [this]; exact hfsq_lt, ?_, ?_, ?_, ?_⟩
  · dsimp [γ_lam]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).smul contDiff_const)
  · intro t₁ t₂ hEq
    have h1 : ⟪γ_lam lam t₁ - p₀, d⟫_ℝ = ⟪γ_lam lam t₂ - p₀, d⟫_ℝ := by rw [hEq]
    have hind (t : ℝ) : ⟪γ_lam lam t - p₀, d⟫_ℝ = t * ‖d‖ ^ 2 := by
      have heq : γ_lam lam t - p₀ = t • d + (lam * t * (1 - t)) • w_perp := by dsimp [γ_lam]; abel
      rw [heq, inner_add_left, inner_smul_left, inner_smul_left, hwp_orth, real_inner_self_eq_norm_sq]; simp
    rw [hind, hind] at h1; exact mul_right_cancel₀ hd_norm_pos.ne' h1
  · intro t
    have hder : HasDerivAt (γ_lam lam) (d + (lam * (1 - 2 * t)) • w_perp) t := by
      have h1 : HasDerivAt (fun s : ℝ => p₀ + s • d) d t := by
        simpa using ((hasDerivAt_id t).smul_const d).const_add p₀
      have h2 : HasDerivAt (fun s : ℝ => lam * s * (1 - s)) (lam * (1 - 2 * t)) t := by
        have ha1 := (hasDerivAt_id t).const_mul lam
        have hb1 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        convert ha1.mul hb1 using 1
        · funext s; simp
        · simp; ring
      exact h1.add (h2.smul_const w_perp)
    rw [hder.deriv]
    intro h0
    have h1 : ⟪d + (lam * (1 - 2 * t)) • w_perp, d⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    rw [inner_add_left, inner_smul_left, hwp_orth, real_inner_self_eq_norm_sq] at h1
    simp only [mul_zero, add_zero, sq_eq_zero_iff, norm_eq_zero] at h1
    exact hd_ne h1
  · rintro _ ⟨t, ht, rfl⟩
    apply hη_sub
    refine Metric.mem_thickening_iff.mpr ⟨γ_lam 0 t, ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdiff : γ_lam lam t - γ_lam 0 t = (lam * t * (1 - t)) • w_perp := by dsimp [γ_lam]; simp
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hlam_abs : |lam| < lam₀ := abs_lt.mpr hlam_o
    have ht1 : |t * (1 - t)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg ht.1 (by linarith [ht.2]))]; nlinarith [ht.1, ht.2]
    have hmul : |lam * t * (1 - t)| < lam₀ := by
      rw [mul_assoc, abs_mul]
      calc |lam| * |t * (1 - t)| ≤ |lam| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg lam)
        _ < lam₀ := by linarith
    have h1 : lam₀ * ‖w_perp‖ < η := by
      dsimp [lam₀]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w_perp]
    nlinarith [norm_nonneg w_perp]
  · rw [disjoint_left]; rintro _ ⟨t, ht, rfl⟩ hB
    exact hlam_nh ⟨hlam_o, t, ht, hB⟩

/-! ## Section 2 — Clearing All Torus Cores via Flat Angle-Square Chart -/

/-- Helper: apply a `SmoothDiffeo4D M` with compact support `K_s ⊆ Ω_S` (`Disjoint Ω_S (K_obs ∪ range b_C.map)`)
to a generic cap `C : SmoothCap4D b_C`, preserving `P1BStep2GenericCap`, `discSelfInterSignSum`, and collar germ. -/
private lemma ft03c2b1b_apply_compact_diffeo
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b_C : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b_C) (hGen : P1BStep2GenericCap orient C)
    {Ω_S K_s : Set M} (hKs_cpt : IsCompact K_s) (hKs_sub : K_s ⊆ Ω_S)
    (hΩ_obs : Disjoint Ω_S K_obs) (hΩ_bC : Disjoint Ω_S (range b_C.map))
    (Φ : SmoothDiffeo4D M) (hΦ_out : ∀ x ∉ K_s, Φ x = x) :
    ∃ C' : SmoothCap4D b_C,
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  have hK : Disjoint (Φ '' range C.disc.framing) K_obs := by
    rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKo
    by_cases hyK : y ∈ K_s
    · have hΦK : Φ y ∈ K_s := by
        by_contra hnot; exact hnot ((Φ.injective (hΦ_out _ hnot)).symm ▸ hyK)
      exact disjoint_left.mp hΩ_obs (hKs_sub hΦK) hKo
    · rw [hΦ_out y hyK] at hKo; exact disjoint_left.mp C.disc.disjoint_K hy hKo
  have hO_bdy : range b_C.map ⊆ K_sᶜ := disjoint_right.mp (hΩ_bC.mono_left hKs_sub)
  obtain ⟨hG', hsi', hgm'⟩ := p1bStep3_mapDiffeoRel_preserves_generic_and_signSum orient C Φ
    hKs_cpt.isClosed.isOpen_compl hO_bdy hΦ_out hK hGen
  let hfix : ∀ p : attachingRegion, Φ (b_C.map p) = b_C.map p := fun p => hΦ_out _ (hO_bdy (mem_range_self p))
  let C' := C.mapDiffeoRel Φ hK hfix
  exact ⟨C', by change range (Φ ∘ C.disc.framing) = _; exact Set.range_comp _ _,
    by change range (Φ ∘ C.disc.core) = _; exact Set.range_comp _ _, fun _ => rfl, hG', hsi', hgm'⟩

/-- Single-crossing push-down along a flat arc that also exports `(Φ '' A) ∩ Q ⊆ insert q (A ∩ Q)`
so finite crossing sets `H_cur` stay finite across inductive steps! -/
private lemma ft03c2b1b_singleCrossing_pushDown_with_pres
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W) (hFW_open : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {γ : ℝ → Euc2} (hγ_cd : ContDiff ℝ ∞ γ)
    (hγ_inj : Function.Injective γ) (hγ_imm : ∀ t : ℝ, deriv γ t ≠ 0)
    {r_in r_out : ℝ} (hrin : 0 < r_in) (hrio : r_in < r_out)
    (hγW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out → euc2ProdToEuc4 (γ t, w) ∈ W)
    {U_arc : Set Euc2} (hUarc_open : IsOpen U_arc) (hγU : γ '' Icc (0 : ℝ) 1 ⊆ U_arc)
    (A T Z N : Set M) :
    let L := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
    let Q := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0}
    let p := F (euc2ProdToEuc4 (γ 0, 0))
    let q := F (euc2ProdToEuc4 (γ 1, 0))
    p ∈ A ∩ T → T ∩ L ⊆ Q → A ∩ L ∩ Q ⊆ {p} → q ∉ T →
    Disjoint L Z → L ⊆ N →
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ L, Φ x = x) ∧
      (∀ x ∈ Z, Φ x = x) ∧
      MapsTo Φ N N ∧
      Φ p = q ∧
      (Φ '' A) ∩ T = (A ∩ T) \ {p} ∧
      (Φ '' A) ∩ Q ⊆ insert q (A ∩ Q) := by
  intro L Q p q hp hTQ hAone hqout hLZ hLN
  obtain ⟨Φ, hΦout, hΦpres, hΦshift⟩ := exists_flat_fiber_arc_slide_diffeo
    hW_open hFW_open hF_cd hinv_cd hleft hright hγ_cd hγ_inj hγ_imm hrin hrio hγW hUarc_open hγU
  have hrout : 0 < r_out := hrin.trans hrio
  have hpL : p ∈ L := by
    refine ⟨euc2ProdToEuc4 (γ 0, 0), ⟨hγW 0 (by simp) 0 (by simpa using hrout.le), ?_, ?_⟩, rfl⟩
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hγU ⟨0, by simp, rfl⟩
    · simpa only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero] using hrout
  have hΦp : Φ p = q := hΦshift 0 (by simpa using hrin.le)
  have hΦ_L : MapsTo Φ L L := fun a ha => by
    by_contra hout
    have he : Φ a = a := Φ.injective (hΦout (Φ a) hout)
    exact hout (he.symm ▸ ha)
  have hΦ_Z : ∀ x ∈ Z, Φ x = x := fun x hx =>
    hΦout x fun hxL => Set.disjoint_left.mp hLZ hxL hx
  have hΦ_N : MapsTo Φ N N := fun x hx => by
    by_cases hxL : x ∈ L
    · exact hLN (hΦ_L hxL)
    · rw [hΦout x hxL]; exact hx
  have hinjF : InjOn F W := fun z hz z' hz' heq => by rw [← hleft z hz, ← hleft z' hz', heq]
  have hΦ_preQ {a : M} (ha : a ∈ L) (hΦa : Φ a ∈ Q) : a ∈ Q := by
    rcases ha with ⟨z, ⟨hzW, _, _⟩, rfl⟩
    rcases hΦa with ⟨z₀, ⟨hz₀W, hw₀⟩, heq⟩
    obtain ⟨z', hz'W, he, hcoord⟩ := hΦpres z hzW
    have hez : z' = z₀ := hinjF hz'W hz₀W (he.symm.trans heq.symm)
    rw [hez] at hcoord
    exact ⟨z, ⟨hzW, hcoord.symm.trans hw₀⟩, rfl⟩
  refine ⟨Φ, hΦout, hΦ_Z, hΦ_N, hΦp, ?_, ?_⟩
  · ext y; constructor
    · rintro ⟨⟨a, haA, rfl⟩, hyT⟩
      by_cases haL : a ∈ L
      · have hap : a = p := mem_singleton_iff.mp (hAone ⟨⟨haA, haL⟩, hΦ_preQ haL (hTQ ⟨hyT, hΦ_L haL⟩)⟩)
        exact False.elim (hqout (by rwa [← hΦp, ← hap]))
      · have he : Φ a = a := hΦout a haL
        refine ⟨⟨he.symm ▸ haA, hyT⟩, fun hpa => haL (by rw [← he, mem_singleton_iff.mp hpa]; exact hpL)⟩
    · rintro ⟨⟨hyA, hyT⟩, hynot⟩
      have hyL : y ∉ L := fun hL => hynot (hAone ⟨⟨hyA, hL⟩, hTQ ⟨hyT, hL⟩⟩)
      exact ⟨⟨y, hyA, hΦout y hyL⟩, hyT⟩
  · rintro y ⟨⟨a, haA, rfl⟩, hyQ⟩
    by_cases haL : a ∈ L
    · have hap : a = p := mem_singleton_iff.mp (hAone ⟨⟨haA, haL⟩, hΦ_preQ haL hyQ⟩)
      exact Or.inl (by rw [hap, hΦp])
    · right; rw [hΦout a haL] at hyQ ⊢; exact ⟨haA, hyQ⟩

set_option maxHeartbeats 600000 in
/-- Clear `S.torusMap j '' modelPuncturedTorusCore` for a SINGLE torus handle `j`, assuming `C`
already avoids compact `K_keep` AND avoids `A_slab(j, w₀) ∪ B_slab(j, w₀)`, where `K_keep` is
disjoint from the interior angle-square core `{|a|, |b| ≤ π - w₀/2, d ≥ 1/16, v = 0}`.
All diffeomorphisms are supported compactly inside `S.torusMap j '' W_big` (hence fix all other
handles pointwise!). -/
private lemma ft03c2b1b_clear_single_torus_core
    (orient : SmoothOrientation4D M) {K_obs K_S : Set M}
    {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    (j : Fin S.toThickened.genus)
    {W_big : Set Euc4} {inv_big : M → Euc4}
    (hWb_o : IsOpen W_big) (hMod_Wb : modelPuncturedTorus4D ⊆ W_big)
    (hWb_S : W_big ⊆ S.torusOpenDom j) (hWb_tor : W_big ⊆ torusThickOpenDom)
    (hFWb_o : IsOpen (S.torusMap j '' W_big))
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_big (S.torusMap j '' W_big))
    (hleft : ∀ z ∈ W_big, inv_big (S.torusMap j z) = z)
    (hright : ∀ y ∈ S.torusMap j '' W_big, S.torusMap j (inv_big y) = y)
    {K_keep : Set M} (hKk_cpt : IsCompact K_keep)
    {b_C : FramedDiskBoundary M K_obs}
    (hFWb_obs : Disjoint (S.torusMap j '' W_big) K_obs)
    (hFWb_bC : Disjoint (S.torusMap j '' W_big) (range b_C.map))
    (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    (hC_disj_Kk : Disjoint (range C.disc.core) K_keep)
    {w₀ : ℝ} (hw0 : 0 < w₀) (hw16 : w₀ < 1 / 16)
    (hC_disj_A : Disjoint (range C.disc.core) (p1bStep3_torusSlabA S j w₀))
    (hC_disj_B : Disjoint (range C.disc.core) (p1bStep3_torusSlabB S j w₀))
    (hKk_disj_sq : Disjoint K_keep
      (S.torusMap j '' (ft03c2b1b_torusSqMap ''
        {z : Euc4 | |(euc4ToEuc2Prod z).1 0| ≤ Real.pi - w₀ / 2 ∧
          |(euc4ToEuc2Prod z).1 1| ≤ Real.pi - w₀ / 2 ∧
          (1 / 16 : ℝ) ≤ ft03c2b1b_sqDist (euc4ToEuc2Prod z).1 ∧ (euc4ToEuc2Prod z).2 = 0}))) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ S.torusMap j '' W_big ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (K_keep ∪ S.torusMap j '' modelPuncturedTorusCore) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let Ω_S : Set M := S.torusMap j '' W_big
  have hΩS_o : IsOpen Ω_S := hFWb_o
  have hFWb_Ω : S.torusMap j '' W_big ⊆ Ω_S := Subset.rfl
  have hΩ_obs : Disjoint Ω_S K_obs := hFWb_obs
  have hΩ_bC : Disjoint Ω_S (range b_C.map) := hFWb_bC
  let F_sq : Euc4 → M := S.torusMap j ∘ ft03c2b1b_torusSqMap
  let inv_sq : M → Euc4 := ft03c2b1b_torusSqInv ∘ inv_big
  let U_sq : Set Euc4 :=
    {z : Euc4 | |(euc4ToEuc2Prod z).1 0| < Real.pi ∧ |(euc4ToEuc2Prod z).1 1| < Real.pi ∧
      ‖(euc4ToEuc2Prod z).2‖ < 2}
  have hUsq_o : IsOpen U_sq :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
     ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let W_sq : Set Euc4 := U_sq ∩ ft03c2b1b_torusSqMap ⁻¹' W_big
  have hWsq_o : IsOpen W_sq := hUsq_o.inter (hWb_o.preimage ft03c2b1b_contDiff_torusSqMap.continuous)
  have hFsq_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_sq W_sq :=
    ((S.contMDiffOn_torusMap j).mono hWb_S).comp ft03c2b1b_contDiff_torusSqMap.contMDiff.contMDiffOn fun _ hz => hz.2
  have hleft_sq : ∀ z ∈ W_sq, inv_sq (F_sq z) = z := fun z hz => by
    dsimp [inv_sq, F_sq]; rw [hleft _ hz.2]; exact ft03c2b1b_torusSq_leftInv hz.1.1 hz.1.2.1 hz.1.2.2
  have hVsq_o : IsOpen {w : Euc4 | w ∈ W_big ∧ -(torusThickInvTheta w) 0 < 1 ∧ -(torusThickInvPhi w) 0 < 1 ∧
      ‖torusThickInvV w‖ < 2} := by
    have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      (hθc.continuousOn.mono hWb_tor).neg).isOpen_inter_preimage hWb_o (isOpen_Iio (a := (1 : ℝ)))
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      (hφc.continuousOn.mono hWb_tor).neg).isOpen_inter_preimage hWb_o (isOpen_Iio (a := (1 : ℝ)))
    have h3 := (hvc.continuousOn.mono hWb_tor).norm.isOpen_inter_preimage hWb_o (isOpen_Iio (a := (2 : ℝ)))
    convert h1.inter (h2.inter h3) using 1; ext w
    constructor
    · rintro ⟨hw, hθ, hφ, hv⟩; exact ⟨⟨hw, hθ⟩, ⟨hw, hφ⟩, ⟨hw, hv⟩⟩
    · rintro ⟨⟨hw, hθ⟩, ⟨_, hφ⟩, ⟨_, hv⟩⟩; exact ⟨hw, hθ, hφ, hv⟩
  have hFsq_im : F_sq '' W_sq =
      (S.torusMap j '' W_big) ∩ inv_big ⁻¹' {w : Euc4 | w ∈ W_big ∧ -(torusThickInvTheta w) 0 < 1 ∧
        -(torusThickInvPhi w) 0 < 1 ∧ ‖torusThickInvV w‖ < 2} := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨ft03c2b1b_torusSqMap z, hz.2, rfl⟩, ?_⟩
      dsimp only [F_sq, Function.comp_apply]; rw [mem_preimage, hleft _ hz.2]
      have hθn : ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
      have hφn : ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
      have hi := ft03c2_torusThickInv_leftInverse hθn hφn hz.1.2.2
      refine ⟨hz.2, ?_, ?_, ?_⟩
      · dsimp [ft03c2b1b_torusSqMap]; rw [hi.1]
        simpa [rotAngle2D, torusBaseE0] using ft03c2b1b_neg_cos_lt_one hz.1.1
      · dsimp [ft03c2b1b_torusSqMap]; rw [hi.2.1]
        simpa [rotAngle2D, torusBaseE0] using ft03c2b1b_neg_cos_lt_one hz.1.2.1
      · dsimp [ft03c2b1b_torusSqMap]; rw [hi.2.2]; exact hz.1.2.2
    · rintro ⟨hyW, hwB, hθ1, hφ1, hvn2⟩
      let w := inv_big y
      have hdom := hWb_tor hwB
      have hang_lt (u : Euc2) : |torusUnitAngle (-u)| < Real.pi := by
        unfold torusUnitAngle; rw [abs_lt]
        exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (-(-u) 1 / (1 - (-u) 0))],
          by linarith [Real.arctan_lt_pi_div_two (-(-u) 1 / (1 - (-u) 0))]⟩
      refine ⟨ft03c2b1b_torusSqInv w, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · simpa [ft03c2b1b_torusSqInv, mkEuc2] using hang_lt _
      · simpa [ft03c2b1b_torusSqInv, mkEuc2] using hang_lt _
      · simpa [ft03c2b1b_torusSqInv] using hvn2
      · rw [mem_preimage, ft03c2b1b_torusSq_rightInv hdom hθ1 hφ1]; exact hwB
      · dsimp [F_sq]; rw [ft03c2b1b_torusSq_rightInv hdom hθ1 hφ1]; exact hright y hyW
  have hFWsq_o : IsOpen (F_sq '' W_sq) := by
    rw [hFsq_im]; exact hinv_cd.continuousOn.isOpen_inter_preimage hFWb_o hVsq_o
  have hinv_sq_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_sq (F_sq '' W_sq) := by
    have hcd1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ft03c2b1b_torusSqInv
        {w : Euc4 | w ∈ torusThickOpenDom ∧ -(torusThickInvTheta w) 0 < 1 ∧ -(torusThickInvPhi w) 0 < 1} :=
      ft03c2b1b_contDiffOn_torusSqInv.contMDiffOn
    refine hcd1.comp (hinv_cd.mono fun y hy => (hFsq_im ▸ hy).1) fun y hy => ?_
    have h2 := (hFsq_im ▸ hy).2; exact ⟨hWb_tor h2.1, h2.2.1, h2.2.2.1⟩
  have hright_sq : ∀ y ∈ F_sq '' W_sq, F_sq (inv_sq y) = y := fun y hy => by
    have h1 := hFsq_im ▸ hy
    dsimp [F_sq, inv_sq]
    rw [ft03c2b1b_torusSq_rightInv (hWb_tor h1.2.1) h1.2.2.1 h1.2.2.2.1, hright y h1.1]
  -- Step 1: Compactness gives `δ_p ∈ (0, 1/64)` so `K_sq_ext := {|a|,|b| ≤ π - w₀/2, d ≥ 1/16 - 2*δ_p}` lies in `W_sq` and avoids `K_keep`:
  let K_sq0 : Set Euc2 := {u : Euc2 | |u 0| ≤ Real.pi - w₀ / 2 ∧ |u 1| ≤ Real.pi - w₀ / 2 ∧ (1 / 16 : ℝ) ≤ ft03c2b1b_sqDist u}
  have hsqD_cont : Continuous ft03c2b1b_sqDist := by
    have heq : ft03c2b1b_sqDist = fun u => (2 - 2 * Real.cos (u 0)) + (2 - 2 * Real.cos (u 1)) := funext ft03c2b1b_sqDist_eq
    rw [heq]; fun_prop
  have hKsq0_cpt : IsCompact K_sq0 := by
    have hcl : IsClosed K_sq0 :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
       ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le continuous_const hsqD_cont))
    refine Metric.isCompact_of_isClosed_isBounded hcl (isBounded_iff_forall_norm_le.mpr ⟨2 * Real.pi, fun u hu => ?_⟩)
    have hsq : ‖u‖ ^ 2 ≤ (2 * Real.pi) ^ 2 := by
      rw [ft03c2b_euc2_norm_sq, ← sq_abs (u 0), ← sq_abs (u 1)]
      nlinarith [hu.1, hu.2.1, abs_nonneg (u 0), abs_nonneg (u 1), Real.pi_pos]
    nlinarith [norm_nonneg u, Real.pi_pos]
  let U_safe : Set Euc4 := W_sq ∩ F_sq ⁻¹' (Ω_S \ K_keep)
  have hUsafe_o : IsOpen U_safe := hFsq_cd.continuousOn.isOpen_inter_preimage hWsq_o (hΩS_o.sdiff hKk_cpt.isClosed)
  have hKsq0_sub : (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' K_sq0 ⊆ U_safe := by
    rintro _ ⟨u, hu, rfl⟩
    have hzW : euc2ProdToEuc4 (u, 0) ∈ W_sq := by
      refine ⟨⟨by simp; linarith [hu.1], by simp; linarith [hu.2.1], by simp⟩, hMod_Wb ?_⟩
      exact ⟨((⟨rotAngle2D (u 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0])⟩,
        ⟨rotAngle2D (u 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0])⟩),
        ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hu.2.2, trivial⟩, by simp [ft03c2b1b_torusSqMap]⟩
    refine ⟨hzW, hFWb_Ω ⟨_, hzW.2, rfl⟩, fun hKk => disjoint_left.mp hKk_disj_sq hKk ?_⟩
    exact ⟨_, ⟨euc2ProdToEuc4 (u, 0), ⟨by simpa using hu.1, by simpa using hu.2.1, by simpa using hu.2.2, by simp⟩, rfl⟩, rfl⟩
  have hKsq0_4_cpt : IsCompact ((fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' K_sq0) :=
    hKsq0_cpt.image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨η_sq, hηsq0, hηsq_sub⟩ := hKsq0_4_cpt.exists_thickening_subset_open hUsafe_o hKsq0_sub
  -- Pick `δ_p ∈ (0, 1/64)` such that any `u` with `|u 0|, |u 1| ≤ π - w₀/2` and `1/16 - 2*δ_p ≤ d(u)` has `dist(u, K_sq0) < η_sq`:
  have hδp_ex : ∃ δ_p ∈ Ioo (0 : ℝ) (1 / 64), ∀ u : Euc2,
      |u 0| ≤ Real.pi - w₀ / 2 → |u 1| ≤ Real.pi - w₀ / 2 → (1 / 16 : ℝ) - 2 * δ_p ≤ ft03c2b1b_sqDist u →
      euc2ProdToEuc4 (u, 0) ∈ U_safe := by
    let B_box : Set Euc2 := {u : Euc2 | |u 0| ≤ Real.pi - w₀ / 2 ∧ |u 1| ≤ Real.pi - w₀ / 2}
    have hBbox_cpt : IsCompact B_box := by
      have hcl : IsClosed B_box :=
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
         (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
      refine Metric.isCompact_of_isClosed_isBounded hcl (isBounded_iff_forall_norm_le.mpr ⟨2 * Real.pi, fun u hu => ?_⟩)
      have hsq : ‖u‖ ^ 2 ≤ (2 * Real.pi) ^ 2 := by
        rw [ft03c2b_euc2_norm_sq, ← sq_abs (u 0), ← sq_abs (u 1)]
        nlinarith [hu.1, hu.2, abs_nonneg (u 0), abs_nonneg (u 1), Real.pi_pos]
      nlinarith [norm_nonneg u, Real.pi_pos]
    let K_bad : Set Euc2 := B_box \ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) ⁻¹' U_safe
    have hKbad_cpt : IsCompact K_bad :=
      hBbox_cpt.diff (hUsafe_o.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
    by_cases hne : K_bad.Nonempty
    · obtain ⟨u_m, hum_mem, hum_max⟩ := hKbad_cpt.exists_isMaxOn hne hsqD_cont.continuousOn
      have hlt : ft03c2b1b_sqDist u_m < 1 / 16 := by
        by_contra hge; push Not at hge
        exact hum_mem.2 (hKsq0_sub ⟨u_m, ⟨hum_mem.1.1, hum_mem.1.2, hge⟩, rfl⟩)
      let δ_p : ℝ := min (1 / 128) ((1 / 16 - ft03c2b1b_sqDist u_m) / 4)
      refine ⟨δ_p, ⟨lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num)⟩,
        fun u hu0 hu1 hdu => ?_⟩
      by_contra hnot
      have hle : ft03c2b1b_sqDist u ≤ ft03c2b1b_sqDist u_m := hum_max ⟨⟨hu0, hu1⟩, hnot⟩
      have : δ_p ≤ (1 / 16 - ft03c2b1b_sqDist u_m) / 4 := min_le_right _ _
      linarith
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 128, ⟨by norm_num, by norm_num⟩, fun u hu0 hu1 _ => ?_⟩
      by_contra hnot
      have : u ∈ K_bad := ⟨⟨hu0, hu1⟩, hnot⟩
      rw [hne] at this; exact this
  obtain ⟨δ_p, ⟨hδp0, hδp64⟩, hδp_ok⟩ := hδp_ex
  -- Step 2: Localized ambient transversality of `C` against `F_sq (u, 0)` on `K_sq_ext := {|a|,|b| ≤ π - w₀/2, d ≥ 1/16 - 2*δ_p}`!
  let K_sq_ext : Set Euc2 := {u : Euc2 | |u 0| ≤ Real.pi - w₀ / 2 ∧ |u 1| ≤ Real.pi - w₀ / 2 ∧
    (1 / 16 : ℝ) - 2 * δ_p ≤ ft03c2b1b_sqDist u}
  have hKsqe_cpt : IsCompact K_sq_ext := by
    have hcl : IsClosed K_sq_ext :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
       ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le continuous_const hsqD_cont))
    refine Metric.isCompact_of_isClosed_isBounded hcl (isBounded_iff_forall_norm_le.mpr ⟨2 * Real.pi, fun u hu => ?_⟩)
    have hsq : ‖u‖ ^ 2 ≤ (2 * Real.pi) ^ 2 := by
      rw [ft03c2b_euc2_norm_sq, ← sq_abs (u 0), ← sq_abs (u 1)]
      nlinarith [hu.1, hu.2.1, abs_nonneg (u 0), abs_nonneg (u 1), Real.pi_pos]
    nlinarith [norm_nonneg u, Real.pi_pos]
  let U_sq_ext : Set Euc2 := (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) ⁻¹' U_safe
  have hUsqe_o : IsOpen U_sq_ext := hUsafe_o.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hKsqe_sub : K_sq_ext ⊆ U_sq_ext := fun u hu => hδp_ok u hu.1 hu.2.1 hu.2.2
  let Q_sq : Fin 1 → Euc2 → M := fun _ u => F_sq (euc2ProdToEuc4 (u, 0))
  have hQsq_sm : ∀ q : Fin 1, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (Q_sq q) U_sq_ext := fun _ =>
    hFsq_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
      fun _ hu => hu.1
  have hC_cpt : IsCompact (range C.disc.core) := isCompact_range C.disc.core.continuous
  let K_avoid₀ : Set M := K_keep ∪ p1bStep3_torusSlabA S j w₀ ∪ p1bStep3_torusSlabB S j w₀
  have hKavoid_cpt : IsCompact K_avoid₀ :=
    (hKk_cpt.union (p1bStep3_torusSlabA_isCompact_and_sub S j hw0.le (by linarith)).1).union
      (p1bStep3_torusSlabB_isCompact_and_sub S j hw0.le (by linarith)).1
  have hC_disj_avoid₀ : Disjoint (range C.disc.core) K_avoid₀ :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hC_disj_Kk, hC_disj_A⟩, hC_disj_B⟩
  obtain ⟨δ_c0, hδc0, hδc_sub⟩ := hC_cpt.exists_thickening_subset_open hKavoid_cpt.isClosed.isOpen_compl
    (disjoint_left.mp hC_disj_avoid₀)
  have hα_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C.disc) Set.univ :=
    (C.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  have hHit_Ω : discCoreMap4D C.disc '' ClosedD2 ∩ (⋃ q : Fin 1, Q_sq q '' K_sq_ext) ⊆ Ω_S \ K_keep := by
    rintro y ⟨_, hyQ⟩; rcases mem_iUnion.mp hyQ with ⟨_, u, hu, rfl⟩; exact (hKsqe_sub hu).2
  obtain ⟨K_tr, Φ_tr, hKtr_cpt, hKtr_sub, hΦtr_out, hΦtr_dist, hTr⟩ :=
    p1bStep3_ambient_transverse_localize_4d (isCompact_closedBall (0 : Euc2) 1) isOpen_univ (subset_univ _) hα_sm
      (fun _ => hKsqe_cpt) (fun _ => hUsqe_o) (fun _ => hKsqe_sub) hQsq_sm
      (hΩS_o.sdiff hKk_cpt.isClosed) hHit_Ω hδc0
  obtain ⟨C₁, hFr₁, hCo₁, hCopt₁, hG₁, hsi₁, hgm₁⟩ :=
    ft03c2b1b_apply_compact_diffeo orient C hGen hKtr_cpt (hKtr_sub.trans sdiff_subset) hΩ_obs hΩ_bC Φ_tr hΦtr_out
  have hC₁_disj_avoid₀ : Disjoint (range C₁.disc.core) K_avoid₀ := by
    rw [hCo₁, disjoint_left]; rintro _ ⟨y, hy, rfl⟩
    exact hδc_sub (Metric.mem_thickening_iff.mpr ⟨y, hy, hΦtr_dist y⟩)
  have hC₁_disj_Kk : Disjoint (range C₁.disc.core) K_keep :=
    hC₁_disj_avoid₀.mono_right (subset_union_left.trans subset_union_left)
  have hC₁_disj_A : Disjoint (range C₁.disc.core) (p1bStep3_torusSlabA S j w₀) :=
    hC₁_disj_avoid₀.mono_right (subset_union_right.trans subset_union_left)
  have hC₁_disj_B : Disjoint (range C₁.disc.core) (p1bStep3_torusSlabB S j w₀) :=
    hC₁_disj_avoid₀.mono_right subset_union_right
  -- Finiteness of `H_all := {u ∈ K_sq_ext | Q_sq 0 u ∈ range C₁.disc.core}` via `finite_manifold_transverse_intersections`:
  have hPairs_fin : {pq : Euc2 × Euc2 | pq.1 ∈ ClosedD2 ∧ pq.2 ∈ K_sq_ext ∧
      discCoreMap4D C₁.disc pq.1 = Q_sq 0 pq.2}.Finite := by
    have hα₁_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₁.disc) Set.univ :=
      (C₁.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
    have htr₁ : ∀ x ∈ ClosedD2, ∀ w ∈ K_sq_ext,
        IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (Q_sq 0) x w := fun x hx w hw => by
      have heq : discCoreMap4D C₁.disc = Φ_tr ∘ discCoreMap4D C.disc := funext hCopt₁
      rw [heq]; exact hTr 0 x hx w hw
    exact finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
      (isCompact_closedBall 0 1) isOpen_univ (subset_univ _) hα₁_sm
      hKsqe_cpt hUsqe_o hKsqe_sub (hQsq_sm 0) htr₁
  let H_all : Set Euc2 := {u : Euc2 | u ∈ K_sq_ext ∧ Q_sq 0 u ∈ range C₁.disc.core}
  have hHall_fin : H_all.Finite := (hPairs_fin.image Prod.snd).subset fun u ⟨hu, v, hv⟩ =>
    ⟨(v.1, u), ⟨v.2, hu, (discCoreMap4D_eq_core C₁.disc v).trans hv⟩, rfl⟩
  -- Every torus-core hit of `C₁` corresponds to a point in `H_all` with `|u 0|, |u 1| < π - w₀/2` and `1/16 ≤ d(u)`:
  let T_core : Set M := S.torusMap j '' modelPuncturedTorusCore
  have hTorCore_sub_Hall : ∀ y ∈ range C₁.disc.core ∩ T_core,
      ∃ u ∈ H_all, |u 0| < Real.pi - w₀ / 2 ∧ |u 1| < Real.pi - w₀ / 2 ∧
        (1 / 16 : ℝ) ≤ ft03c2b1b_sqDist u ∧ Q_sq 0 u = y := by
    rintro y ⟨hyC, _, ⟨⟨θ, φ⟩, hd_ge, rfl⟩, rfl⟩
    have hθn : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφn : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hnotA : ¬(φ.1 0 < 1 ∧ |torusUnitAngle φ.1| ≤ w₀) := fun ⟨h1, h2⟩ =>
      disjoint_left.mp hC₁_disj_A hyC ⟨torusThickMap θ.1 φ.1 0,
        ⟨θ.1, φ.1, 0, hθn, hφn, h1, h2, by simp [hw0.le], by simp, by simp, rfl⟩, rfl⟩
    have hnotB : ¬(θ.1 0 < 1 ∧ |torusUnitAngle θ.1| ≤ w₀) := fun ⟨h1, h2⟩ =>
      disjoint_left.mp hC₁_disj_B hyC ⟨torusThickMap θ.1 φ.1 0,
        ⟨θ.1, φ.1, 0, hθn, hφn, h1, h2, by simp [hw0.le], by simp, by simp, rfl⟩, rfl⟩
    obtain ⟨hθ1, hθ_ang⟩ := ft03c2b1b_angle_of_not_slab hθn hw0 (by linarith) hnotB
    obtain ⟨hφ1, hφ_ang⟩ := ft03c2b1b_angle_of_not_slab hφn hw0 (by linarith) hnotA
    let u : Euc2 := mkEuc2 (torusUnitAngle (-θ.1)) (torusUnitAngle (-φ.1))
    have hrotθ : rotAngle2D (u 0) torusBaseE0 = θ.1 := by
      have h := rotAngle2D_torusUnitAngle (θ := -θ.1) (by rwa [norm_neg]) (by simpa using hθ1)
      rw [← ft03c2b1b_neg_rotAngle2D_base] at h; simpa [u, mkEuc2] using neg_inj.mp h
    have hrotφ : rotAngle2D (u 1) torusBaseE0 = φ.1 := by
      have h := rotAngle2D_torusUnitAngle (θ := -φ.1) (by rwa [norm_neg]) (by simpa using hφ1)
      rw [← ft03c2b1b_neg_rotAngle2D_base] at h; simpa [u, mkEuc2] using neg_inj.mp h
    have hdu : (1 / 16 : ℝ) ≤ ft03c2b1b_sqDist u := by dsimp [ft03c2b1b_sqDist]; rw [hrotθ, hrotφ]; exact hd_ge
    have hQeq : Q_sq 0 u = S.torusMap j (torusThickMap θ.1 φ.1 0) := by
      dsimp [Q_sq, F_sq, ft03c2b1b_torusSqMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hrotθ, hrotφ]
    refine ⟨u, ⟨⟨by simpa [u, mkEuc2] using hθ_ang.le, by simpa [u, mkEuc2] using hφ_ang.le, by linarith⟩,
      hQeq.symm ▸ hyC⟩, by simpa [u, mkEuc2] using hθ_ang, by simpa [u, mkEuc2] using hφ_ang, hdu, hQeq⟩
  -- Step 3: Inductively clear the finite set `range C₁.disc.core ∩ T_core`!
  have hHits_fin : (range C₁.disc.core ∩ T_core).Finite :=
    (hHall_fin.image (Q_sq 0)).subset fun y hy => by
      obtain ⟨u, hu, _, _, _, rfl⟩ := hTorCore_sub_Hall y hy; exact ⟨u, hu, rfl⟩
  suffices hElim : ∀ (n : ℕ) (C_c : SmoothCap4D b_C) (H_cur : Set Euc2),
      P1BStep2GenericCap orient C_c →
      Disjoint (range C_c.disc.core) K_keep →
      range C_c.disc.core ∩ T_core ⊆ range C₁.disc.core ∩ T_core →
      H_cur.Finite →
      {u : Euc2 | u ∈ K_sq_ext ∧ Q_sq 0 u ∈ range C_c.disc.core} ⊆ H_cur →
      (range C_c.disc.core ∩ T_core).ncard ≤ n →
      ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M) (C_out : SmoothCap4D b_C),
        IsCompact K_s ∧ K_s ⊆ Ω_S ∧ (∀ x ∉ K_s, Φ x = x) ∧
        range C_out.disc.framing = Φ '' range C_c.disc.framing ∧
        range C_out.disc.core = Φ '' range C_c.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_out.disc u = Φ (discCoreMap4D C_c.disc u)) ∧
        P1BStep2GenericCap orient C_out ∧
        discSelfInterSignSum orient C_out.disc = discSelfInterSignSum orient C_c.disc ∧
        ((C_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_c.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_out.disc.core) (K_keep ∪ T_core) by
    obtain ⟨K_s, Φ_s, C₂, hKs_cpt, hKs_sub, hΦs_out, hFr₂, hCo₂, hCopt₂, hG₂, hsi₂, hgm₂, hD₂⟩ :=
      hElim (range C₁.disc.core ∩ T_core).ncard C₁ H_all hG₁ hC₁_disj_Kk Subset.rfl hHall_fin Subset.rfl le_rfl
    refine ⟨K_tr ∪ K_s, Φ_tr.trans Φ_s, C₂, hKtr_cpt.union hKs_cpt,
      union_subset (hKtr_sub.trans sdiff_subset) hKs_sub,
      fun x hx => by change Φ_s (Φ_tr x) = x; rw [hΦtr_out x (fun h => hx (Or.inl h)), hΦs_out x (fun h => hx (Or.inr h))],
      by rw [hFr₂, hFr₁, ← image_comp]; rfl,
      by rw [hCo₂, hCo₁, ← image_comp]; rfl,
      fun u => by change discCoreMap4D C₂.disc u = Φ_s (Φ_tr (discCoreMap4D C.disc u)); rw [hCopt₂, hCopt₁],
      hG₂, hsi₂.trans hsi₁, hgm₂.trans hgm₁, hD₂⟩
  intro n; induction n with
  | zero =>
    intro C_c _ hGc hDK hSub1 _ _ hnc
    have hfin : (range C_c.disc.core ∩ T_core).Finite := hHits_fin.subset hSub1
    have hemp : range C_c.disc.core ∩ T_core = ∅ := (Set.ncard_eq_zero hfin).mp (Nat.eq_zero_of_le_zero hnc)
    refine ⟨∅, SmoothDiffeo4D.refl M, C_c, isCompact_empty, empty_subset _, fun _ _ => rfl,
      by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hGc, rfl, EventuallyEq.rfl,
      disjoint_union_right.mpr ⟨hDK, disjoint_iff_inter_eq_empty.mpr hemp⟩⟩
  | succ m ih =>
    intro C_c H_cur hGc hDK hSub1 hHfin hHsub hnc
    have hfin : (range C_c.disc.core ∩ T_core).Finite := hHits_fin.subset hSub1
    by_cases hemp : range C_c.disc.core ∩ T_core = ∅
    · refine ⟨∅, SmoothDiffeo4D.refl M, C_c, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hGc, rfl, EventuallyEq.rfl,
        disjoint_union_right.mpr ⟨hDK, disjoint_iff_inter_eq_empty.mpr hemp⟩⟩
    · obtain ⟨p, hpC, hpT⟩ := nonempty_iff_ne_empty.mpr hemp
      obtain ⟨p₀, _, hp0a, hp0b, hp0d, hQp0⟩ := hTorCore_sub_Hall p (hSub1 ⟨hpC, hpT⟩)
      let U_ok : Set Euc2 := U_sq_ext ∩
        {u : Euc2 | |u 0| < Real.pi - w₀ / 2 ∧ |u 1| < Real.pi - w₀ / 2 ∧
          (1 / 16 : ℝ) - 2 * δ_p < ft03c2b1b_sqDist u}
      have hUok_o : IsOpen U_ok := hUsqe_o.inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
         ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const).inter
          (isOpen_lt continuous_const hsqD_cont)))
      have hRay_ok : ∀ s ∈ Icc (0 : ℝ) 1, (1 / 16 : ℝ) - 2 * (δ_p / 2) ≤ ft03c2b1b_sqDist ((1 - s) • p₀) →
          (1 - s) • p₀ ∈ U_ok := fun s hs hds => by
        have ha' : |((1 - s) • p₀) 0| < Real.pi - w₀ / 2 := by
          simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          nlinarith [hs.1, hs.2, abs_nonneg (p₀ 0)]
        have hb' : |((1 - s) • p₀) 1| < Real.pi - w₀ / 2 := by
          simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          nlinarith [hs.1, hs.2, abs_nonneg (p₀ 1)]
        exact ⟨hδp_ok _ ha'.le hb'.le (by linarith), ha', hb', by linarith⟩
      have hHdiff_fin : (H_cur \ {p₀}).Finite := hHfin.subset sdiff_subset
      obtain ⟨γ, hγ_cd, hγ0, hγ1_lt, hγ_inj, hγ_imm, hγ_Uok, hγ_disjB⟩ :=
        ft03c2b1b_exists_radial_inward_arc_avoiding_fin (by linarith) (by linarith) hp0d
          (half_pos hδp0) (by linarith) hUok_o hRay_ok hHdiff_fin (fun h => h.2 rfl)
      let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
      have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
      have hB_cl : IsClosed (H_cur \ {p₀}) := hHdiff_fin.isClosed
      let U_tube_2 : Set Euc2 := U_ok \ (H_cur \ {p₀})
      have hUt2_o : IsOpen U_tube_2 := hUok_o.sdiff hB_cl
      have hΓ_sub_t2 : Γ ⊆ U_tube_2 := fun u hu => ⟨hγ_Uok hu, disjoint_left.mp hγ_disjB hu⟩
      obtain ⟨η_1, hη10, hη1_sub⟩ := hΓ_cpt.exists_thickening_subset_open hUt2_o hΓ_sub_t2
      have hΓ4_cpt : IsCompact ((fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' Γ) :=
        hΓ_cpt.image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
      have hΓ4_sub : (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' Γ ⊆ U_safe := by
        rintro _ ⟨u, hu, rfl⟩; exact (hγ_Uok hu).1
      obtain ⟨η_2, hη20, hη2_sub⟩ := hΓ4_cpt.exists_thickening_subset_open hUsafe_o hΓ4_sub
      let η_arc : ℝ := min (η_1 / 2) (η_2 / 4)
      let r_out : ℝ := min (1 / 4) (η_2 / 4)
      have hηarc0 : 0 < η_arc := lt_min (by positivity) (by positivity)
      have hrout0 : 0 < r_out := lt_min (by norm_num) (by positivity)
      let U_arc : Set Euc2 := Metric.thickening η_arc Γ
      have hUarc_o : IsOpen U_arc := Metric.isOpen_thickening
      have hΓ_Uarc : Γ ⊆ U_arc := Metric.self_subset_thickening hηarc0 Γ
      let K_arc : Set Euc2 := Metric.cthickening η_arc Γ
      have hKarc_cpt : IsCompact K_arc :=
        Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
          (hΓ_cpt.isBounded.cthickening)
      have hKarc_sub : K_arc ⊆ U_tube_2 :=
        (Metric.cthickening_subset_thickening' hη10 (by linarith [min_le_left (η_1 / 2) (η_2 / 4)] : η_arc < η_1) Γ).trans hη1_sub
      have hBox_Usafe : ∀ u ∈ K_arc, ∀ w : Euc2, ‖w‖ ≤ r_out → euc2ProdToEuc4 (u, w) ∈ U_safe := fun u hu w hw => by
        obtain ⟨u₀, hu₀, hdu⟩ := Metric.mem_thickening_iff.mp
          (Metric.cthickening_subset_thickening' (half_pos hη20) (by linarith [min_le_right (η_1 / 2) (η_2 / 4)] : η_arc < η_2 / 2) Γ hu)
        apply hη2_sub
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₀, 0), ⟨u₀, hu₀, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u₀, 0)‖ ^ 2 = ‖u - u₀‖ ^ 2 + ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]
          simp [euc2ProdToEuc4, mkEuc4]; ring
        have hdu' : ‖u - u₀‖ < η_2 / 2 := by simpa [dist_eq_norm] using hdu
        have hw' : ‖w‖ ≤ η_2 / 4 := hw.trans (min_le_right _ _)
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u₀, 0)), norm_nonneg (u - u₀), norm_nonneg w]
      have hγW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out → euc2ProdToEuc4 (γ t, w) ∈ W_sq :=
        fun t ht w hw => (hBox_Usafe (γ t) (Metric.thickening_subset_cthickening _ _ (hΓ_Uarc ⟨t, ht, rfl⟩)) w hw).1
      let L_s : Set M := F_sq '' {z : Euc4 | z ∈ W_sq ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
      let Q_s : Set M := F_sq '' {z : Euc4 | z ∈ W_sq ∧ (euc4ToEuc2Prod z).2 = 0}
      let K_L : Set M := F_sq '' (euc2ProdToEuc4 '' (K_arc ×ˢ closedBall (0 : Euc2) r_out))
      have hKL_cpt : IsCompact K_L :=
        ((hKarc_cpt.prod (isCompact_closedBall 0 r_out)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
          (hFsq_cd.continuousOn.mono fun _ ⟨⟨u, w⟩, ⟨hu, hw⟩, hEq⟩ => hEq ▸ (hBox_Usafe u hu w (mem_closedBall_zero_iff.mp hw)).1)
      have hKL_safe : K_L ⊆ Ω_S \ K_keep := by
        rintro _ ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
        exact (hBox_Usafe u hu w (mem_closedBall_zero_iff.mp hw)).2
      have hLs_KL : L_s ⊆ K_L := by
        rintro _ ⟨z, ⟨_, hu, hw⟩, rfl⟩
        exact ⟨z, ⟨euc4ToEuc2Prod z, ⟨Metric.thickening_subset_cthickening _ _ hu,
          mem_closedBall_zero_iff.mpr hw.le⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩, rfl⟩
      have hTQ : T_core ∩ L_s ⊆ Q_s := by
        rintro y ⟨⟨_, ⟨⟨θ, φ⟩, hd_ge, rfl⟩, hEq1⟩, z, ⟨hzW, _, _⟩, hEq2⟩
        have hz_eq : ft03c2b1b_torusSqMap z = torusThickMap θ.1 φ.1 0 := by
          have h1 := hleft (ft03c2b1b_torusSqMap z) hzW.2
          have h2 := hleft (torusThickMap θ.1 φ.1 0) (hMod_Wb ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hd_ge, trivial⟩, rfl⟩)
          exact h1.symm.trans ((congrArg inv_big (hEq2.trans hEq1.symm)).trans h2)
        have hi1 := ft03c2_torusThickInv_leftInverse
          (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0] : ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0‖ = 1)
          (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0] : ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0‖ = 1)
          hzW.1.2.2
        have hi2 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (by simp : ‖(0 : Euc2)‖ < 2)
        have hv0 : (euc4ToEuc2Prod z).2 = 0 := by
          rw [← hi1.2.2]; change torusThickInvV (ft03c2b1b_torusSqMap z) = 0; rw [hz_eq, hi2.2.2]
        exact ⟨z, ⟨hzW, hv0⟩, hEq2⟩
      have hAone : range C_c.disc.core ∩ L_s ∩ Q_s ⊆ {p} := by
        rintro y ⟨⟨hyC, z₁, ⟨hz₁W, hu₁, _⟩, rfl⟩, z₂, ⟨hz₂W, hv₂⟩, hEq⟩
        have hz_eq : z₁ = z₂ := (hleft_sq z₁ hz₁W).symm.trans ((congrArg inv_sq hEq.symm).trans (hleft_sq z₂ hz₂W))
        subst hz_eq
        have hu₁_ok := hKarc_sub (Metric.thickening_subset_cthickening _ _ hu₁)
        have hz₁_eq : z₁ = euc2ProdToEuc4 ((euc4ToEuc2Prod z₁).1, 0) := by
          rw [← hv₂, euc2ProdToEuc4_euc4ToEuc2Prod]
        have hu_in_H : (euc4ToEuc2Prod z₁).1 ∈ H_cur :=
          hHsub ⟨⟨hu₁_ok.1.2.1.le, hu₁_ok.1.2.2.1.le, hu₁_ok.1.2.2.2.le⟩, by
            dsimp [Q_sq]; rw [← hz₁_eq]; exact hyC⟩
        have hu_eq : (euc4ToEuc2Prod z₁).1 = p₀ := by
          by_contra hne; exact hu₁_ok.2 ⟨hu_in_H, hne⟩
        rw [mem_singleton_iff, hz₁_eq, hu_eq]; exact hQp0
      have hp_eq : F_sq (euc2ProdToEuc4 (γ 0, 0)) = p := by rw [hγ0]; exact hQp0
      have hqout : F_sq (euc2ProdToEuc4 (γ 1, 0)) ∉ T_core := by
        rintro ⟨_, ⟨⟨θ, φ⟩, hd_ge, rfl⟩, hEq⟩
        have hz1W : euc2ProdToEuc4 (γ 1, 0) ∈ W_sq := hγW 1 (by simp) 0 (by simpa using hrout0.le)
        have hz_eq : ft03c2b1b_torusSqMap (euc2ProdToEuc4 (γ 1, 0)) = torusThickMap θ.1 φ.1 0 := by
          have h1 := hleft _ hz1W.2
          have h2 := hleft (torusThickMap θ.1 φ.1 0) (hMod_Wb ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hd_ge, trivial⟩, rfl⟩)
          exact h1.symm.trans ((congrArg inv_big hEq.symm).trans h2)
        have hi1 := ft03c2_torusThickInv_leftInverse
          (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0] : ‖rotAngle2D (γ 1 0) torusBaseE0‖ = 1)
          (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0] : ‖rotAngle2D (γ 1 1) torusBaseE0‖ = 1)
          (by norm_num : ‖(0 : Euc2)‖ < 2)
        have hi2 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (by simp : ‖(0 : Euc2)‖ < 2)
        have hθ_eq : rotAngle2D (γ 1 0) torusBaseE0 = θ.1 := by
          rw [← hi1.1, ← hi2.1]; exact congrArg torusThickInvTheta (by simpa [ft03c2b1b_torusSqMap] using hz_eq)
        have hφ_eq : rotAngle2D (γ 1 1) torusBaseE0 = φ.1 := by
          rw [← hi1.2.1, ← hi2.2.1]; exact congrArg torusThickInvPhi (by simpa [ft03c2b1b_torusSqMap] using hz_eq)
        have hge : (1 / 16 : ℝ) ≤ ft03c2b1b_sqDist (γ 1) := by dsimp [ft03c2b1b_sqDist]; rw [hθ_eq, hφ_eq]; exact hd_ge
        linarith
      obtain ⟨Φ₁, hΦ₁_out, _, _, _, hInter₁, hQsub₁⟩ :=
        ft03c2b1b_singleCrossing_pushDown_with_pres hWsq_o hFWsq_o hFsq_cd hinv_sq_cd hleft_sq hright_sq
          hγ_cd hγ_inj hγ_imm (half_pos hrout0) (half_lt_self hrout0) hγW hUarc_o hΓ_Uarc
          (range C_c.disc.core) T_core K_keep Ω_S
          (by rw [hp_eq]; exact ⟨hpC, hpT⟩) hTQ (by rw [hp_eq]; exact hAone) hqout
          (disjoint_left.mpr fun x hxL => (hKL_safe (hLs_KL hxL)).2) (hLs_KL.trans (hKL_safe.trans sdiff_subset))
      have hΦ₁_KL : ∀ x ∉ K_L, Φ₁ x = x := fun x hx => hΦ₁_out x (fun h => hx (hLs_KL h))
      obtain ⟨C_n, hFr_n, hCo_n, hCopt_n, hG_n, hsi_n, hgm_n⟩ :=
        ft03c2b1b_apply_compact_diffeo orient C_c hGc hKL_cpt (hKL_safe.trans sdiff_subset) hΩ_obs hΩ_bC Φ₁ hΦ₁_KL
      have hCn_DK : Disjoint (range C_n.disc.core) K_keep := by
        rw [hCo_n, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKk
        by_cases hyK : y ∈ K_L
        · have hΦK : Φ₁ y ∈ K_L := by
            by_contra hnot; exact hnot ((Φ₁.injective (hΦ₁_KL _ hnot)).symm ▸ hyK)
          exact (hKL_safe hΦK).2 hKk
        · rw [hΦ₁_KL y hyK] at hKk; exact disjoint_left.mp hDK hy hKk
      have hCn_inter : range C_n.disc.core ∩ T_core = (range C_c.disc.core ∩ T_core) \ {p} := by
        rw [hCo_n, ← hp_eq]; exact hInter₁
      have hCn_sub1 : range C_n.disc.core ∩ T_core ⊆ range C₁.disc.core ∩ T_core := by
        rw [hCn_inter]; exact sdiff_subset.trans hSub1
      have hCn_Hsub : {u : Euc2 | u ∈ K_sq_ext ∧ Q_sq 0 u ∈ range C_n.disc.core} ⊆ insert (γ 1) H_cur := by
        intro u ⟨huK, huC⟩
        rw [hCo_n] at huC
        have huQ : Q_sq 0 u ∈ Q_s := ⟨euc2ProdToEuc4 (u, 0), ⟨(hKsqe_sub huK).1, by simp⟩, rfl⟩
        rcases hQsub₁ ⟨huC, huQ⟩ with hq | ⟨hC, _⟩
        · left
          have h1 : euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (γ 1, 0) :=
            (hleft_sq _ (hKsqe_sub huK).1).symm.trans
              ((congrArg inv_sq hq).trans (hleft_sq _ (hγW 1 (by simp) 0 (by simpa using hrout0.le))))
          have h2 := congrArg (fun z => (euc4ToEuc2Prod z).1) h1
          simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using h2
        · exact Or.inr (hHsub ⟨huK, hC⟩)
      have hCn_nc : (range C_n.disc.core ∩ T_core).ncard ≤ m := by
        have hpM : p ∈ range C_c.disc.core ∩ T_core := ⟨hpC, hpT⟩
        rw [hCn_inter, Set.ncard_sdiff_singleton_of_mem hpM]; omega
      obtain ⟨K_r, Φ_r, C_out, hKr_cpt, hKr_sub, hΦr_out, hFr_r, hCo_r, hCopt_r, hG_r, hsi_r, hgm_r, hD_r⟩ :=
        ih C_n (insert (γ 1) H_cur) hG_n hCn_DK hCn_sub1 (hHfin.insert _) hCn_Hsub hCn_nc
      refine ⟨K_L ∪ K_r, Φ₁.trans Φ_r, C_out, hKL_cpt.union hKr_cpt,
        union_subset (hKL_safe.trans sdiff_subset) hKr_sub,
        fun x hx => by change Φ_r (Φ₁ x) = x; rw [hΦ₁_KL x (fun h => hx (Or.inl h)), hΦr_out x (fun h => hx (Or.inr h))],
        by rw [hFr_r, hFr_n, ← image_comp]; rfl,
        by rw [hCo_r, hCo_n, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_out.disc u = Φ_r (Φ₁ (discCoreMap4D C_c.disc u)); rw [hCopt_r, hCopt_n],
        hG_r, hsi_r.trans hsi_n, hgm_r.trans hgm_n, hD_r⟩

/-! ## Section 3 — Clearing the Punctured Base Core (`S.baseMap`) via `exists_puncturedBase_arc_to_boundary` -/

private lemma ft03c2b1b_boundaryS1_infinite : (BoundaryS1 : Set Euc2).Infinite := by
  have hinj : InjOn (fun t : ℝ => rotAngle2D t torusBaseE0) (Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have hc : Real.cos t₁ = Real.cos t₂ := by
      have := congrArg (fun x : Euc2 => x 0) hEq; simpa [rotAngle2D, torusBaseE0] using this
    exact Real.strictAntiOn_cos.injOn ⟨ht₁.1.le, by linarith [ht₁.2, Real.pi_gt_three]⟩
      ⟨ht₂.1.le, by linarith [ht₂.2, Real.pi_gt_three]⟩ hc
  refine ((Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).image hinj).mono ?_
  rintro _ ⟨t, _, rfl⟩; exact mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0])

private lemma ft03c2b1b_puncture_center_and_radius_lt_quarter {g : ℕ} (hg : 1 ≤ g) (j : Fin g) :
    ‖punctureCenter g j‖ < 1 / 4 ∧ punctureRadius g < 1 / 4 := by
  have hρ0 : 0 < punctureRadius g := punctureRadius_pos hg
  have hc : ‖punctureCenter g j‖ < 1 / 4 :=
    punctureBall_norm_lt_quarter hg j (by rw [sub_self, norm_zero]; exact hρ0.le)
  have hplus : ‖punctureCenter g j + punctureRadius g • torusBaseE0‖ < 1 / 4 :=
    punctureBall_norm_lt_quarter hg j (by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le, ft03c2_norm_torusBaseE0, mul_one])
  have hminus : ‖punctureCenter g j - punctureRadius g • torusBaseE0‖ < 1 / 4 :=
    punctureBall_norm_lt_quarter hg j (by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hρ0.le, ft03c2_norm_torusBaseE0, mul_one])
  have hdiff : (punctureCenter g j + punctureRadius g • torusBaseE0) -
      (punctureCenter g j - punctureRadius g • torusBaseE0) = (2 * punctureRadius g) • torusBaseE0 := by
    rw [mul_smul, two_smul]; abel
  have h2ρ : 2 * punctureRadius g < 1 / 2 := by
    have h1 : ‖(2 * punctureRadius g) • torusBaseE0‖ = 2 * punctureRadius g := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ft03c2_norm_torusBaseE0, mul_one]
    have h2 := norm_sub_le (punctureCenter g j + punctureRadius g • torusBaseE0)
      (punctureCenter g j - punctureRadius g • torusBaseE0)
    rw [hdiff, h1] at h2; linarith
  exact ⟨hc, by linarith⟩

set_option maxHeartbeats 1200000 in
/-- Clear `S.baseMap '' (handleToEuc4 '' (puncturedDiscBase ∩ {v = 0}))` after all torus cores
(hence all `g` puncture seams) are already inside `K_keep`, keeping `K_keep` disjoint! -/
private lemma ft03c2b1b_clear_base_core
    (orient : SmoothOrientation4D M) {K_obs K_S : Set M}
    {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    {Ω_S K_keep : Set M} (hΩS_o : IsOpen Ω_S) (hKk_cpt : IsCompact K_keep)
    (hBase_Ω : S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ⊆ Ω_S)
    {b_C : FramedDiskBoundary M K_obs}
    (hΩ_obs : Disjoint Ω_S K_obs) (hΩ_bC : Disjoint Ω_S (range b_C.map))
    (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    (hC_disj_Kk : Disjoint (range C.disc.core) K_keep)
    (hSeam_sub : ∀ j : Fin S.toThickened.genus,
      S.baseMap '' (handleToEuc4 '' (punctureSeam S.toThickened.genus j ∩
        {p : StandardHandle | (p.2 : Euc2) = 0})) ⊆ K_keep)
    (hKk_disj_intBase : Disjoint K_keep
      (S.baseMap '' (handleToEuc4 '' {p : StandardHandle |
        (∀ j : Fin S.toThickened.genus, punctureRadius S.toThickened.genus <
          ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖) ∧ (p.2 : Euc2) = 0}))) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_S ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core)
        (K_keep ∪ S.baseMap '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
          {p : StandardHandle | (p.2 : Euc2) = 0}))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  let ρ := punctureRadius g
  have hρ0 : 0 < ρ := punctureRadius_pos hg
  -- Step 1: Open diffeomorphism `(W_b, S.baseMap, inv_b)` containing `handleToEuc4 '' puncturedDiscBase` inside `Ω_S`:
  let B_dom : Set Euc4 := handleToEuc4 '' puncturedDiscBase g hg
  have hBdom_cpt : IsCompact B_dom :=
    (isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous
  obtain ⟨W₀, inv_b, hW0_o, hB_W0, hW0_dom, _, hFW0_o, hinv_cd0, hleft0, hright0⟩ :=
    exists_open_diffeo_of_compact_injOn S.isOpen_baseOpenDom hBdom_cpt S.base_subset_dom
      S.contMDiffOn_baseMap S.bij_fderiv_baseMap S.injOn_base
  let W_b : Set Euc4 := W₀ ∩ S.baseMap ⁻¹' Ω_S
  have hWb_o : IsOpen W_b := (S.contMDiffOn_baseMap.continuousOn.mono hW0_dom).isOpen_inter_preimage hW0_o hΩS_o
  have hB_Wb : B_dom ⊆ W_b := fun z hz => ⟨hB_W0 hz, hBase_Ω ⟨z, hz, rfl⟩⟩
  have hWb_dom : W_b ⊆ S.baseOpenDom := inter_subset_left.trans hW0_dom
  have hFWb_eq : S.baseMap '' W_b = (S.baseMap '' W₀) ∩ Ω_S := by
    ext y; constructor
    · rintro ⟨z, ⟨hzW, hzΩ⟩, rfl⟩; exact ⟨⟨z, hzW, rfl⟩, hzΩ⟩
    · rintro ⟨⟨z, hzW, rfl⟩, hyΩ⟩; exact ⟨z, ⟨hzW, hyΩ⟩, rfl⟩
  have hFWb_o : IsOpen (S.baseMap '' W_b) := hFWb_eq ▸ hFW0_o.inter hΩS_o
  have hFb_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ S.baseMap W_b := S.contMDiffOn_baseMap.mono hWb_dom
  have hinvb_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_b (S.baseMap '' W_b) :=
    hinv_cd0.mono (hFWb_eq ▸ inter_subset_left)
  have hleft_b : ∀ z ∈ W_b, inv_b (S.baseMap z) = z := fun z hz => hleft0 z hz.1
  have hright_b : ∀ y ∈ S.baseMap '' W_b, S.baseMap (inv_b y) = y := fun y hy => hright0 y (hFWb_eq ▸ hy).1
  -- Step 2: Avoid the outer boundary circle `S.baseMap '' {‖u‖ = 1, v = 0}` keeping `K_keep` disjoint!
  let γ_bdy : Fin 1 → ℝ → M := fun _ t =>
    S.baseMap (euc2ProdToEuc4 (rotAngle2D (2 * Real.pi * t) torusBaseE0, 0))
  have hγbdy_in_Wb (t : ℝ) : euc2ProdToEuc4 (rotAngle2D (2 * Real.pi * t) torusBaseE0, 0) ∈ W_b := by
    have hn : ‖rotAngle2D (2 * Real.pi * t) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
    let p : StandardHandle := (⟨rotAngle2D (2 * Real.pi * t) torusBaseE0, mem_closedBall_zero_iff.mpr hn.le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
    exact hB_Wb ⟨p, outerAnnulus_subset_puncturedDiscBase g hg (by change (1 / 4 : ℝ) ≤ ‖rotAngle2D _ _‖; rw [hn]; norm_num), rfl⟩
  have hγbdy_sm : ∀ i : Fin 1, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (γ_bdy i) Set.univ := fun _ => by
    have hcd : ContDiff ℝ ∞ (fun t : ℝ => euc2ProdToEuc4 (rotAngle2D (2 * Real.pi * t) torusBaseE0, 0)) :=
      euc2ProdToEuc4CLM.contDiff.comp
        ((contDiff_rotAngle2D.comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)).prodMk contDiff_const)
    exact hFb_cd.comp hcd.contMDiff.contMDiffOn fun t _ => hγbdy_in_Wb t
  have hγbdy_Ω : ∀ i : Fin 1, γ_bdy i '' Icc (0 : ℝ) 1 ⊆ Ω_S := fun _ => by
    rintro _ ⟨t, _, rfl⟩; exact (hγbdy_in_Wb t).2
  obtain ⟨K_1d, Φ_1d, C₁, hK1d_cpt, hK1d_sub, hΦ1d_out, hFr₁, _, hCo₁, hCopt₁, hG₁, hsi₁, hgm₁, hD₁⟩ :=
    p1bStep3_avoid_smooth1DCurves_keeping_compact orient C hGen hΩS_o hΩ_obs hΩ_bC hKk_cpt hC_disj_Kk
      (fun _ => isOpen_univ) (fun _ => subset_univ _) hγbdy_sm hγbdy_Ω
  have hC₁_disj_Kk : Disjoint (range C₁.disc.core) K_keep := hD₁.mono_right subset_union_left
  let K_bdyS1 : Set M := S.baseMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1 ∧ (p.2 : Euc2) = 0})
  have hKbdyS1_sub_γ : K_bdyS1 ⊆ γ_bdy 0 '' Icc (0 : ℝ) 1 := by
    rintro _ ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
    let u : Euc2 := p.1.1
    have hun : ‖u‖ = 1 := hp1
    have hrot : ∃ α ∈ Icc (0 : ℝ) (2 * Real.pi), rotAngle2D α torusBaseE0 = u := by
      let z : ℂ := ⟨u 0, u 1⟩
      have hzn : ‖z‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← ft03c2b_euc2_norm_sq u, hun]; norm_num
        simp [z, hsq]
      have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hzn; norm_num at hzn
      let θ := Complex.arg z
      have hcos : Real.cos θ = u 0 := by
        have := Complex.cos_arg hz0; simp only [z, hzn, div_one] at this; exact this
      have hsin : Real.sin θ = u 1 := by
        have := Complex.sin_arg z; simp only [z, hzn, div_one] at this; exact this
      by_cases hθ0 : 0 ≤ θ
      · refine ⟨θ, ⟨hθ0, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩, ?_⟩
        ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, hcos, hsin]
      · refine ⟨θ + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
        ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin]
    obtain ⟨α, hαI, hα_eq⟩ := hrot
    refine ⟨α / (2 * Real.pi), ⟨div_nonneg hαI.1 (by positivity),
      (div_le_one (by positivity)).mpr hαI.2⟩, ?_⟩
    dsimp [γ_bdy]; rw [mul_div_cancel₀ _ (by positivity), hα_eq]
    congr 1; ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, mkEuc4, hp2, u]
  have hC₁_disj_bdy : Disjoint (range C₁.disc.core) K_bdyS1 :=
    hD₁.mono_right (hKbdyS1_sub_γ.trans ((subset_iUnion (fun i : Fin 1 => γ_bdy i '' Icc (0 : ℝ) 1) 0).trans subset_union_right))
  have hKbdyS1_cpt : IsCompact K_bdyS1 := by
    have hsub : {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1 ∧ (p.2 : Euc2) = 0} ⊆ puncturedDiscBase g hg :=
      fun p hp => outerAnnulus_subset_puncturedDiscBase g hg (by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖; linarith [hp.1])
    exact (((isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact.image
      isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (S.contMDiffOn_baseMap.continuousOn.mono ((image_mono hsub).trans S.base_subset_dom))
  -- Step 3: Compactness gives `δ_seam ∈ (0, ρ/4)` (seam collar cleared by `C₁`) and `δ_out ∈ (0, 1/8)` (outer rim inside `U_safe`)!
  let U_safe : Set Euc4 := W_b ∩ S.baseMap ⁻¹' (Ω_S \ K_keep)
  have hUsafe_o : IsOpen U_safe := hFb_cd.continuousOn.isOpen_inter_preimage hWb_o (hΩS_o.sdiff hKk_cpt.isClosed)
  have hδseam_ex : ∃ δ_seam ∈ Ioo (0 : ℝ) (ρ / 4),
      Disjoint (range C₁.disc.core)
        (S.baseMap '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0 ∧
          ∃ j : Fin g, ‖(p.1 : Euc2) - punctureCenter g j‖ ≤ ρ + δ_seam}))) := by
    let K_sm : Set Euc4 := ⋃ j : Fin g, handleToEuc4 '' (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) = 0})
    have hKsm_cpt : IsCompact K_sm := isCompact_iUnion fun j =>
      ((isClosed_eq ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const).inter
        (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact.image
        isEmbedding_handleToEuc4.continuous
    let U_c1 : Set Euc4 := W_b ∩ S.baseMap ⁻¹' (range C₁.disc.core)ᶜ
    have hUc1_o : IsOpen U_c1 :=
      hFb_cd.continuousOn.isOpen_inter_preimage hWb_o (isCompact_range C₁.disc.core.continuous).isClosed.isOpen_compl
    have hKsm_sub : K_sm ⊆ U_c1 := by
      rintro _ hmem; rcases mem_iUnion.mp hmem with ⟨j, p, ⟨hp, hv0⟩, rfl⟩
      refine ⟨hB_Wb ⟨p, punctureSeam_subset_puncturedDiscBase hg j hp, rfl⟩, ?_⟩
      exact disjoint_right.mp hC₁_disj_Kk (hSeam_sub j ⟨_, ⟨p, ⟨hp, hv0⟩, rfl⟩, rfl⟩)
    obtain ⟨η, hη0, hη_sub⟩ := hKsm_cpt.exists_thickening_subset_open hUc1_o hKsm_sub
    let δ_seam : ℝ := min (ρ / 8) (η / 2)
    refine ⟨δ_seam, ⟨lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith)⟩, ?_⟩
    rw [disjoint_right]; rintro _ ⟨_, ⟨p, ⟨hp_base, hv0, j, hle⟩, rfl⟩, rfl⟩
    have hge : ρ ≤ ‖p.1.1 - punctureCenter g j‖ := hp_base j
    let dvec : Euc2 := p.1.1 - punctureCenter g j
    have hd_pos : 0 < ‖dvec‖ := lt_of_lt_of_le hρ0 hge
    let u₀ : Euc2 := punctureCenter g j + (ρ / ‖dvec‖) • dvec
    have hu0_seam : ‖u₀ - punctureCenter g j‖ = ρ := by
      dsimp [u₀]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hd_pos.ne']
    have hu0_ball : u₀ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
      ((punctureBall_norm_lt_quarter hg j hu0_seam.le).le.trans (by norm_num))
    let q₀ : StandardHandle := (⟨u₀, hu0_ball⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hq0_mem : handleToEuc4 q₀ ∈ K_sm := mem_iUnion.mpr ⟨j, q₀, ⟨hu0_seam, rfl⟩, rfl⟩
    have hdist : dist (handleToEuc4 p) (handleToEuc4 q₀) < η := by
      rw [dist_eq_norm]
      have hsq : ‖handleToEuc4 p - handleToEuc4 q₀‖ ^ 2 = ‖p.1.1 - u₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ft03c2b_euc2_norm_sq]
        simp [handleToEuc4, euc2ProdToEuc4, mkEuc4, hv0, q₀]
      have hpu0 : p.1.1 - u₀ = ((‖dvec‖ - ρ) / ‖dvec‖) • dvec := by
        dsimp [u₀, dvec]; rw [sub_add_eq_sub_sub, sub_div, div_self hd_pos.ne', sub_smul, one_smul]
      have hnorm : ‖p.1.1 - u₀‖ = ‖dvec‖ - ρ := by
        rw [hpu0, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hd_pos.le),
          div_mul_cancel₀ _ hd_pos.ne']
      have hlt : ‖p.1.1 - u₀‖ < η := by rw [hnorm]; have : δ_seam ≤ η / 2 := min_le_right _ _; linarith
      nlinarith [norm_nonneg (handleToEuc4 p - handleToEuc4 q₀), norm_nonneg (p.1.1 - u₀)]
    exact (hη_sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 q₀, hq0_mem, hdist⟩)).2
  obtain ⟨δ_seam, ⟨hδs0, hδs_lt⟩, hC₁_disj_seam⟩ := hδseam_ex
  let K_seam_col : Set M := S.baseMap '' (handleToEuc4 '' (puncturedDiscBase g hg ∩
    {p : StandardHandle | (p.2 : Euc2) = 0 ∧ ∃ j : Fin g, ‖(p.1 : Euc2) - punctureCenter g j‖ ≤ ρ + δ_seam}))
  have hKsc_cpt : IsCompact K_seam_col := by
    have hcl : IsClosed {p : StandardHandle | (p.2 : Euc2) = 0 ∧
        ∃ j : Fin g, ‖(p.1 : Euc2) - punctureCenter g j‖ ≤ ρ + δ_seam} :=
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).inter <| by
        change IsClosed {p : StandardHandle | ∃ j : Fin g, ‖(p.1 : Euc2) - punctureCenter g j‖ ≤ ρ + δ_seam}
        have heq : {p : StandardHandle | ∃ j : Fin g, ‖(p.1 : Euc2) - punctureCenter g j‖ ≤ ρ + δ_seam} =
            ⋃ j : Fin g, {p : StandardHandle | ‖(p.1 : Euc2) - punctureCenter g j‖ ≤ ρ + δ_seam} := by ext p; simp
        rw [heq]; exact isClosed_iUnion_of_finite fun j =>
          isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
    exact (((isCompact_puncturedDiscBase g hg).inter_right hcl).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      (S.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans S.base_subset_dom))
  let K_base0 : Set Euc2 := {u : Euc2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin g, ρ + δ_seam / 2 ≤ ‖u - punctureCenter g j‖}
  have hKbase0_cpt : IsCompact K_base0 := by
    have hcl : IsClosed K_base0 :=
      (isClosed_le continuous_norm continuous_const).inter <| by
        change IsClosed {u : Euc2 | ∀ j : Fin g, ρ + δ_seam / 2 ≤ ‖u - punctureCenter g j‖}
        have heq : {u : Euc2 | ∀ j : Fin g, ρ + δ_seam / 2 ≤ ‖u - punctureCenter g j‖} =
            ⋂ j : Fin g, {u : Euc2 | ρ + δ_seam / 2 ≤ ‖u - punctureCenter g j‖} := by ext u; simp
        rw [heq]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact Metric.isCompact_of_isClosed_isBounded hcl (isBounded_iff_forall_norm_le.mpr ⟨1, fun u hu => hu.1⟩)
  have hKbase0_sub : (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' K_base0 ⊆ U_safe := by
    rintro _ ⟨u, ⟨hu1, huj⟩, rfl⟩
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp_base : p ∈ puncturedDiscBase g hg := fun j => by linarith [huj j]
    have hp_Wb : handleToEuc4 p ∈ W_b := hB_Wb ⟨p, hp_base, rfl⟩
    refine ⟨hp_Wb, hp_Wb.2, fun hKk => disjoint_left.mp hKk_disj_intBase hKk ?_⟩
    exact ⟨handleToEuc4 p, ⟨p, ⟨fun j => by linarith [huj j], rfl⟩, rfl⟩, rfl⟩
  have hKbase0_4_cpt : IsCompact ((fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' K_base0) :=
    hKbase0_cpt.image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨η_out, hηout0, hηout_sub⟩ := hKbase0_4_cpt.exists_thickening_subset_open hUsafe_o hKbase0_sub
  let δ_out : ℝ := min (1 / 8) (η_out / 2)
  have hδout0 : 0 < δ_out := lt_min (by norm_num) (by positivity)
  let K_base_ext : Set Euc2 := {u : Euc2 | ‖u‖ ≤ 1 + δ_out ∧ ∀ j : Fin g, ρ + δ_seam / 2 ≤ ‖u - punctureCenter g j‖}
  have hKbe_cpt : IsCompact K_base_ext := by
    have hcl : IsClosed K_base_ext :=
      (isClosed_le continuous_norm continuous_const).inter <| by
        change IsClosed {u : Euc2 | ∀ j : Fin g, ρ + δ_seam / 2 ≤ ‖u - punctureCenter g j‖}
        have heq : {u : Euc2 | ∀ j : Fin g, ρ + δ_seam / 2 ≤ ‖u - punctureCenter g j‖} =
            ⋂ j : Fin g, {u : Euc2 | ρ + δ_seam / 2 ≤ ‖u - punctureCenter g j‖} := by ext u; simp
        rw [heq]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact Metric.isCompact_of_isClosed_isBounded hcl (isBounded_iff_forall_norm_le.mpr ⟨1 + δ_out, fun u hu => hu.1⟩)
  let U_be : Set Euc2 := (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) ⁻¹' U_safe
  have hUbe_o : IsOpen U_be := hUsafe_o.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hKbe_sub : K_base_ext ⊆ U_be := fun u ⟨hu1, huj⟩ => by
    by_cases hle1 : ‖u‖ ≤ 1
    · exact hKbase0_sub ⟨u, ⟨hle1, huj⟩, rfl⟩
    · push Not at hle1
      let u₀ : Euc2 := ‖u‖⁻¹ • u
      have hu0_n : ‖u₀‖ = 1 := by
        dsimp [u₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      have hu0_j (j : Fin g) : ρ + δ_seam / 2 ≤ ‖u₀ - punctureCenter g j‖ := by
        have ⟨hc, hr⟩ := ft03c2b1b_puncture_center_and_radius_lt_quarter hg j
        have htri := norm_sub_norm_le u₀ (punctureCenter g j)
        rw [hu0_n] at htri; linarith
      apply hηout_sub
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₀, 0), ⟨u₀, ⟨hu0_n.le, hu0_j⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖euc2ProdToEuc4 (u, 0) - euc2ProdToEuc4 (u₀, 0)‖ ^ 2 = ‖u - u₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ft03c2b_euc2_norm_sq]
        simp [euc2ProdToEuc4, mkEuc4]
      have hdiff : u - u₀ = ((‖u‖ - 1) / ‖u‖) • u := by
        dsimp [u₀]; rw [sub_div, div_self (by linarith), sub_smul, one_smul, one_div]
      have hnorm : ‖u - u₀‖ = ‖u‖ - 1 := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
          div_mul_cancel₀ _ (by linarith)]
      have hlt : ‖u - u₀‖ < η_out := by rw [hnorm]; have : δ_out ≤ η_out / 2 := min_le_right _ _; linarith
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u, 0) - euc2ProdToEuc4 (u₀, 0)), norm_nonneg (u - u₀)]
  -- Step 4: Localized ambient transversality of `C₁` against `Q_b 0 u := S.baseMap (u, 0)` on `K_base_ext`:
  let Q_b : Fin 1 → Euc2 → M := fun _ u => S.baseMap (euc2ProdToEuc4 (u, 0))
  have hQb_sm : ∀ q : Fin 1, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (Q_b q) U_be := fun _ =>
    hFb_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn fun _ hu => hu.1
  let K_avoid₁ : Set M := K_keep ∪ K_bdyS1 ∪ K_seam_col
  have hKavoid1_cpt : IsCompact K_avoid₁ := (hKk_cpt.union hKbdyS1_cpt).union hKsc_cpt
  have hC₁_disj_avoid₁ : Disjoint (range C₁.disc.core) K_avoid₁ :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hC₁_disj_Kk, hC₁_disj_bdy⟩, hC₁_disj_seam⟩
  obtain ⟨δ_c1, hδc1, hδc1_sub⟩ := (isCompact_range C₁.disc.core.continuous).exists_thickening_subset_open
    hKavoid1_cpt.isClosed.isOpen_compl (disjoint_left.mp hC₁_disj_avoid₁)
  have hα₁_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₁.disc) Set.univ :=
    (C₁.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  have hHit_Ω : discCoreMap4D C₁.disc '' ClosedD2 ∩ (⋃ q : Fin 1, Q_b q '' K_base_ext) ⊆ Ω_S \ K_keep := by
    rintro y ⟨_, hyQ⟩; rcases mem_iUnion.mp hyQ with ⟨_, u, hu, rfl⟩; exact (hKbe_sub hu).2
  obtain ⟨K_tr, Φ_tr, hKtr_cpt, hKtr_sub, hΦtr_out, hΦtr_dist, hTr⟩ :=
    p1bStep3_ambient_transverse_localize_4d (isCompact_closedBall (0 : Euc2) 1) isOpen_univ (subset_univ _) hα₁_sm
      (fun _ => hKbe_cpt) (fun _ => hUbe_o) (fun _ => hKbe_sub) hQb_sm
      (hΩS_o.sdiff hKk_cpt.isClosed) hHit_Ω hδc1
  obtain ⟨C₂, hFr₂, hCo₂, hCopt₂, hG₂, hsi₂, hgm₂⟩ :=
    ft03c2b1b_apply_compact_diffeo orient C₁ hG₁ hKtr_cpt (hKtr_sub.trans sdiff_subset) hΩ_obs hΩ_bC Φ_tr hΦtr_out
  have hC₂_disj_avoid₁ : Disjoint (range C₂.disc.core) K_avoid₁ := by
    rw [hCo₂, disjoint_left]; rintro _ ⟨y, hy, rfl⟩
    exact hδc1_sub (Metric.mem_thickening_iff.mpr ⟨y, hy, hΦtr_dist y⟩)
  have hC₂_disj_Kk : Disjoint (range C₂.disc.core) K_keep :=
    hC₂_disj_avoid₁.mono_right (subset_union_left.trans subset_union_left)
  have hC₂_disj_bdy : Disjoint (range C₂.disc.core) K_bdyS1 :=
    hC₂_disj_avoid₁.mono_right (subset_union_right.trans subset_union_left)
  have hC₂_disj_seam : Disjoint (range C₂.disc.core) K_seam_col :=
    hC₂_disj_avoid₁.mono_right subset_union_right
  have hPairs_fin : {pq : Euc2 × Euc2 | pq.1 ∈ ClosedD2 ∧ pq.2 ∈ K_base_ext ∧
      discCoreMap4D C₂.disc pq.1 = Q_b 0 pq.2}.Finite := by
    have hα₂_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₂.disc) Set.univ :=
      (C₂.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
    have htr₂ : ∀ x ∈ ClosedD2, ∀ w ∈ K_base_ext,
        IsManifoldTransverseAt 4 (discCoreMap4D C₂.disc) (Q_b 0) x w := fun x hx w hw => by
      have heq : discCoreMap4D C₂.disc = Φ_tr ∘ discCoreMap4D C₁.disc := funext hCopt₂
      rw [heq]; exact hTr 0 x hx w hw
    exact finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
      (isCompact_closedBall 0 1) isOpen_univ (subset_univ _) hα₂_sm
      hKbe_cpt hUbe_o hKbe_sub (hQb_sm 0) htr₂
  let H_all : Set Euc2 := {u : Euc2 | u ∈ K_base_ext ∧ Q_b 0 u ∈ range C₂.disc.core}
  have hHall_fin : H_all.Finite := (hPairs_fin.image Prod.snd).subset fun u ⟨hu, v, hv⟩ =>
    ⟨(v.1, u), ⟨v.2, hu, (discCoreMap4D_eq_core C₂.disc v).trans hv⟩, rfl⟩
  let T_base : Set M := S.baseMap '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0}))
  have hBaseCore_sub : ∀ y ∈ range C₂.disc.core ∩ T_base,
      ∃ u ∈ H_all, u ∈ strictRootPuncturedBase g ∧ (∀ j : Fin g, ρ + δ_seam < ‖u - punctureCenter g j‖) ∧ Q_b 0 u = y := by
    rintro y ⟨hyC, _, ⟨p, ⟨hp_base, hv0⟩, rfl⟩, rfl⟩
    have hu_lt1 : ‖p.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) fun heq =>
      disjoint_left.mp hC₂_disj_bdy hyC ⟨handleToEuc4 p, ⟨p, ⟨heq, hv0⟩, rfl⟩, rfl⟩
    have hu_seam : ∀ j : Fin g, ρ + δ_seam < ‖p.1.1 - punctureCenter g j‖ := fun j => by
      by_contra hle; push Not at hle
      exact disjoint_left.mp hC₂_disj_seam hyC ⟨handleToEuc4 p, ⟨p, ⟨hp_base, hv0, j, hle⟩, rfl⟩, rfl⟩
    have hQeq : Q_b 0 p.1.1 = S.baseMap (handleToEuc4 p) := by
      dsimp [Q_b, handleToEuc4]; rw [hv0]
    refine ⟨p.1.1, ⟨⟨by linarith, fun j => by linarith [hu_seam j]⟩, hQeq.symm ▸ hyC⟩,
      ⟨hu_lt1, fun j => by linarith [hu_seam j]⟩, hu_seam, hQeq⟩
  have hHits_fin : (range C₂.disc.core ∩ T_base).Finite :=
    (hHall_fin.image (Q_b 0)).subset fun y hy => by
      obtain ⟨u, hu, _, _, rfl⟩ := hBaseCore_sub y hy; exact ⟨u, hu, rfl⟩
  -- Step 5: Induct on `(range C_c.disc.core ∩ T_base).ncard`, sliding each hit out past `‖u‖ = 1`!
  suffices hElim : ∀ (n : ℕ) (C_c : SmoothCap4D b_C) (H_cur : Set Euc2),
      P1BStep2GenericCap orient C_c →
      Disjoint (range C_c.disc.core) K_keep →
      range C_c.disc.core ∩ T_base ⊆ range C₂.disc.core ∩ T_base →
      H_cur.Finite →
      {u : Euc2 | u ∈ K_base_ext ∧ Q_b 0 u ∈ range C_c.disc.core} ⊆ H_cur →
      (range C_c.disc.core ∩ T_base).ncard ≤ n →
      ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M) (C_out : SmoothCap4D b_C),
        IsCompact K_s ∧ K_s ⊆ Ω_S ∧ (∀ x ∉ K_s, Φ x = x) ∧
        range C_out.disc.framing = Φ '' range C_c.disc.framing ∧
        range C_out.disc.core = Φ '' range C_c.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_out.disc u = Φ (discCoreMap4D C_c.disc u)) ∧
        P1BStep2GenericCap orient C_out ∧
        discSelfInterSignSum orient C_out.disc = discSelfInterSignSum orient C_c.disc ∧
        ((C_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_c.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_out.disc.core) (K_keep ∪ T_base) by
    obtain ⟨K_s, Φ_s, C₃, hKs_cpt, hKs_sub, hΦs_out, hFr₃, hCo₃, hCopt₃, hG₃, hsi₃, hgm₃, hD₃⟩ :=
      hElim (range C₂.disc.core ∩ T_base).ncard C₂ H_all hG₂ hC₂_disj_Kk Subset.rfl hHall_fin Subset.rfl le_rfl
    refine ⟨K_1d ∪ (K_tr ∪ K_s), Φ_1d.trans (Φ_tr.trans Φ_s), C₃,
      hK1d_cpt.union (hKtr_cpt.union hKs_cpt),
      union_subset hK1d_sub (union_subset (hKtr_sub.trans sdiff_subset) hKs_sub),
      fun x hx => by
        change Φ_s (Φ_tr (Φ_1d x)) = x
        rw [hΦ1d_out x (fun h => hx (Or.inl h)), hΦtr_out x (fun h => hx (Or.inr (Or.inl h))),
          hΦs_out x (fun h => hx (Or.inr (Or.inr h)))],
      by rw [hFr₃, hFr₂, hFr₁, ← image_comp, ← image_comp]; rfl,
      by rw [hCo₃, hCo₂, hCo₁, ← image_comp, ← image_comp]; rfl,
      fun u => by change discCoreMap4D C₃.disc u = Φ_s (Φ_tr (Φ_1d (discCoreMap4D C.disc u))); rw [hCopt₃, hCopt₂, hCopt₁],
      hG₃, (hsi₃.trans hsi₂).trans hsi₁, (hgm₃.trans hgm₂).trans hgm₁, hD₃⟩
  intro n; induction n with
  | zero =>
    intro C_c _ hGc hDK hSub2 _ _ hnc
    have hfin : (range C_c.disc.core ∩ T_base).Finite := hHits_fin.subset hSub2
    have hemp : range C_c.disc.core ∩ T_base = ∅ := (Set.ncard_eq_zero hfin).mp (Nat.eq_zero_of_le_zero hnc)
    refine ⟨∅, SmoothDiffeo4D.refl M, C_c, isCompact_empty, empty_subset _, fun _ _ => rfl,
      by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hGc, rfl, EventuallyEq.rfl,
      disjoint_union_right.mpr ⟨hDK, disjoint_iff_inter_eq_empty.mpr hemp⟩⟩
  | succ m ih =>
    intro C_c H_cur hGc hDK hSub2 hHfin hHsub hnc
    have hfin : (range C_c.disc.core ∩ T_base).Finite := hHits_fin.subset hSub2
    by_cases hemp : range C_c.disc.core ∩ T_base = ∅
    · refine ⟨∅, SmoothDiffeo4D.refl M, C_c, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hGc, rfl, EventuallyEq.rfl,
        disjoint_union_right.mpr ⟨hDK, disjoint_iff_inter_eq_empty.mpr hemp⟩⟩
    · obtain ⟨p, hpC, hpT⟩ := nonempty_iff_ne_empty.mpr hemp
      obtain ⟨p₀, _, hp0_st, _, hQp0⟩ := hBaseCore_sub p (hSub2 ⟨hpC, hpT⟩)
      obtain ⟨q_bdy, hqb_S1, hqb_nH⟩ := ft03c2b1b_boundaryS1_infinite.exists_notMem_finite hHfin
      have hqb_norm : ‖q_bdy‖ = 1 := mem_sphere_zero_iff_norm.mp hqb_S1
      have hHdiff_fin : (H_cur \ {p₀}).Finite := hHfin.subset sdiff_subset
      obtain ⟨γ, δ_γ, hδγ0, hγ_cd, hγ0, hγ1, hγ_inj, hγ_imm, hγ_st, hγ_out, hγ_disjB⟩ :=
        exists_puncturedBase_arc_to_boundary hg hp0_st hqb_norm hHdiff_fin
          (fun h => h.2 rfl) (fun h => hqb_nH h.1)
      let U_ok_iter : Set Euc2 := U_be ∩ {u : Euc2 | ‖u‖ < 1 + δ_out ∧ ∀ j : Fin g, ρ < ‖u - punctureCenter g j‖}
      have hUoki_o : IsOpen U_ok_iter := hUbe_o.inter <|
        (isOpen_lt continuous_norm continuous_const).inter <| by
          change IsOpen {u : Euc2 | ∀ j : Fin g, ρ < ‖u - punctureCenter g j‖}
          have heq : {u : Euc2 | ∀ j : Fin g, ρ < ‖u - punctureCenter g j‖} =
              ⋂ j : Fin g, {u : Euc2 | ρ < ‖u - punctureCenter g j‖} := by ext u; simp
          rw [heq]; exact isOpen_iInter_of_finite fun j =>
            isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hqb_Uoki : q_bdy ∈ U_ok_iter \ (H_cur \ {p₀}) := by
        have hqb_j (j : Fin g) : ρ + δ_seam / 2 ≤ ‖q_bdy - punctureCenter g j‖ := by
          have ⟨hc, hr⟩ := ft03c2b1b_puncture_center_and_radius_lt_quarter hg j
          have htri := norm_sub_norm_le q_bdy (punctureCenter g j)
          rw [hqb_norm] at htri; linarith
        refine ⟨⟨hKbe_sub ⟨by linarith, hqb_j⟩, by linarith, fun j => by linarith [hqb_j j]⟩, fun h => hqb_nH h.1⟩
      have hγ_open1 : IsOpen (γ ⁻¹' (U_ok_iter \ (H_cur \ {p₀}))) :=
        (hUoki_o.sdiff (hHfin.subset sdiff_subset).isClosed).preimage hγ_cd.continuous
      obtain ⟨ε_t, hεt0, hεt_sub⟩ := Metric.isOpen_iff.mp hγ_open1 1 (by simpa [hγ1] using hqb_Uoki)
      let t_end : ℝ := 1 + min (δ_γ / 2) (ε_t / 2)
      have htend_gt1 : 1 < t_end := by dsimp [t_end]; linarith [lt_min (half_pos hδγ0) (half_pos hεt0)]
      have htend_le : t_end ≤ 1 + δ_γ := by dsimp [t_end]; linarith [min_le_left (δ_γ / 2) (ε_t / 2)]
      let γ_re : ℝ → Euc2 := fun t => γ (t_end * t)
      have hγre_cd : ContDiff ℝ ∞ γ_re := hγ_cd.comp (contDiff_const.mul contDiff_id)
      have hγre_0 : γ_re 0 = p₀ := by simp [γ_re, hγ0]
      have hγre_1_gt1 : 1 < ‖γ_re 1‖ := by
        dsimp [γ_re]; rw [mul_one]; exact hγ_out t_end ⟨htend_gt1, htend_le⟩
      have hγre_inj : Injective γ_re := fun t₁ t₂ hEq =>
        mul_left_cancel₀ (by linarith : t_end ≠ 0) (hγ_inj hEq)
      have hγre_imm : ∀ t : ℝ, deriv γ_re t ≠ 0 := fun t => by
        have hd1 : HasDerivAt (fun s : ℝ => t_end * s) t_end t := by simpa using (hasDerivAt_id t).const_mul t_end
        have hd2 : HasDerivAt γ (deriv γ (t_end * t)) (t_end * t) :=
          (hγ_cd.differentiable (by simp) _).hasDerivAt
        have hcomp := hd2.scomp t hd1
        have hd : deriv γ_re t = t_end • deriv γ (t_end * t) := by simpa [γ_re, Function.comp_def] using hcomp.deriv
        rw [hd]
        exact smul_ne_zero (by linarith) (hγ_imm (t_end * t))
      let Γ : Set Euc2 := γ_re '' Icc (0 : ℝ) 1
      have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγre_cd.continuous
      let U_tube_2 : Set Euc2 := U_ok_iter \ (H_cur \ {p₀})
      have hUt2_o : IsOpen U_tube_2 := hUoki_o.sdiff (hHfin.subset sdiff_subset).isClosed
      have hΓ_sub_t2 : Γ ⊆ U_tube_2 := by
        rintro _ ⟨t, ht, rfl⟩
        dsimp [γ_re]
        by_cases h1 : t_end * t < 1
        · have hst := hγ_st (t_end * t) ⟨mul_nonneg (by linarith) ht.1, h1⟩
          let q : StandardHandle := (⟨γ (t_end * t), mem_closedBall_zero_iff.mpr hst.1.le⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩)
          have hq_base : q ∈ puncturedDiscBase g hg := fun j => (hst.2 j).le
          have hq_Wb : handleToEuc4 q ∈ W_b := hB_Wb ⟨q, hq_base, rfl⟩
          have hq_safe : euc2ProdToEuc4 (γ (t_end * t), 0) ∈ U_safe :=
            ⟨hq_Wb, hq_Wb.2, fun hKk => disjoint_left.mp hKk_disj_intBase hKk
              ⟨handleToEuc4 q, ⟨q, ⟨hst.2, rfl⟩, rfl⟩, rfl⟩⟩
          exact ⟨⟨hq_safe, by linarith [hst.1], hst.2⟩,
            disjoint_left.mp hγ_disjB ⟨t_end * t, ⟨mul_nonneg (by linarith) ht.1, h1.le⟩, rfl⟩⟩
        · push Not at h1
          have hdist : dist (t_end * t) 1 < ε_t := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]
            have hle_te : t_end * t ≤ t_end := by nlinarith [ht.2]
            have : min (δ_γ / 2) (ε_t / 2) ≤ ε_t / 2 := min_le_right _ _
            dsimp [t_end] at hle_te; linarith
          exact hεt_sub hdist
      obtain ⟨η_1, hη10, hη1_sub⟩ := hΓ_cpt.exists_thickening_subset_open hUt2_o hΓ_sub_t2
      have hΓ4_cpt : IsCompact ((fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' Γ) :=
        hΓ_cpt.image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
      have hΓ4_sub : (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' Γ ⊆ U_safe := by
        rintro _ ⟨u, hu, rfl⟩; exact (hΓ_sub_t2 hu).1.1
      obtain ⟨η_2, hη20, hη2_sub⟩ := hΓ4_cpt.exists_thickening_subset_open hUsafe_o hΓ4_sub
      let η_arc : ℝ := min (η_1 / 2) (η_2 / 4)
      let r_out : ℝ := min (1 / 4) (η_2 / 4)
      have hηarc0 : 0 < η_arc := lt_min (by positivity) (by positivity)
      have hrout0 : 0 < r_out := lt_min (by norm_num) (by positivity)
      let U_arc : Set Euc2 := Metric.thickening η_arc Γ
      have hUarc_o : IsOpen U_arc := Metric.isOpen_thickening
      have hΓ_Uarc : Γ ⊆ U_arc := Metric.self_subset_thickening hηarc0 Γ
      let K_arc : Set Euc2 := Metric.cthickening η_arc Γ
      have hKarc_cpt : IsCompact K_arc :=
        Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening (hΓ_cpt.isBounded.cthickening)
      have hKarc_sub : K_arc ⊆ U_tube_2 :=
        (Metric.cthickening_subset_thickening' hη10 (by linarith [min_le_left (η_1 / 2) (η_2 / 4)] : η_arc < η_1) Γ).trans hη1_sub
      have hBox_Usafe : ∀ u ∈ K_arc, ∀ w : Euc2, ‖w‖ ≤ r_out → euc2ProdToEuc4 (u, w) ∈ U_safe := fun u hu w hw => by
        obtain ⟨u₀, hu₀, hdu⟩ := Metric.mem_thickening_iff.mp
          (Metric.cthickening_subset_thickening' (half_pos hη20) (by linarith [min_le_right (η_1 / 2) (η_2 / 4)] : η_arc < η_2 / 2) Γ hu)
        apply hη2_sub
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₀, 0), ⟨u₀, hu₀, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u₀, 0)‖ ^ 2 = ‖u - u₀‖ ^ 2 + ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]
          simp [euc2ProdToEuc4, mkEuc4]; ring
        have hdu' : ‖u - u₀‖ < η_2 / 2 := by simpa [dist_eq_norm] using hdu
        have hw' : ‖w‖ ≤ η_2 / 4 := hw.trans (min_le_right _ _)
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u₀, 0)), norm_nonneg (u - u₀), norm_nonneg w]
      have hγW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out → euc2ProdToEuc4 (γ_re t, w) ∈ W_b :=
        fun t ht w hw => (hBox_Usafe (γ_re t) (Metric.thickening_subset_cthickening _ _ (hΓ_Uarc ⟨t, ht, rfl⟩)) w hw).1
      let L_s : Set M := S.baseMap '' {z : Euc4 | z ∈ W_b ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
      let Q_s : Set M := S.baseMap '' {z : Euc4 | z ∈ W_b ∧ (euc4ToEuc2Prod z).2 = 0}
      let K_L : Set M := S.baseMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ closedBall (0 : Euc2) r_out))
      have hKL_cpt : IsCompact K_L :=
        ((hKarc_cpt.prod (isCompact_closedBall 0 r_out)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
          (hFb_cd.continuousOn.mono fun _ ⟨⟨u, w⟩, ⟨hu, hw⟩, hEq⟩ => hEq ▸ (hBox_Usafe u hu w (mem_closedBall_zero_iff.mp hw)).1)
      have hKL_safe : K_L ⊆ Ω_S \ K_keep := by
        rintro _ ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
        exact (hBox_Usafe u hu w (mem_closedBall_zero_iff.mp hw)).2
      have hLs_KL : L_s ⊆ K_L := by
        rintro _ ⟨z, ⟨_, hu, hw⟩, rfl⟩
        exact ⟨z, ⟨euc4ToEuc2Prod z, ⟨Metric.thickening_subset_cthickening _ _ hu,
          mem_closedBall_zero_iff.mpr hw.le⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩, rfl⟩
      have hTQ : T_base ∩ L_s ⊆ Q_s := by
        rintro y ⟨⟨_, ⟨q, ⟨hq_base, hqv0⟩, rfl⟩, hEq1⟩, z, ⟨hzW, _, _⟩, hEq2⟩
        have hz_eq : z = handleToEuc4 q :=
          (hleft_b z hzW).symm.trans ((congrArg inv_b (hEq2.trans hEq1.symm)).trans (hleft_b _ (hB_Wb ⟨q, hq_base, rfl⟩)))
        exact ⟨z, ⟨hzW, by rw [hz_eq]; simpa [handleToEuc4] using hqv0⟩, hEq2⟩
      have hAone : range C_c.disc.core ∩ L_s ∩ Q_s ⊆ {p} := by
        rintro y ⟨⟨hyC, z₁, ⟨hz₁W, hu₁, _⟩, rfl⟩, z₂, ⟨hz₂W, hv₂⟩, hEq⟩
        have hz_eq : z₁ = z₂ := (hleft_b z₁ hz₁W).symm.trans ((congrArg inv_b hEq.symm).trans (hleft_b z₂ hz₂W))
        subst hz_eq
        have hu₁_ok := hKarc_sub (Metric.thickening_subset_cthickening _ _ hu₁)
        have hz₁_eq : z₁ = euc2ProdToEuc4 ((euc4ToEuc2Prod z₁).1, 0) := by
          rw [← hv₂, euc2ProdToEuc4_euc4ToEuc2Prod]
        let u₁ := (euc4ToEuc2Prod z₁).1
        have hu₁_Kbe : u₁ ∈ K_base_ext := by
          refine ⟨hu₁_ok.1.2.1.le, fun j => ?_⟩
          by_cases hle1 : ‖u₁‖ ≤ 1
          · let q₁ : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hle1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
            have hq₁_base : q₁ ∈ puncturedDiscBase g hg := fun l => (hu₁_ok.1.2.2 l).le
            have hyT : S.baseMap z₁ ∈ T_base := ⟨handleToEuc4 q₁, ⟨q₁, ⟨hq₁_base, rfl⟩, rfl⟩, by
              congr 1; exact hz₁_eq.symm⟩
            obtain ⟨u', hu'_Hall, _, hu'_seam, hQu'⟩ := hBaseCore_sub (S.baseMap z₁) (hSub2 ⟨hyC, hyT⟩)
            have hu_eq' : u₁ = u' := by
              have h1' : z₁ = euc2ProdToEuc4 (u', 0) :=
                (hleft_b _ hz₁W).symm.trans ((congrArg inv_b hQu'.symm).trans
                  (hleft_b _ (hKbe_sub hu'_Hall.1).1))
              have h2 := congrArg (fun z => (euc4ToEuc2Prod z).1) h1'
              simpa only [u₁, euc4ToEuc2Prod_euc2ProdToEuc4] using h2
            rw [hu_eq']; linarith [hu'_seam j]
          · push Not at hle1
            have ⟨hc, hr⟩ := ft03c2b1b_puncture_center_and_radius_lt_quarter hg j
            have htri := norm_sub_norm_le u₁ (punctureCenter g j)
            linarith
        have hu_in_H : u₁ ∈ H_cur := hHsub ⟨hu₁_Kbe, by dsimp [Q_b]; rw [← hz₁_eq]; exact hyC⟩
        have hu_eq : u₁ = p₀ := by by_contra hne; exact hu₁_ok.2 ⟨hu_in_H, hne⟩
        rw [mem_singleton_iff, hz₁_eq, show (euc4ToEuc2Prod z₁).1 = p₀ from hu_eq]; exact hQp0
      have hp_eq : S.baseMap (euc2ProdToEuc4 (γ_re 0, 0)) = p := by rw [hγre_0]; exact hQp0
      have hqout : S.baseMap (euc2ProdToEuc4 (γ_re 1, 0)) ∉ T_base := by
        rintro ⟨_, ⟨q, ⟨hq_base, _⟩, rfl⟩, hEq⟩
        have h1 : euc2ProdToEuc4 (γ_re 1, 0) = handleToEuc4 q :=
          (hleft_b _ (hγW 1 (by simp) 0 (by simpa using hrout0.le))).symm.trans
            ((congrArg inv_b hEq.symm).trans (hleft_b _ (hB_Wb ⟨q, hq_base, rfl⟩)))
        have h2 : γ_re 1 = q.1.1 := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).1) h1
          simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hle1 : ‖γ_re 1‖ ≤ 1 := h2 ▸ mem_closedBall_zero_iff.mp q.1.2
        linarith
      obtain ⟨Φ₁, hΦ₁_out, _, _, _, hInter₁, hQsub₁⟩ :=
        ft03c2b1b_singleCrossing_pushDown_with_pres hWb_o hFWb_o hFb_cd hinvb_cd hleft_b hright_b
          hγre_cd hγre_inj hγre_imm (half_pos hrout0) (half_lt_self hrout0) hγW hUarc_o hΓ_Uarc
          (range C_c.disc.core) T_base K_keep Ω_S
          (by rw [hp_eq]; exact ⟨hpC, hpT⟩) hTQ (by rw [hp_eq]; exact hAone) hqout
          (disjoint_left.mpr fun x hxL => (hKL_safe (hLs_KL hxL)).2) (hLs_KL.trans (hKL_safe.trans sdiff_subset))
      have hΦ₁_KL : ∀ x ∉ K_L, Φ₁ x = x := fun x hx => hΦ₁_out x (fun h => hx (hLs_KL h))
      obtain ⟨C_n, hFr_n, hCo_n, hCopt_n, hG_n, hsi_n, hgm_n⟩ :=
        ft03c2b1b_apply_compact_diffeo orient C_c hGc hKL_cpt (hKL_safe.trans sdiff_subset) hΩ_obs hΩ_bC Φ₁ hΦ₁_KL
      have hCn_DK : Disjoint (range C_n.disc.core) K_keep := by
        rw [hCo_n, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKk
        by_cases hyK : y ∈ K_L
        · have hΦK : Φ₁ y ∈ K_L := by
            by_contra hnot; exact hnot ((Φ₁.injective (hΦ₁_KL _ hnot)).symm ▸ hyK)
          exact (hKL_safe hΦK).2 hKk
        · rw [hΦ₁_KL y hyK] at hKk; exact disjoint_left.mp hDK hy hKk
      have hCn_inter : range C_n.disc.core ∩ T_base = (range C_c.disc.core ∩ T_base) \ {p} := by
        rw [hCo_n, ← hp_eq]; exact hInter₁
      have hCn_sub2 : range C_n.disc.core ∩ T_base ⊆ range C₂.disc.core ∩ T_base := by
        rw [hCn_inter]; exact sdiff_subset.trans hSub2
      have hCn_Hsub : {u : Euc2 | u ∈ K_base_ext ∧ Q_b 0 u ∈ range C_n.disc.core} ⊆ insert (γ_re 1) H_cur := by
        intro u ⟨huK, huC⟩
        rw [hCo_n] at huC
        have huQ : Q_b 0 u ∈ Q_s := ⟨euc2ProdToEuc4 (u, 0), ⟨(hKbe_sub huK).1, by simp⟩, rfl⟩
        rcases hQsub₁ ⟨huC, huQ⟩ with hq | ⟨hC, _⟩
        · left
          have h1 : euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (γ_re 1, 0) :=
            (hleft_b _ (hKbe_sub huK).1).symm.trans
              ((congrArg inv_b hq).trans (hleft_b _ (hγW 1 (by simp) 0 (by simpa using hrout0.le))))
          have h2 := congrArg (fun z => (euc4ToEuc2Prod z).1) h1
          simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using h2
        · exact Or.inr (hHsub ⟨huK, hC⟩)
      have hCn_nc : (range C_n.disc.core ∩ T_base).ncard ≤ m := by
        have hpM : p ∈ range C_c.disc.core ∩ T_base := ⟨hpC, hpT⟩
        rw [hCn_inter, Set.ncard_sdiff_singleton_of_mem hpM]; omega
      obtain ⟨K_r, Φ_r, C_out, hKr_cpt, hKr_sub, hΦr_out, hFr_r, hCo_r, hCopt_r, hG_r, hsi_r, hgm_r, hD_r⟩ :=
        ih C_n (insert (γ_re 1) H_cur) hG_n hCn_DK hCn_sub2 (hHfin.insert _) hCn_Hsub hCn_nc
      refine ⟨K_L ∪ K_r, Φ₁.trans Φ_r, C_out, hKL_cpt.union hKr_cpt,
        union_subset (hKL_safe.trans sdiff_subset) hKr_sub,
        fun x hx => by change Φ_r (Φ₁ x) = x; rw [hΦ₁_KL x (fun h => hx (Or.inl h)), hΦr_out x (fun h => hx (Or.inr h))],
        by rw [hFr_r, hFr_n, ← image_comp]; rfl,
        by rw [hCo_r, hCo_n, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_out.disc u = Φ_r (Φ₁ (discCoreMap4D C_c.disc u)); rw [hCopt_r, hCopt_n],
        hG_r, hsi_r.trans hsi_n, hgm_r.trans hgm_n, hD_r⟩

/-! ## Section 4 — Combined `A/B`-Slab & Full Core-Surface Clearing (`p1bStep3_clear_surfaceStage_core_and_slabs`) -/

private lemma ft03c2b1b_basis_disj_coreSurface {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) :
    Disjoint (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
      S.toThickened.coreSurface := by
  rw [disjoint_left]; intro y hyB hyC
  have hv_norm1 : ∃ θ φ v : Euc2, ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ ‖v‖ = 1 ∧
      torusThickMap θ φ v ∈ modelPuncturedTorus4D ∧ y = S.torusMap j (torusThickMap θ φ v) := by
    rcases hyB with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine ⟨p.1.1.1, rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0,
        rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0,
        mem_sphere_zero_iff_norm.mp p.2, by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0],
        by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0], torusBasisAMap_mem_model p, S.basisA_eq j p⟩
    · refine ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0, p.1.1.1,
        rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0,
        by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0], mem_sphere_zero_iff_norm.mp p.2,
        by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0], torusBasisBMap_mem_model p, S.basisB_eq j p⟩
  obtain ⟨θ, φ, v, hθn, hφn, hvn, hmod1, hy1⟩ := hv_norm1
  have hy_torCore : y ∈ S.torusMap j '' modelPuncturedTorusCore := by
    rw [S.coreSurface_eq] at hyC
    rcases hyC with ⟨_, ⟨p, ⟨hp_base, hv0⟩, rfl⟩, hEq⟩ | hmem
    · have hinter : y ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 p, ⟨p, hp_base, rfl⟩, hEq⟩, ⟨_, hmod1, hy1.symm⟩⟩
      rw [S.base_inter_torus j] at hinter
      obtain ⟨_, ⟨q, hq_sm, rfl⟩, hEq_q⟩ := hinter
      have hpq : q = p := isEmbedding_handleToEuc4.injective
        (S.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase S.genus_pos j hq_sm, rfl⟩
          ⟨p, hp_base, rfl⟩ (hEq_q.trans hEq.symm))
      rw [← hEq]; exact p1bStep3_baseSeamCore_subset_torusCore S j ⟨_, ⟨p, ⟨hpq ▸ hq_sm, hv0⟩, rfl⟩, rfl⟩
    · rcases mem_iUnion.mp hmem with ⟨l, z, hz_core, hEq⟩
      have hlj : l = j := by
        by_contra hne
        have hz_mod : z ∈ modelPuncturedTorus4D := by
          rcases hz_core with ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
        exact disjoint_left.mp (S.torus_pw_disjoint hne) ⟨z, hz_mod, hEq⟩ ⟨_, hmod1, hy1.symm⟩
      subst hlj; exact ⟨z, hz_core, hEq⟩
  rcases hy_torCore with ⟨_, ⟨⟨θ', φ'⟩, hq', rfl⟩, hEq2⟩
  have hmod2 : torusThickMap θ' φ' 0 ∈ modelPuncturedTorus4D :=
    ⟨((θ', φ'), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq', trivial⟩, rfl⟩
  have hz_eq := S.injOn_torus j hmod1 hmod2 (hy1.symm.trans hEq2.symm)
  have hi1 := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith : ‖v‖ < 2)
  have hi2 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2)
    (mem_sphere_zero_iff_norm.mp φ'.2) (by simp : ‖(0 : Euc2)‖ < 2)
  have hv0 : v = 0 := by rw [← hi1.2.2, hz_eq, hi2.2.2]
  rw [hv0, norm_zero] at hvn; norm_num at hvn

private lemma ft03c2b1b_basis_disj_torusInt {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j l : Fin S.toThickened.genus) :
    Disjoint (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
      (S.torusMap l '' modelPuncturedTorus4DInt) := by
  rw [disjoint_left]; intro y hyB hyI
  have hy_int : y ∈ S.toThickened.intSet := by
    rw [S.intSet_eq]; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hyI⟩))
  rcases hyB with hyA | hyB'
  · exact (S.basisA_subset_bdry j hyA).2 hy_int
  · exact (S.basisB_subset_bdry j hyB').2 hy_int

private lemma ft03c2b1b_exists_torus_openEmb
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb) :
    ∃ (W_big : Fin S.toThickened.genus → Set Euc4) (inv_big : Fin S.toThickened.genus → M → Euc4),
      (∀ j, IsOpen (W_big j) ∧ modelPuncturedTorus4D ⊆ W_big j ∧
        W_big j ⊆ S.torusOpenDom j ∧ W_big j ⊆ torusThickOpenDom ∧
        IsOpen (S.torusMap j '' W_big j) ∧
        S.torusMap j '' W_big j ⊆ V_amb ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_big j) (S.torusMap j '' W_big j) ∧
        (∀ z ∈ W_big j, inv_big j (S.torusMap j z) = z) ∧
        (∀ y ∈ S.torusMap j '' W_big j, S.torusMap j (inv_big j y) = y)) ∧
      Pairwise (fun j₁ j₂ : Fin S.toThickened.genus =>
        Disjoint (S.torusMap j₁ '' W_big j₁) (S.torusMap j₂ '' W_big j₂)) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine (hcl.isCompact.prod isCompact_univ).image ?_
    exact ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hKtor_cpt : ∀ j : Fin g, IsCompact (S.torusMap j '' modelPuncturedTorus4D) := fun j =>
    htor_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))
  have hδ_h : ∀ j : Fin g, ∃ δ > 0,
      Metric.thickening δ (S.torusMap j '' modelPuncturedTorus4D) ⊆
        V_amb ∩ (⋃ l : {l : Fin g // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D)ᶜ := fun j => by
    have hcl : IsClosed (⋃ l : {l : Fin g // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun l => (hKtor_cpt l.1).isClosed
    refine (hKtor_cpt j).exists_thickening_subset_open (hVamb_open.inter hcl.isOpen_compl) fun y hy => ⟨hVamb_tor j hy, ?_⟩
    intro hU; rcases mem_iUnion.mp hU with ⟨⟨l, hne⟩, hl⟩
    exact Set.disjoint_left.mp (S.torus_pw_disjoint hne) hl hy
  choose δ_h hδh_pos hδh_sub using hδ_h
  let sδ : Finset ℝ := Finset.univ.image δ_h
  have hsδ_ne : sδ.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let δ_all : ℝ := sδ.min' hsδ_ne
  have hδall_pos : 0 < δ_all := by
    dsimp only [δ_all]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hδh_pos j
  have hδall_le : ∀ j : Fin g, δ_all ≤ δ_h j := fun j =>
    Finset.min'_le sδ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let V_j : Fin g → Set M := fun j => Metric.thickening (δ_all / 2) (S.torusMap j '' modelPuncturedTorus4D)
  have hVj_open : ∀ j : Fin g, IsOpen (V_j j) := fun _ => Metric.isOpen_thickening
  have hVj_sub : ∀ j : Fin g, V_j j ⊆ V_amb := fun j =>
    (Metric.thickening_mono (by linarith only [hδall_pos, hδall_le j]) _).trans ((hδh_sub j).trans inter_subset_left)
  have hVj_pw : Pairwise (fun j₁ j₂ : Fin g => Disjoint (V_j j₁) (V_j j₂)) := fun j k hjk => by
    dsimp only; rw [Set.disjoint_left]; intro x hxj hxk
    rcases Metric.mem_thickening_iff.mp hxj with ⟨a, ha, hda⟩
    rcases Metric.mem_thickening_iff.mp hxk with ⟨b, hb, hdb⟩
    have hab : dist b a < δ_h j := by
      calc dist b a ≤ dist b x + dist x a := dist_triangle b x a
        _ = dist x b + dist x a := by rw [dist_comm b x]
        _ < δ_all / 2 + δ_all / 2 := add_lt_add hdb hda
        _ = δ_all := by ring
        _ ≤ δ_h j := hδall_le j
    exact (hδh_sub j (Metric.mem_thickening_iff.mpr ⟨a, ha, hab⟩)).2 (mem_iUnion.mpr ⟨⟨k, Ne.symm hjk⟩, hb⟩)
  have hW_ex : ∀ j : Fin g, ∃ (W : Set Euc4) (inv : M → Euc4),
      IsOpen W ∧ modelPuncturedTorus4D ⊆ W ∧
      W ⊆ S.torusOpenDom j ∧ W ⊆ torusThickOpenDom ∧
      IsOpen (S.torusMap j '' W) ∧ S.torusMap j '' W ⊆ V_j j ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (S.torusMap j '' W) ∧
      (∀ z ∈ W, inv (S.torusMap j z) = z) ∧
      (∀ y ∈ S.torusMap j '' W, S.torusMap j (inv y) = y) := fun j => by
    let U0 : Set Euc4 := (S.torusOpenDom j ∩ torusThickOpenDom) ∩ S.torusMap j ⁻¹' V_j j
    have hU0_open : IsOpen U0 :=
      (S.contMDiffOn_torusMap j).continuousOn.mono inter_subset_left |>.isOpen_inter_preimage
        ((S.isOpen_torusOpenDom j).inter isOpen_torusThickOpenDom) (hVj_open j)
    have htor_U0 : modelPuncturedTorus4D ⊆ U0 := fun z hz =>
      ⟨⟨S.torus_subset_dom j hz, modelPuncturedTorus4D_subset_openDom hz⟩,
        Metric.self_subset_thickening (by positivity) _ ⟨z, hz, rfl⟩⟩
    obtain ⟨W, inv, hW_open, htor_W, hW_U0, -, hFW_open, hinv_cd, hleft, hright⟩ :=
      exists_open_diffeo_of_compact_injOn hU0_open htor_cpt htor_U0
        ((S.contMDiffOn_torusMap j).mono (inter_subset_left.trans inter_subset_left))
        (fun z hz => S.bij_fderiv_torusMap j z hz.1.1) (S.injOn_torus j)
    exact ⟨W, inv, hW_open, htor_W, fun _ hz => (hW_U0 hz).1.1, fun _ hz => (hW_U0 hz).1.2,
      hFW_open, by rintro _ ⟨z, hz, rfl⟩; exact (hW_U0 hz).2, hinv_cd, hleft, hright⟩
  choose W_big inv_big hW_open htor_W hW_dom hW_tdom hFW_open hFW_Vj hinv_cd hleft hright using hW_ex
  exact ⟨W_big, inv_big, fun j => ⟨hW_open j, htor_W j, hW_dom j, hW_tdom j, hFW_open j,
    (hFW_Vj j).trans (hVj_sub j), hinv_cd j, hleft j, hright j⟩,
    fun j₁ j₂ hne => (hVj_pw hne).mono (hFW_Vj j₁) (hFW_Vj j₂)⟩

set_option maxHeartbeats 1200000 in
/-- **Surface-Stage `A/B`-Slab & Core-Surface Clearing (`p1bStep3_clear_surfaceStage_core_and_slabs`)**:
Clears a generic 2-disc core `C` off ALL of `S.toThickened.coreSurface` AND all torus `A/B`-slabs
(width `w₀ ∈ (0, 1/16)`) via a compactly supported ambient diffeomorphism inside `Ω_S`, keeping
compact `K_prot` AND all `range (basisA j).map ∪ range (basisB j).map` completely disjoint while
preserving `P1BStep2GenericCap`, `discSelfInterSignSum`, and `𝓝ˢ attachingCircle` germ! -/
theorem p1bStep3_clear_surfaceStage_core_and_slabs
    (orient : SmoothOrientation4D M) {K_obs K_S : Set M}
    {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    {Ω_S K_prot : Set M} (hΩS_o : IsOpen Ω_S) (hKp_cpt : IsCompact K_prot)
    (hS_sub_Ω : S.toThickened.thickening ⊆ Ω_S)
    {b_C : FramedDiskBoundary M K_obs}
    (hΩ_obs : Disjoint Ω_S K_obs) (hΩ_bC : Disjoint Ω_S (range b_C.map))
    (hKp_disj_core : Disjoint K_prot S.toThickened.coreSurface)
    (hKp_disj_int : ∀ j : Fin S.toThickened.genus, Disjoint K_prot (S.torusMap j '' modelPuncturedTorus4DInt))
    (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    (hC_disj_Kp : Disjoint (range C.disc.core) K_prot)
    (hC_disj_basis : ∀ j : Fin S.toThickened.genus,
      Disjoint (range C.disc.core) (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C) (w₀ : ℝ),
      IsCompact K_supp ∧ K_supp ⊆ Ω_S ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      0 < w₀ ∧ w₀ < 1 / 16 ∧
      Disjoint (range C'.disc.core)
        (K_prot ∪ S.toThickened.coreSurface ∪
          ⋃ j : Fin S.toThickened.genus,
            p1bStep3_torusSlabA S j w₀ ∪ p1bStep3_torusSlabB S j w₀ ∪
              range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let g := S.toThickened.genus
  -- Fold `⋃ j, (range (basisA j).map ∪ range (basisB j).map)` into `K_prot'`:
  let K_prot' : Set M := K_prot ∪ ⋃ j : Fin g, (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
  have hKp'_cpt : IsCompact K_prot' := hKp_cpt.union <| isCompact_iUnion fun j =>
    (isCompact_range (S.toThickened.basisA j).isEmbedding.continuous).union
      (isCompact_range (S.toThickened.basisB j).isEmbedding.continuous)
  have hKp'_disj_core : Disjoint K_prot' S.toThickened.coreSurface :=
    disjoint_union_left.mpr ⟨hKp_disj_core, disjoint_iUnion_left.mpr fun j => ft03c2b1b_basis_disj_coreSurface S j⟩
  have hKp'_disj_int : ∀ l : Fin g, Disjoint K_prot' (S.torusMap l '' modelPuncturedTorus4DInt) := fun l =>
    disjoint_union_left.mpr ⟨hKp_disj_int l, disjoint_iUnion_left.mpr fun j => ft03c2b1b_basis_disj_torusInt S j l⟩
  have hC_disj_Kp' : Disjoint (range C.disc.core) K_prot' :=
    disjoint_union_right.mpr ⟨hC_disj_Kp, disjoint_iUnion_right.mpr hC_disj_basis⟩
  -- Pairwise-disjoint open embeddings `(W_big j, S.torusMap j, inv_big j)` inside `Ω_S`:
  have hVamb_tor : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ Ω_S := fun j =>
    (subset_iUnion (fun l : Fin g => S.torusMap l '' modelPuncturedTorus4D) j).trans
      (subset_union_right.trans (S.thickening_eq ▸ hS_sub_Ω))
  obtain ⟨W_big, inv_big, hWb, hWb_pw⟩ :=
    ft03c2b1b_exists_torus_openEmb S Ω_S hΩS_o hVamb_tor
  have hTint_sub_Wb (j : Fin g) : S.torusMap j '' modelPuncturedTorus4DInt ⊆ S.torusMap j '' W_big j :=
    image_mono fun _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, _⟩, hEq⟩ => by
      have h1' : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := h1
      exact hEq ▸ (hWb j).2.1 ⟨((θ, φ), v), ⟨le_of_lt h1', trivial⟩, rfl⟩
  -- Step S-1: Iteratively clear `A_slab(j, w_j) ∪ B_slab(j, w_j)` across all `j : Fin g`!
  have hStep1 : ∀ (k : ℕ), k ≤ g →
      ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M) (C₁ : SmoothCap4D b_C) (w₁ : ℝ),
        IsCompact K_s ∧ K_s ⊆ ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4DInt ∧
        (∀ x ∉ K_s, Φ x = x) ∧
        range C₁.disc.framing = Φ '' range C.disc.framing ∧
        range C₁.disc.core = Φ '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C₁.disc u = Φ (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap orient C₁ ∧
        discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C.disc ∧
        ((C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        0 < w₁ ∧ w₁ < 1 / 16 ∧
        Disjoint (range C₁.disc.core) K_prot' ∧
        (∀ j : Fin g, j.1 < k →
          Disjoint (range C₁.disc.core) (p1bStep3_torusSlabA S j w₁ ∪ p1bStep3_torusSlabB S j w₁)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨∅, SmoothDiffeo4D.refl M, C, 1 / 32, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hGen, rfl, EventuallyEq.rfl,
        by norm_num, by norm_num, hC_disj_Kp', fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hmg
      obtain ⟨K_a, Φ_a, C_a, w_a, hKa_cpt, hKa_sub, hΦa_out, hFra, hCoa, hCopta, hGa, hsia, hgma,
          hwa0, hwa16, hCa_Kp', hCa_slabs⟩ := ih (Nat.le_of_succ_le hmg)
      let j₀ : Fin g := ⟨m, hmg⟩
      have hTint_Ω : S.torusMap j₀ '' modelPuncturedTorus4DInt ⊆ Ω_S :=
        (hTint_sub_Wb j₀).trans (hWb j₀).2.2.2.2.2.1
      have hCa_A : Disjoint (range C_a.disc.core) (range (S.toThickened.basisA j₀).map) :=
        hCa_Kp'.mono_right (subset_union_left.trans ((subset_iUnion (fun l : Fin g =>
          range (S.toThickened.basisA l).map ∪ range (S.toThickened.basisB l).map) j₀).trans subset_union_right))
      have hCa_B : Disjoint (range C_a.disc.core) (range (S.toThickened.basisB j₀).map) :=
        hCa_Kp'.mono_right (subset_union_right.trans ((subset_iUnion (fun l : Fin g =>
          range (S.toThickened.basisA l).map ∪ range (S.toThickened.basisB l).map) j₀).trans subset_union_right))
      obtain ⟨K_b, Φ_b, C_b, w_b, hwb0, hwb16, hKb_cpt, hKb_sub, hΦb_out, hFrb, hCob, hCoptb, hGb, hsib, hgmb, hCb_A, hCb_B⟩ :=
        p1bStep3_torus_clear_AB_slabs orient S j₀ (hWb j₀).1 (hWb j₀).2.2.2.1 (hWb j₀).2.2.1 (hWb j₀).2.1
          (hWb j₀).2.2.2.2.1 (hWb j₀).2.2.2.2.2.2.1 (hWb j₀).2.2.2.2.2.2.2.1 (hWb j₀).2.2.2.2.2.2.2.2
          C_a hGa (hΩ_obs.mono_left hTint_Ω) (hΩ_bC.mono_left hTint_Ω) hCa_A hCa_B
      let w_n := min w_a w_b
      have hKb_sub_u : K_b ⊆ ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4DInt :=
        hKb_sub.trans (subset_iUnion (fun j : Fin g => S.torusMap j '' modelPuncturedTorus4DInt) j₀)
      have hCb_Kp' : Disjoint (range C_b.disc.core) K_prot' := by
        rw [hCob, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKp
        by_cases hyK : y ∈ K_b
        · have hΦK : Φ_b y ∈ K_b := by
            by_contra hnot; exact hnot ((Φ_b.injective (hΦb_out _ hnot)).symm ▸ hyK)
          exact disjoint_left.mp (hKp'_disj_int j₀) hKp (hKb_sub hΦK)
        · rw [hΦb_out y hyK] at hKp; exact disjoint_left.mp hCa_Kp' hy hKp
      have hCb_slabs : ∀ j : Fin g, j.1 < m + 1 →
          Disjoint (range C_b.disc.core) (p1bStep3_torusSlabA S j w_n ∪ p1bStep3_torusSlabB S j w_n) := fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have hjne : j ≠ j₀ := fun h => by rw [h] at hlt; exact lt_irrefl m hlt
          have hKb_disj_j : Disjoint K_b (p1bStep3_torusSlabA S j w_n ∪ p1bStep3_torusSlabB S j w_n) := by
            have hsub_j : p1bStep3_torusSlabA S j w_n ∪ p1bStep3_torusSlabB S j w_n ⊆ S.torusMap j '' modelPuncturedTorus4D :=
              union_subset (p1bStep3_torusSlabA_isCompact_and_sub S j (lt_min hwa0 hwb0).le
                ((min_le_left _ _).trans (by linarith))).2.1
                (p1bStep3_torusSlabB_isCompact_and_sub S j (lt_min hwa0 hwb0).le
                  ((min_le_left _ _).trans (by linarith))).2.1
            exact (hWb_pw hjne).symm.mono (hKb_sub.trans (hTint_sub_Wb j₀)) (hsub_j.trans (image_mono (hWb j).2.1))
          rw [hCob, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hSl
          by_cases hyK : y ∈ K_b
          · have hΦK : Φ_b y ∈ K_b := by
              by_contra hnot; exact hnot ((Φ_b.injective (hΦb_out _ hnot)).symm ▸ hyK)
            exact disjoint_left.mp hKb_disj_j hΦK hSl
          · rw [hΦb_out y hyK] at hSl
            exact disjoint_left.mp ((hCa_slabs j hlt).mono_right (union_subset_union
              (p1bStep3_torusSlabA_mono S j (min_le_left _ _))
              (p1bStep3_torusSlabB_mono S j (min_le_left _ _)))) hy hSl
        · have hjeq : j = j₀ := Fin.ext heq
          subst hjeq
          exact disjoint_union_right.mpr
            ⟨hCb_A.mono_right (p1bStep3_torusSlabA_mono S j₀ (min_le_right _ _)),
             hCb_B.mono_right (p1bStep3_torusSlabB_mono S j₀ (min_le_right _ _))⟩
      refine ⟨K_a ∪ K_b, Φ_a.trans Φ_b, C_b, w_n, hKa_cpt.union hKb_cpt, union_subset hKa_sub hKb_sub_u,
        fun x hx => by change Φ_b (Φ_a x) = x; rw [hΦa_out x (fun h => hx (Or.inl h)), hΦb_out x (fun h => hx (Or.inr h))],
        by rw [hFrb, hFra, ← image_comp]; rfl,
        by rw [hCob, hCoa, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_b.disc u = Φ_b (Φ_a (discCoreMap4D C.disc u)); rw [hCoptb, hCopta],
        hGb, hsib.trans hsia, hgmb.trans hgma, lt_min hwa0 hwb0, (min_le_left _ _).trans_lt hwa16,
        hCb_Kp', hCb_slabs⟩
  obtain ⟨K_1, Φ_1, C_1, w_1, hK1_cpt, hK1_sub_u, hΦ1_out, hFr1, hCo1, hCopt1, hG1, hsi1, hgm1,
      hw10, hw116, hC1_Kp', hC1_slabs⟩ := hStep1 g le_rfl
  have hK1_sub_Ω : K_1 ⊆ Ω_S := hK1_sub_u.trans (iUnion_subset fun j => (hTint_sub_Wb j).trans (hWb j).2.2.2.2.2.1)
  -- Step S-2a: Iteratively clear `S.torusMap j '' modelPuncturedTorusCore` across all `j : Fin g`,
  -- keeping `K_prot' ∪ ⋃ l, A_slab(l, w_1 / 4) ∪ B_slab(l, w_1 / 4)` disjoint!
  let w₀ : ℝ := w_1 / 4
  have hw0 : 0 < w₀ := by positivity
  have hw016 : w₀ < 1 / 16 := by dsimp [w₀]; linarith
  let K_slabs0 : Set M := ⋃ l : Fin g, (p1bStep3_torusSlabA S l w₀ ∪ p1bStep3_torusSlabB S l w₀)
  have hKsl0_cpt : IsCompact K_slabs0 := isCompact_iUnion fun l =>
    (p1bStep3_torusSlabA_isCompact_and_sub S l hw0.le (by linarith)).1.union
      (p1bStep3_torusSlabB_isCompact_and_sub S l hw0.le (by linarith)).1
  have hStep2a : ∀ (k : ℕ), k ≤ g →
      ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M) (C₂ : SmoothCap4D b_C),
        IsCompact K_s ∧ K_s ⊆ Ω_S ∧ (∀ x ∉ K_s, Φ x = x) ∧
        range C₂.disc.framing = Φ '' range C_1.disc.framing ∧
        range C₂.disc.core = Φ '' range C_1.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C₂.disc u = Φ (discCoreMap4D C_1.disc u)) ∧
        P1BStep2GenericCap orient C₂ ∧
        discSelfInterSignSum orient C₂.disc = discSelfInterSignSum orient C_1.disc ∧
        ((C₂.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_1.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C₂.disc.core) (K_prot' ∪ K_slabs0) ∧
        (∀ j : Fin g, j.1 < k → Disjoint (range C₂.disc.core) (S.torusMap j '' modelPuncturedTorusCore)) ∧
        (∀ j : Fin g, k ≤ j.1 →
          Disjoint (range C₂.disc.core) (p1bStep3_torusSlabA S j w_1 ∪ p1bStep3_torusSlabB S j w_1)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨∅, SmoothDiffeo4D.refl M, C_1, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hG1, rfl, EventuallyEq.rfl,
        disjoint_union_right.mpr ⟨hC1_Kp', disjoint_iUnion_right.mpr fun l =>
          (hC1_slabs l l.2).mono_right (union_subset_union
            (p1bStep3_torusSlabA_mono S l (by dsimp [w₀]; linarith))
            (p1bStep3_torusSlabB_mono S l (by dsimp [w₀]; linarith)))⟩,
        fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ => hC1_slabs j j.2⟩
    | succ m ih =>
      intro hmg
      obtain ⟨K_a, Φ_a, C_a, hKa_cpt, hKa_sub, hΦa_out, hFra, hCoa, hCopta, hGa, hsia, hgma,
          hCa_KpSl, hCa_prev, hCa_rem⟩ := ih (Nat.le_of_succ_le hmg)
      let j₀ : Fin g := ⟨m, hmg⟩
      let K_prevCores : Set M := ⋃ l : {l : Fin g // l.1 < m}, S.torusMap l.1 '' modelPuncturedTorusCore
      have hKpc_cpt : IsCompact K_prevCores := isCompact_iUnion fun l => by
        have hcore_cpt : IsCompact modelPuncturedTorusCore := by
          have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
          have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
            (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
              (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
          exact hcl.isCompact.image (ft03c2_contDiff_torusThickMap.continuous.comp
            (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const))
        exact hcore_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap l.1).continuousOn.mono
          (fun _ ⟨q, hq, hEq⟩ => hEq ▸ S.torus_subset_dom l.1 ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩))
      let K_keep_j : Set M := (K_prot' ∪ K_slabs0) ∪ K_prevCores
      have hKkj_cpt : IsCompact K_keep_j := (hKp'_cpt.union hKsl0_cpt).union hKpc_cpt
      have hCa_Kkj : Disjoint (range C_a.disc.core) K_keep_j :=
        disjoint_union_right.mpr ⟨hCa_KpSl, disjoint_iUnion_right.mpr fun l => hCa_prev l.1 l.2⟩
      have hKkj_disj_sq : Disjoint K_keep_j
          (S.torusMap j₀ '' (ft03c2b1b_torusSqMap ''
            {z : Euc4 | |(euc4ToEuc2Prod z).1 0| ≤ Real.pi - w_1 / 2 ∧
              |(euc4ToEuc2Prod z).1 1| ≤ Real.pi - w_1 / 2 ∧
              (1 / 16 : ℝ) ≤ ft03c2b1b_sqDist (euc4ToEuc2Prod z).1 ∧ (euc4ToEuc2Prod z).2 = 0})) := by
        rw [disjoint_left]; rintro y hyK ⟨_, ⟨z, ⟨ha, hb, hd, hv0⟩, rfl⟩, hy_eq⟩
        have hz_core : ft03c2b1b_torusSqMap z ∈ modelPuncturedTorusCore := by
          refine ⟨(⟨rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0,
              mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0])⟩,
            ⟨rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0,
              mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0])⟩), hd, ?_⟩
          dsimp [ft03c2b1b_torusSqMap]; rw [hv0]
        have hz_mod : ft03c2b1b_torusSqMap z ∈ modelPuncturedTorus4D := by
          rcases hz_core with ⟨q, hq, hEq⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, hEq⟩
        have hy_tor : y ∈ S.torusMap j₀ '' modelPuncturedTorus4D := ⟨_, hz_mod, hy_eq⟩
        rcases hyK with (hyKp' | hySl) | hyPc
        · exact disjoint_left.mp hKp'_disj_core hyKp' (by rw [S.coreSurface_eq]; exact Or.inr (mem_iUnion.mpr ⟨j₀, _, hz_core, hy_eq⟩))
        · rcases mem_iUnion.mp hySl with ⟨l, hl⟩
          have hlj : l = j₀ := by
            by_contra hne
            have hy_l : y ∈ S.torusMap l '' modelPuncturedTorus4D := by
              rcases hl with hA | hB
              · exact (p1bStep3_torusSlabA_isCompact_and_sub S l hw0.le (by linarith)).2.1 hA
              · exact (p1bStep3_torusSlabB_isCompact_and_sub S l hw0.le (by linarith)).2.1 hB
            exact disjoint_left.mp (S.torus_pw_disjoint hne) hy_l hy_tor
          subst hlj
          rcases hl with ⟨_, ⟨θ, φ, v, hθn, hφn, hφ0, hφ_ang, _, _, hvn, rfl⟩, hy_l⟩ |
              ⟨_, ⟨θ, φ, v, hθn, hφn, hθ0, hθ_ang, _, _, hvn, rfl⟩, hy_l⟩
          · have hmod_l : torusThickMap θ φ v ∈ modelPuncturedTorus4D := by
              have hφ_neg := ft03c2_theta0_le_neg_half hφn hφ0 (hφ_ang.trans (by linarith))
              have hdist : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
                have := ft03c2b_torusDist_ge_of_neg_half hφ_neg; nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
              exact ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
                ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist, trivial⟩, rfl⟩
            have hz_eq := S.injOn_torus j₀ hz_mod hmod_l (hy_eq.trans hy_l.symm)
            have hi1 := ft03c2_torusThickInv_leftInverse
              (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0] : ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0‖ = 1)
              (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0] : ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0‖ = 1)
              (by rw [hv0]; simp : ‖(euc4ToEuc2Prod z).2‖ < 2)
            have hi2 := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith)
            have hφ_eq : rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0 = φ := by
              rw [← hi1.2.1]; change torusThickInvPhi (ft03c2b1b_torusSqMap z) = φ; rw [hz_eq, hi2.2.1]
            exact ft03c2b1b_not_slab_of_angle_le (half_pos hw10) (by linarith) hb ⟨hφ_eq.symm ▸ hφ0, by
              rw [hφ_eq]; dsimp [w₀] at hφ_ang; linarith⟩
          · have hmod_l : torusThickMap θ φ v ∈ modelPuncturedTorus4D := by
              have hθ_neg := ft03c2_theta0_le_neg_half hθn hθ0 (hθ_ang.trans (by linarith))
              have hdist : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
                have := ft03c2b_torusDist_ge_of_neg_half hθ_neg; nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
              exact ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφn⟩),
                ⟨v, mem_closedBall_zero_iff.mpr hvn⟩), ⟨hdist, trivial⟩, rfl⟩
            have hz_eq := S.injOn_torus j₀ hz_mod hmod_l (hy_eq.trans hy_l.symm)
            have hi1 := ft03c2_torusThickInv_leftInverse
              (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0] : ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0‖ = 1)
              (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0] : ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0‖ = 1)
              (by rw [hv0]; simp : ‖(euc4ToEuc2Prod z).2‖ < 2)
            have hi2 := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith)
            have hθ_eq : rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0 = θ := by
              rw [← hi1.1]; change torusThickInvTheta (ft03c2b1b_torusSqMap z) = θ; rw [hz_eq, hi2.1]
            exact ft03c2b1b_not_slab_of_angle_le (half_pos hw10) (by linarith) ha ⟨hθ_eq.symm ▸ hθ0, by
              rw [hθ_eq]; dsimp [w₀] at hθ_ang; linarith⟩
        · rcases mem_iUnion.mp hyPc with ⟨l, z', hz', hEq'⟩
          have hne : l.1 ≠ j₀ := fun h => by have hv : l.1.1 = m := congrArg Fin.val h; have hl := l.2; omega
          have hz'_mod : z' ∈ modelPuncturedTorus4D := by
            rcases hz' with ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
          exact disjoint_left.mp (S.torus_pw_disjoint hne) ⟨z', hz'_mod, hEq'⟩ hy_tor
      obtain ⟨K_b, Φ_b, C_b, hKb_cpt, hKb_sub, hΦb_out, hFrb, hCob, hCoptb, hGb, hsib, hgmb, hCb_D⟩ :=
        ft03c2b1b_clear_single_torus_core orient S j₀ (hWb j₀).1 (hWb j₀).2.1 (hWb j₀).2.2.1 (hWb j₀).2.2.2.1
          (hWb j₀).2.2.2.2.1 (hWb j₀).2.2.2.2.2.2.1 (hWb j₀).2.2.2.2.2.2.2.1 (hWb j₀).2.2.2.2.2.2.2.2
          hKkj_cpt (hΩ_obs.mono_left (hWb j₀).2.2.2.2.2.1) (hΩ_bC.mono_left (hWb j₀).2.2.2.2.2.1)
          C_a hGa hCa_Kkj hw10 hw116
          ((hCa_rem j₀ le_rfl).mono_right subset_union_left)
          ((hCa_rem j₀ le_rfl).mono_right subset_union_right) hKkj_disj_sq
      refine ⟨K_a ∪ K_b, Φ_a.trans Φ_b, C_b, hKa_cpt.union hKb_cpt,
        union_subset hKa_sub (hKb_sub.trans (hWb j₀).2.2.2.2.2.1),
        fun x hx => by change Φ_b (Φ_a x) = x; rw [hΦa_out x (fun h => hx (Or.inl h)), hΦb_out x (fun h => hx (Or.inr h))],
        by rw [hFrb, hFra, ← image_comp]; rfl,
        by rw [hCob, hCoa, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_b.disc u = Φ_b (Φ_a (discCoreMap4D C_1.disc u)); rw [hCoptb, hCopta],
        hGb, hsib.trans hsia, hgmb.trans hgma,
        hCb_D.mono_right (subset_union_left.trans subset_union_left),
        fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hCb_D.mono_right ((subset_iUnion (fun l : {l : Fin g // l.1 < m} =>
              S.torusMap l.1 '' modelPuncturedTorusCore) ⟨j, hlt⟩).trans (subset_union_right.trans subset_union_left))
          · exact (Fin.ext heq : j = j₀) ▸ hCb_D.mono_right subset_union_right,
        fun j hj => by
          have hjne : j ≠ j₀ := fun h => by rw [h] at hj; exact Nat.not_succ_le_self m hj
          have hsub_j : p1bStep3_torusSlabA S j w_1 ∪ p1bStep3_torusSlabB S j w_1 ⊆ S.torusMap j '' W_big j :=
            (union_subset (p1bStep3_torusSlabA_isCompact_and_sub S j hw10.le (by linarith)).2.1
              (p1bStep3_torusSlabB_isCompact_and_sub S j hw10.le (by linarith)).2.1).trans (image_mono (hWb j).2.1)
          rw [hCob, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hSl
          by_cases hyK : y ∈ K_b
          · have hΦK : Φ_b y ∈ K_b := by
              by_contra hnot; exact hnot ((Φ_b.injective (hΦb_out _ hnot)).symm ▸ hyK)
            exact disjoint_left.mp (hWb_pw hjne).symm (hKb_sub hΦK) (hsub_j hSl)
          · rw [hΦb_out y hyK] at hSl
            exact disjoint_left.mp (hCa_rem j (Nat.le_of_succ_le hj)) hy hSl⟩
  obtain ⟨K_2a, Φ_2a, C_2a, hK2a_cpt, hK2a_sub, hΦ2a_out, hFr2a, hCo2a, hCopt2a, hG2a, hsi2a, hgm2a,
      hC2a_KpSl, hC2a_cores, _⟩ := hStep2a g le_rfl
  -- Step S-2b: Clear `S.baseMap '' (handleToEuc4 '' (puncturedDiscBase ∩ {v = 0}))` keeping
  -- `K_keep_base := K_prot' ∪ K_slabs0 ∪ ⋃ j, S.torusMap j '' modelPuncturedTorusCore` disjoint!
  let K_allCores : Set M := ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorusCore
  have hKac_cpt : IsCompact K_allCores := isCompact_iUnion fun j => by
    have hcore_cpt : IsCompact modelPuncturedTorusCore := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
      have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      exact hcl.isCompact.image (ft03c2_contDiff_torusThickMap.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const))
    exact hcore_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono
      (fun _ ⟨q, hq, hEq⟩ => hEq ▸ S.torus_subset_dom j ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩))
  let K_keep_base : Set M := (K_prot' ∪ K_slabs0) ∪ K_allCores
  have hKkb_cpt : IsCompact K_keep_base := (hKp'_cpt.union hKsl0_cpt).union hKac_cpt
  have hC2a_Kkb : Disjoint (range C_2a.disc.core) K_keep_base :=
    disjoint_union_right.mpr ⟨hC2a_KpSl, disjoint_iUnion_right.mpr fun j => hC2a_cores j j.2⟩
  have hSeam_sub : ∀ j : Fin g,
      S.baseMap '' (handleToEuc4 '' (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) ⊆ K_keep_base := fun j =>
    (p1bStep3_baseSeamCore_subset_torusCore S j).trans
      ((subset_iUnion (fun l : Fin g => S.torusMap l '' modelPuncturedTorusCore) j).trans subset_union_right)
  have hKkb_disj_intBase : Disjoint K_keep_base
      (S.baseMap '' (handleToEuc4 '' {p : StandardHandle |
        (∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖) ∧ (p.2 : Euc2) = 0})) := by
    rw [disjoint_left]; rintro y hyK ⟨_, ⟨p, ⟨hp_str, hv0⟩, rfl⟩, rfl⟩
    have hp_base : p ∈ puncturedDiscBase g S.genus_pos := fun j => (hp_str j).le
    have hy_in_tor : ∀ j : Fin g, S.baseMap (handleToEuc4 p) ∉ S.torusMap j '' modelPuncturedTorus4D := fun j htor => by
      have hinter : S.baseMap (handleToEuc4 p) ∈
          (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g S.genus_pos)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 p, ⟨p, hp_base, rfl⟩, rfl⟩, htor⟩
      rw [S.base_inter_torus j] at hinter
      obtain ⟨_, ⟨q, hq_sm, rfl⟩, hEq⟩ := hinter
      have hqp : q = p := isEmbedding_handleToEuc4.injective
        (S.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase S.genus_pos j hq_sm, rfl⟩ ⟨p, hp_base, rfl⟩ hEq)
      rw [hqp] at hq_sm
      exact (ne_of_gt (hp_str j)) hq_sm
    rcases hyK with (hyKp' | hySl) | hyAc
    · exact disjoint_left.mp hKp'_disj_core hyKp'
        (by rw [S.coreSurface_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp_base, hv0⟩, rfl⟩, rfl⟩)
    · rcases mem_iUnion.mp hySl with ⟨j, hA | hB⟩
      · exact hy_in_tor j ((p1bStep3_torusSlabA_isCompact_and_sub S j hw0.le (by linarith)).2.1 hA)
      · exact hy_in_tor j ((p1bStep3_torusSlabB_isCompact_and_sub S j hw0.le (by linarith)).2.1 hB)
    · rcases mem_iUnion.mp hyAc with ⟨j, _, ⟨q, hq, rfl⟩, hEq⟩
      exact hy_in_tor j ⟨_, ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩, hEq⟩
  have hBase_Ω : S.baseMap '' (handleToEuc4 '' puncturedDiscBase g S.genus_pos) ⊆ Ω_S :=
    subset_union_left.trans (S.thickening_eq ▸ hS_sub_Ω)
  obtain ⟨K_2b, Φ_2b, C_out, hK2b_cpt, hK2b_sub, hΦ2b_out, hFr2b, hCo2b, hCopt2b, hG2b, hsi2b, hgm2b, hD_out⟩ :=
    ft03c2b1b_clear_base_core orient S hΩS_o hKkb_cpt hBase_Ω hΩ_obs hΩ_bC C_2a hG2a hC2a_Kkb hSeam_sub hKkb_disj_intBase
  refine ⟨K_1 ∪ (K_2a ∪ K_2b), Φ_1.trans (Φ_2a.trans Φ_2b), C_out, w₀,
    hK1_cpt.union (hK2a_cpt.union hK2b_cpt), union_subset hK1_sub_Ω (union_subset hK2a_sub hK2b_sub),
    fun x hx => by
      change Φ_2b (Φ_2a (Φ_1 x)) = x
      rw [hΦ1_out x (fun h => hx (Or.inl h)), hΦ2a_out x (fun h => hx (Or.inr (Or.inl h))),
        hΦ2b_out x (fun h => hx (Or.inr (Or.inr h)))],
    by rw [hFr2b, hFr2a, hFr1, ← image_comp, ← image_comp]; rfl,
    by rw [hCo2b, hCo2a, hCo1, ← image_comp, ← image_comp]; rfl,
    fun u => by change discCoreMap4D C_out.disc u = Φ_2b (Φ_2a (Φ_1 (discCoreMap4D C.disc u))); rw [hCopt2b, hCopt2a, hCopt1],
    hG2b, (hsi2b.trans hsi2a).trans hsi1, (hgm2b.trans hgm2a).trans hgm1, hw0, hw016, ?_⟩
  refine hD_out.mono_right ?_
  rintro x ((hxKp | hxCore) | hxU)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hxKp)))
  · rw [S.coreSurface_eq] at hxCore
    rcases hxCore with hxBase | hxTor
    · exact Or.inr hxBase
    · exact Or.inl (Or.inr hxTor)
  · rcases mem_iUnion.mp hxU with ⟨j, ((hxA | hxB) | hxBA) | hxBB⟩
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hxA⟩)))
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hxB⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hxBA⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hxBB⟩))))

end SurfaceCoreClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_torusSlabA_isCompact_and_sub
#print axioms Poincare4DModern.Core.p1bStep3_torusSlabB_isCompact_and_sub
#print axioms Poincare4DModern.Core.p1bStep3_baseSeamCore_subset_torusCore
#print axioms Poincare4DModern.Core.p1bStep3_clear_surfaceStage_core_and_slabs
