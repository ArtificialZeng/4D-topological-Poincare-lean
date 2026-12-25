-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusLocalFill4D.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Canon4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A3_Height2Model4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3ManifoldMeridianTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4Prop16_2Realization4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Local Embedded Puncture Handle + Height-2 Stage-2 Upgrade Engine (Swarm Stage 4)

Pushes A3's compiled unit-handle punctured torus + embedded basis caps
(`exists_unitHandle_localTorus_and_caps_A3`) and universal embedded-cap height-1 upgrade
(`upgrade_embedded_cap_to_height1_A3`) forward through any locally injective regular handle chart
`F : Euc4 → M` around a puncture `(u, δ)`.

This module is reusable for:
- every dummy puncture (`u j ∉ whitneyBad k`),
- every "kept" puncture of a Whitney double-point pair (both cross-disc and self-intersection), and
- the full Stage 1 + Stage 2 assembly on embedded Whitney discs (`∀ k, whitneyBad k = ∅`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Helpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Extensionality for `FramedDiskBoundary` from equality of underlying maps. -/
theorem framedDiskBoundary_ext_map {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁.map = b₂.map) : b₁ = b₂ := by
  cases b₁; cases b₂
  simp only at h
  subst h
  rfl

/-- Transport a height-1 smooth model grope across a boundary equality. -/
def grope1CastBoundary {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁ = b₂) (G : SmoothModelGrope4D b₁ 1) : SmoothModelGrope4D b₂ 1 :=
  h ▸ G

@[simp] lemma grope1CastBoundary_carrier {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁ = b₂) (G : SmoothModelGrope4D b₁ 1) :
    (grope1CastBoundary h G).carrier = G.carrier := by subst h; rfl

@[simp] lemma grope1CastBoundary_bodyCarrier {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁ = b₂) (G : SmoothModelGrope4D b₁ 1) :
    (grope1CastBoundary h G).bodyCarrier = G.bodyCarrier := by subst h; rfl

@[simp] lemma grope1CastBoundary_openCapsCarrier {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁ = b₂) (G : SmoothModelGrope4D b₁ 1) :
    (grope1CastBoundary h G).openCapsCarrier = G.openCapsCarrier := by subst h; rfl

lemma grope1CastBoundary_finiteA {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁ = b₂) (G : SmoothModelGrope4D b₁ 1)
    (hfin : ∀ l, (G.childA l).disc.doublePoints.Finite) :
    ∀ l, ((grope1CastBoundary h G).childA l).disc.doublePoints.Finite := by subst h; exact hfin

lemma grope1CastBoundary_finiteB {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁ = b₂) (G : SmoothModelGrope4D b₁ 1)
    (hfin : ∀ l, (G.childB l).disc.doublePoints.Finite) :
    ∀ l, ((grope1CastBoundary h G).childB l).disc.doublePoints.Finite := by subst h; exact hfin

/-- Affine scaling map `(x, v) ↦ (u + δ • x, v)` sending the unit handle `ClosedD2 × ClosedD2`
onto `closedBall u δ × ClosedD2`. -/
def swarmAffineHandle (u : Euc2) (δ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (u + δ • euc4FstCLM z, euc4SndCLM z)

/-- Inverse of `swarmAffineHandle u δ` for `δ ≠ 0`. -/
def swarmAffineHandleInv (u : Euc2) (δ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (δ⁻¹ • (euc4FstCLM z - u), euc4SndCLM z)

lemma contDiff_swarmAffineHandle (u : Euc2) (δ : ℝ) :
    ContDiff ℝ ∞ (swarmAffineHandle u δ) :=
  euc2ProdToEuc4CLM.contDiff.comp
    ((contDiff_const.add (euc4FstCLM.contDiff.const_smul δ)).prodMk euc4SndCLM.contDiff)

lemma contDiff_swarmAffineHandleInv (u : Euc2) (δ : ℝ) :
    ContDiff ℝ ∞ (swarmAffineHandleInv u δ) :=
  euc2ProdToEuc4CLM.contDiff.comp
    (((euc4FstCLM.contDiff.sub contDiff_const).const_smul δ⁻¹).prodMk euc4SndCLM.contDiff)

lemma swarmAffineHandle_leftInverse (u : Euc2) {δ : ℝ} (hδ : δ ≠ 0) :
    LeftInverse (swarmAffineHandleInv u δ) (swarmAffineHandle u δ) := by
  intro z
  change euc2ProdToEuc4 (δ⁻¹ • ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 - u),
    (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = z
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, inv_smul_smul₀ hδ]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma swarmAffineHandle_rightInverse (u : Euc2) {δ : ℝ} (hδ : δ ≠ 0) :
    RightInverse (swarmAffineHandleInv u δ) (swarmAffineHandle u δ) := by
  intro z
  change euc2ProdToEuc4 (u + δ • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
    (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = z
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_inv_smul₀ hδ, add_sub_cancel]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma swarmAffineHandle_bijective (u : Euc2) {δ : ℝ} (hδ : δ ≠ 0) :
    Bijective (swarmAffineHandle u δ) :=
  ⟨(swarmAffineHandle_leftInverse u hδ).injective,
   (swarmAffineHandle_rightInverse u hδ).surjective⟩

lemma swarmAffineHandle_bij_fderiv (u : Euc2) {δ : ℝ} (hδ : δ ≠ 0) (z : Euc4) :
    Bijective (fderiv ℝ (swarmAffineHandle u δ) z) := by
  have h1 := (contDiff_swarmAffineHandle u δ).differentiable (by simp) z
  have h2 := (contDiff_swarmAffineHandleInv u δ).differentiable (by simp) (swarmAffineHandle u δ z)
  have hcomp : (fderiv ℝ (swarmAffineHandleInv u δ) (swarmAffineHandle u δ z)).comp
      (fderiv ℝ (swarmAffineHandle u δ) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1,
      show swarmAffineHandleInv u δ ∘ swarmAffineHandle u δ = id from
        funext (swarmAffineHandle_leftInverse u hδ), fderiv_id]
  have hinj : Injective (fderiv ℝ (swarmAffineHandle u δ) z) := fun v₁ v₂ hv => by
    have hL := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₁) hcomp
    have hR := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hL hR
    rw [← hL, ← hR, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma swarmAffineHandle_fst (u : Euc2) (δ : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (swarmAffineHandle u δ z)).1 = u + δ • (euc4ToEuc2Prod z).1 := by
  unfold swarmAffineHandle
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rfl

lemma swarmAffineHandle_snd (u : Euc2) (δ : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (swarmAffineHandle u δ z)).2 = (euc4ToEuc2Prod z).2 := by
  unfold swarmAffineHandle
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rfl

lemma swarmAffineHandle_image_handle (u : Euc2) {δ : ℝ} (hδ : 0 < δ) (hu : ‖u‖ + δ < 1) :
    swarmAffineHandle u δ '' Set.range handleToEuc4 =
      handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u‖ ≤ δ} := by
  ext y; constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    have hnorm : ‖u + δ • (p.1 : Euc2)‖ ≤ 1 := by
      have h1 : ‖δ • (p.1 : Euc2)‖ ≤ δ := by
        rw [norm_smul, Real.norm_of_nonneg hδ.le]
        exact mul_le_of_le_one_right hδ.le (mem_closedBall_zero_iff.mp p.1.2)
      linarith [norm_add_le u (δ • (p.1 : Euc2))]
    refine ⟨(⟨u + δ • (p.1 : Euc2), mem_closedBall_zero_iff.mpr hnorm⟩, p.2), ?_, ?_⟩
    · change ‖u + δ • (p.1 : Euc2) - u‖ ≤ δ
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      exact mul_le_of_le_one_right hδ.le (mem_closedBall_zero_iff.mp p.1.2)
    · change euc2ProdToEuc4 (u + δ • (p.1 : Euc2), (p.2 : Euc2)) =
        swarmAffineHandle u δ (handleToEuc4 p)
      unfold swarmAffineHandle handleToEuc4
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  · rintro ⟨p, hp, rfl⟩
    have hx : ‖δ⁻¹ • ((p.1 : Euc2) - u)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_le_iff₀ hδ, mul_one]
      exact hp
    let q : StandardHandle := (⟨δ⁻¹ • ((p.1 : Euc2) - u), mem_closedBall_zero_iff.mpr hx⟩, p.2)
    refine ⟨handleToEuc4 q, ⟨q, rfl⟩, ?_⟩
    unfold swarmAffineHandle handleToEuc4
    simp only [q, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, smul_inv_smul₀ hδ.ne', add_sub_cancel]

lemma swarmAffineHandle_image_handleInterior (u : Euc2) {δ : ℝ} (hδ : 0 < δ) (hu : ‖u‖ + δ < 1) :
    swarmAffineHandle u δ '' (handleToEuc4 '' handleInterior) =
      handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u‖ < δ ∧ (p.2 : Euc2) ∈ OpenD2} := by
  ext y; constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp.1
    have hnorm : ‖u + δ • (p.1 : Euc2)‖ ≤ 1 := by
      have h1 : ‖δ • (p.1 : Euc2)‖ ≤ δ := by
        rw [norm_smul, Real.norm_of_nonneg hδ.le]
        exact mul_le_of_le_one_right hδ.le hp1.le
      linarith [norm_add_le u (δ • (p.1 : Euc2))]
    refine ⟨(⟨u + δ • (p.1 : Euc2), mem_closedBall_zero_iff.mpr hnorm⟩, p.2), ⟨?_, hp.2⟩, ?_⟩
    · change ‖u + δ • (p.1 : Euc2) - u‖ < δ
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      exact (mul_lt_mul_of_pos_left hp1 hδ).trans_eq (mul_one δ)
    · unfold swarmAffineHandle handleToEuc4
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have hx : ‖δ⁻¹ • ((p.1 : Euc2) - u)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_lt_iff₀ hδ, mul_one]
      exact hp1
    let q : StandardHandle := (⟨δ⁻¹ • ((p.1 : Euc2) - u), mem_closedBall_zero_iff.mpr hx.le⟩, p.2)
    refine ⟨handleToEuc4 q, ⟨q, ⟨mem_ball_zero_iff.mpr hx, hp2⟩, rfl⟩, ?_⟩
    unfold swarmAffineHandle handleToEuc4
    simp only [q, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, smul_inv_smul₀ hδ.ne', add_sub_cancel]

lemma swarmAffineHandle_mem_ball_iff (u : Euc2) {δ : ℝ} (hδ : 0 < δ) (z : Euc4) :
    ‖(euc4ToEuc2Prod (swarmAffineHandle u δ z)).1 - u‖ = δ * ‖(euc4ToEuc2Prod z).1‖ := by
  rw [swarmAffineHandle_fst, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]

lemma exists_open_convex_box_around_handle {U : Set Euc4} (hU : IsOpen U)
    (hSub : Set.range handleToEuc4 ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + ε ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + ε} ⊆ U := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK : IsCompact (Set.range handleToEuc4) := isCompact_range isEmbedding_handleToEuc4.continuous
  obtain ⟨r, hr_pos, hr_sub⟩ := hK.exists_thickening_subset_open hU hSub
  refine ⟨r / 2, half_pos hr_pos, fun z hz => hr_sub ?_⟩
  have hcl (x : Euc2) (hx : ‖x‖ < 1 + r / 2) : ∃ y : ClosedD2, ‖x - y.1‖ < r / 2 := by
    by_cases hle : ‖x‖ ≤ 1
    · exact ⟨⟨x, mem_closedBall_zero_iff.mpr hle⟩, by simpa using half_pos hr_pos⟩
    · push Not at hle
      have hpos : 0 < ‖x‖ := by linarith
      let y : Euc2 := ‖x‖⁻¹ • x
      have hy : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      refine ⟨⟨y, mem_closedBall_zero_iff.mpr hy.le⟩, ?_⟩
      have hsub : x - y = (1 - ‖x‖⁻¹) • x := by
        rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by
        have : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hle.le
        linarith), sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      linarith
  obtain ⟨y₁, hy₁⟩ := hcl (euc4ToEuc2Prod z).1 hz.1
  obtain ⟨y₂, hy₂⟩ := hcl (euc4ToEuc2Prod z).2 hz.2
  rw [Metric.mem_thickening_iff]
  refine ⟨handleToEuc4 (y₁, y₂), ⟨(y₁, y₂), rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖z - handleToEuc4 (y₁, y₂)‖ ^ 2 =
      ‖(euc4ToEuc2Prod z).1 - y₁.1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2 - y₂.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2]
    ring
  have h1 : ‖(euc4ToEuc2Prod z).1 - y₁.1‖ ^ 2 < (r / 2) ^ 2 :=
    pow_lt_pow_left₀ hy₁ (norm_nonneg _) (by norm_num)
  have h2 : ‖(euc4ToEuc2Prod z).2 - y₂.1‖ ^ 2 < (r / 2) ^ 2 :=
    pow_lt_pow_left₀ hy₂ (norm_nonneg _) (by norm_num)
  nlinarith [norm_nonneg (z - handleToEuc4 (y₁, y₂))]

lemma isOpen_box4D (R : ℝ) :
    IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < R ∧ ‖(euc4ToEuc2Prod z).2‖ < R} :=
  (isOpen_lt (euc4FstCLM.continuous.norm) continuous_const).inter
    (isOpen_lt (euc4SndCLM.continuous.norm) continuous_const)

lemma convex_box4D (R : ℝ) :
    Convex ℝ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < R ∧ ‖(euc4ToEuc2Prod z).2‖ < R} := by
  intro x hx y hy a b ha hb hab
  have hfst : (euc4ToEuc2Prod (a • x + b • y)).1 =
      a • (euc4ToEuc2Prod x).1 + b • (euc4ToEuc2Prod y).1 := by
    change euc4FstCLM (a • x + b • y) = a • euc4FstCLM x + b • euc4FstCLM y
    rw [map_add, map_smul, map_smul]
  have hsnd : (euc4ToEuc2Prod (a • x + b • y)).2 =
      a • (euc4ToEuc2Prod x).2 + b • (euc4ToEuc2Prod y).2 := by
    change euc4SndCLM (a • x + b • y) = a • euc4SndCLM x + b • euc4SndCLM y
    rw [map_add, map_smul, map_smul]
  constructor
  · rw [hfst]
    calc ‖a • (euc4ToEuc2Prod x).1 + b • (euc4ToEuc2Prod y).1‖
        ≤ ‖a • (euc4ToEuc2Prod x).1‖ + ‖b • (euc4ToEuc2Prod y).1‖ := norm_add_le _ _
      _ = a * ‖(euc4ToEuc2Prod x).1‖ + b * ‖(euc4ToEuc2Prod y).1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * R + b * R := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · have hb1 : b = 1 := by linarith
              subst hb1; simpa using hy.1
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.1 ha')
                (mul_le_mul_of_nonneg_left hy.1.le hb)
      _ = R := by rw [← add_mul, hab, one_mul]
  · rw [hsnd]
    calc ‖a • (euc4ToEuc2Prod x).2 + b • (euc4ToEuc2Prod y).2‖
        ≤ ‖a • (euc4ToEuc2Prod x).2‖ + ‖b • (euc4ToEuc2Prod y).2‖ := norm_add_le _ _
      _ = a * ‖(euc4ToEuc2Prod x).2‖ + b * ‖(euc4ToEuc2Prod y).2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * R + b * R := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · have hb1 : b = 1 := by linarith
              subst hb1; simpa using hy.2
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 ha')
                (mul_le_mul_of_nonneg_left hy.2.le hb)
      _ = R := by rw [← add_mul, hab, one_mul]

end Helpers

section LocalPunctureFill

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Complete Stage-1 punctured-torus chart AND upgraded Stage-2 height-1 gropes for a single
isolated embedded puncture ball `closedBall u δ × ClosedD2` inside a regular handle chart `F`. -/
structure SwarmLocalPunctureFill
    (K : Set M) (F : Euc4 → M) (V : Set Euc4) (u : Euc2) (δ : ℝ)
    (hδ : 0 < δ) (hu : ‖u‖ + δ < 1) where
  torusMap : Euc4 → M
  torusOpenDom : Set Euc4
  htor_open : IsOpen torusOpenDom
  htor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom
  htor_bij : ∀ z ∈ torusOpenDom,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z)
  htor_dom : modelPuncturedTorus4D ⊆ torusOpenDom
  htor_inj : Set.InjOn torusMap modelPuncturedTorus4D
  htor_sub : torusMap '' modelPuncturedTorus4D ⊆
    F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u‖ ≤ δ})
  htor_K : Disjoint (torusMap '' modelPuncturedTorus4D) K
  seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry
  hseam_glue : ∀ p : attachingRegion,
    F (handleToEuc4 (⟨u + δ • (p.1.1 : Euc2), by
      rw [mem_closedBall_zero_iff]
      calc ‖u + δ • (p.1.1 : Euc2)‖ ≤ ‖u‖ + ‖δ • (p.1.1 : Euc2)‖ := norm_add_le _ _
        _ = ‖u‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ.le,
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        _ ≤ 1 := hu.le⟩, p.1.2)) =
      torusMap (torusThickMap
        (seamParam ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1)
  hinter_local :
    (F '' (V ∩ {z : Euc4 | δ ≤ ‖(euc4ToEuc2Prod z).1 - u‖})) ∩
      (torusMap '' modelPuncturedTorus4D) =
    F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u‖ = δ})
  hseam_open_local : ∀ (p : StandardHandle),
    ‖(p.1 : Euc2) - u‖ = δ → (p.2 : Euc2) ∈ OpenD2 →
    ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
      W ⊆ F '' (V ∩ {z : Euc4 | δ < ‖(euc4ToEuc2Prod z).1 - u‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}) ∪
        (torusMap '' modelPuncturedTorus4DInt) ∪
        F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u‖ = δ} ∩
          {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}))
  bA : FramedDiskBoundary M K
  bB : FramedDiskBoundary M K
  hbA_map : ∀ p : attachingRegion, bA.map p = torusMap (torusBasisAMap p)
  hbB_map : ∀ p : attachingRegion, bB.map p = torusMap (torusBasisBMap p)
  GA : SmoothModelGrope4D bA 1
  GB : SmoothModelGrope4D bB 1
  hGA_sub : GA.carrier ⊆
    F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u‖ < δ ∧ (p.2 : Euc2) ∈ OpenD2})
  hGB_sub : GB.carrier ⊆
    F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u‖ < δ ∧ (p.2 : Euc2) ∈ OpenD2})
  hGA_GB_disj : Disjoint GA.carrier GB.carrier
  hGA_seam : GA.bodyCarrier ∩ torusMap '' modelPuncturedTorus4D = Set.range bA.map
  hGB_seam : GB.bodyCarrier ∩ torusMap '' modelPuncturedTorus4D = Set.range bB.map
  hGA_openCaps_disj_torus : Disjoint GA.openCapsCarrier (torusMap '' modelPuncturedTorus4D)
  hGB_openCaps_disj_torus : Disjoint GB.openCapsCarrier (torusMap '' modelPuncturedTorus4D)
  hGA_finA : ∀ l, (GA.childA l).disc.doublePoints.Finite
  hGA_finB : ∀ l, (GA.childB l).disc.doublePoints.Finite
  hGB_finA : ∀ l, (GB.childA l).disc.doublePoints.Finite
  hGB_finB : ∀ l, (GB.childB l).disc.doublePoints.Finite

private lemma comp_regular_on_open
    {F : Euc4 → M} {V : Set Euc4}
    (hV : IsOpen V) (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V)
    (hF_bij : ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    {g : Euc4 → Euc4} {z : Euc4}
    (hg : ContDiffAt ℝ ∞ g z) (hgz : g z ∈ V) (hg_bij : Function.Bijective (fderiv ℝ g z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (F (g z)) ∘ (F ∘ g)) z) := by
  let e := chartAt Euc4 (F (g z))
  have he := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F (g z)))
    (mem_chart_source Euc4 (F (g z)))
  have hFat : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F (g z) :=
    hF_cd.contMDiffAt (hV.mem_nhds hgz)
  have hcd := contMDiffAt_iff_contDiffAt.mp (he.comp (g z) hFat)
  rw [show e ∘ (F ∘ g) = (e ∘ F) ∘ g from rfl,
    fderiv_comp z (hcd.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  exact (hF_bij _ hgz).comp hg_bij

private lemma localFill_lift_cap
    {K : Set M} {Φ : Euc4 → M} {U : Set Euc4}
    (hU : IsOpen U) (hConv : Convex ℝ U)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    (hΦ_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_inj : Set.InjOn Φ U)
    (hHandle_U : Set.range handleToEuc4 ⊆ U)
    {b0 : FramedDiskBoundary Euc4 ∅} (C0 : SmoothCap4D b0)
    (hC0_sub : Set.range C0.disc.framing ⊆ Set.range handleToEuc4)
    (hC0_inj : Function.Injective C0.disc.framing)
    (bM : FramedDiskBoundary M K)
    (hbM : ∀ p : attachingRegion, bM.map p = Φ (b0.map p))
    (hCK : Disjoint (Φ '' Set.range C0.disc.framing) K) :
    ∃ CM : SmoothCap4D bM,
      (∀ p : StandardHandle, CM.disc.framing p = Φ (C0.disc.framing p)) ∧
      Function.Injective CM.disc.framing := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hKh_cpt : IsCompact (Set.range handleToEuc4) :=
    isCompact_range isEmbedding_handleToEuc4.continuous
  have h0U : (0 : Euc4) ∈ U := hHandle_U ⟨(⟨0, mem_closedBall_self zero_le_one⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩), by ext i; fin_cases i <;> rfl⟩
  obtain ⟨comp, hcomp_cd, hcomp_U, hcomp_fix⟩ :=
    exists_smooth_convex_compression_v3 hU hConv hKh_cpt hHandle_U h0U
  let Φg : Euc4 → M := Φ ∘ comp
  have hΦg_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φg :=
    hΦ_cd.comp_contMDiff hcomp_cd.contMDiff hcomp_U
  have hΦg_eq : ∀ z ∈ Set.range handleToEuc4, Φg z = Φ z := fun z hz =>
    congrArg Φ (hcomp_fix z hz).self_of_nhds
  let CM : SmoothCap4D bM := {
    disc := {
      framing := ⟨fun p => Φ (C0.disc.framing p),
        (hΦ_cd.continuousOn.comp_continuous C0.disc.framing.continuous
          fun p => hHandle_U (hC0_sub ⟨p, rfl⟩))⟩
      agrees_boundary := fun p => by
        change Φ (C0.disc.framing p.1) = bM.map p
        rw [C0.disc.agrees_boundary p, hbM p]
      disjoint_K := by
        change Disjoint (Set.range (Φ ∘ C0.disc.framing)) K
        rwa [Set.range_comp]
      locally_injective := fun p => ⟨Set.univ, Filter.univ_mem, fun x _ y _ heq =>
        hC0_inj (hΦ_inj (hHandle_U (hC0_sub ⟨x, rfl⟩)) (hHandle_U (hC0_sub ⟨y, rfl⟩)) heq)⟩
      extMap := Φg ∘ C0.disc.extMap
      contMDiff_extMap := hΦg_cd.comp C0.disc.contMDiff_extMap
      extMap_eq := fun p => by
        change Φg (C0.disc.extMap (handleToEuc4 p)) = Φ (C0.disc.framing p)
        rw [C0.disc.extMap_eq p]
        exact hΦg_eq _ (hC0_sub ⟨p, rfl⟩) }
    bij_fderiv := fun p => by
      have hz_h : C0.disc.extMap (handleToEuc4 p) ∈ Set.range handleToEuc4 := by
        rw [C0.disc.extMap_eq p]; exact hC0_sub ⟨p, rfl⟩
      have hgerm : comp =ᶠ[𝓝 (C0.disc.extMap (handleToEuc4 p))] id := hcomp_fix _ hz_h
      have hcont : ContinuousAt C0.disc.extMap (handleToEuc4 p) :=
        C0.disc.contMDiff_extMap.continuous.continuousAt
      have hev : (Φg ∘ C0.disc.extMap) =ᶠ[𝓝 (handleToEuc4 p)] (Φ ∘ C0.disc.extMap) := by
        filter_upwards [hcont.preimage_mem_nhds hgerm] with w hw
        exact congrArg Φ hw
      have hval : Φg (C0.disc.extMap (handleToEuc4 p)) = Φ (C0.disc.extMap (handleToEuc4 p)) :=
        hΦg_eq _ hz_h
      change Function.Bijective (fderiv ℝ
        (chartAt Euc4 (Φg (C0.disc.extMap (handleToEuc4 p))) ∘ (Φg ∘ C0.disc.extMap)) (handleToEuc4 p))
      rw [hval, (hev.fun_comp (chartAt Euc4 (Φ (C0.disc.extMap (handleToEuc4 p))))).fderiv_eq]
      exact comp_regular_on_open hU hΦ_cd hΦ_bij
        (contMDiffAt_iff_contDiffAt.mp C0.disc.contMDiff_extMap.contMDiffAt)
        (hHandle_U hz_h) (by simpa [chartAt_self_eq] using C0.bij_fderiv p)
    open_disj_bdy := by
      have hRange_b : Set.range bM.map = Φ '' Set.range b0.map := by
        ext y; constructor
        · rintro ⟨p, rfl⟩; exact ⟨b0.map p, ⟨p, rfl⟩, (hbM p).symm⟩
        · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, hbM p⟩
      rw [hRange_b]
      change Disjoint ((Φ ∘ C0.disc.framing) '' _) _
      rw [Set.image_comp]
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨z, ⟨p, hp, rfl⟩, rfl⟩ ⟨w, ⟨q, rfl⟩, hEq⟩
      have hzw : C0.disc.framing p = b0.map q := by
        apply hΦ_inj (hHandle_U (hC0_sub ⟨p, rfl⟩))
        · apply hHandle_U
          rw [← C0.disc.agrees_boundary q]
          exact hC0_sub ⟨q.1, rfl⟩
        · exact hEq.symm
      exact Set.disjoint_left.mp C0.open_disj_bdy ⟨p, hp, rfl⟩ ⟨q, hzw.symm⟩ }
  refine ⟨CM, fun _ => rfl, fun x y heq =>
    hC0_inj (hΦ_inj (hHandle_U (hC0_sub ⟨x, rfl⟩)) (hHandle_U (hC0_sub ⟨y, rfl⟩)) heq)⟩

private lemma localFill_inter_and_seam_open
    {F : Euc4 → M} {V : Set Euc4}
    (hV_open : IsOpen V)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V)
    (hF_bij : ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F V)
    {u : Euc2} {δ : ℝ} (hδ : 0 < δ) (hu : ‖u‖ + δ < 1)
    (hBall_V : handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u‖ ≤ δ} ⊆ V)
    {t0 : Euc4 → Euc4}
    (ht0_sub : t0 '' modelPuncturedTorus4D ⊆ Set.range handleToEuc4)
    (ht0_inter : t0 '' modelPuncturedTorus4D ∩ {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖} =
      Set.range standardUnitBoundaryA3.map)
    (ht0_open_seam : ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ = 1 → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set Euc4, IsOpen W ∧ handleToEuc4 p ∈ W ∧
        W ⊆ {z : Euc4 | 1 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1} ∪
            (t0 '' modelPuncturedTorus4DInt) ∪
            handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2)‖ = 1} ∩
              {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})) :
    let aff := swarmAffineHandle u δ
    let torusMap := (F ∘ aff) ∘ t0
    ((F '' (V ∩ {z : Euc4 | δ ≤ ‖(euc4ToEuc2Prod z).1 - u‖})) ∩
        (torusMap '' modelPuncturedTorus4D) =
      F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u‖ = δ})) ∧
    (∀ (p : StandardHandle), ‖(p.1 : Euc2) - u‖ = δ → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
        W ⊆ F '' (V ∩ {z : Euc4 | δ < ‖(euc4ToEuc2Prod z).1 - u‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}) ∪
          (torusMap '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u‖ = δ} ∩
            {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}))) := by
  intro aff torusMap
  have haff_cd : ContDiff ℝ ∞ aff := contDiff_swarmAffineHandle u δ
  have haff_bij_f : ∀ z, Bijective (fderiv ℝ aff z) := swarmAffineHandle_bij_fderiv u hδ.ne'
  let U0 : Set Euc4 := aff ⁻¹' V
  have hU0_open : IsOpen U0 := hV_open.preimage haff_cd.continuous
  have hHandle_U0 : Set.range handleToEuc4 ⊆ U0 := fun z hz =>
    hBall_V ((swarmAffineHandle_image_handle u hδ hu) ▸ ⟨z, hz, rfl⟩)
  let Φ : Euc4 → M := F ∘ aff
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U0 :=
    hF_cd.comp haff_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hΦ_bij : ∀ z ∈ U0, Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z) := fun z hz =>
    comp_regular_on_open hV_open hF_cd hF_bij haff_cd.contDiffAt hz (haff_bij_f z)
  constructor
  · ext y; constructor
    · rintro ⟨⟨z, ⟨hzV, hzGe⟩, rfl⟩, ⟨w, hw, hEq⟩⟩
      have htw_h : t0 w ∈ Set.range handleToEuc4 := ht0_sub ⟨w, hw, rfl⟩
      have htw_U0 : t0 w ∈ U0 := hHandle_U0 htw_h
      have haff_eq : aff (t0 w) = z := hF_inj htw_U0 hzV hEq
      have ht0_ge : 1 ≤ ‖(euc4ToEuc2Prod (t0 w)).1‖ := by
        have hzGe' : δ ≤ ‖(euc4ToEuc2Prod z).1 - u‖ := hzGe
        have hn := swarmAffineHandle_mem_ball_iff u hδ (t0 w)
        change ‖(euc4ToEuc2Prod (aff (t0 w))).1 - u‖ = δ * ‖(euc4ToEuc2Prod (t0 w)).1‖ at hn
        rw [haff_eq] at hn
        nlinarith
      have hmem_inter : t0 w ∈ t0 '' modelPuncturedTorus4D ∩ {x : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod x).1‖} :=
        ⟨⟨w, hw, rfl⟩, ht0_ge⟩
      rw [ht0_inter] at hmem_inter
      rcases hmem_inter with ⟨q, hqEq⟩
      have hq_norm : ‖u + δ • (q.1.1 : Euc2)‖ ≤ 1 := by
        have h1 : ‖δ • (q.1.1 : Euc2)‖ = δ := by
          rw [norm_smul, Real.norm_of_nonneg hδ.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
        linarith [norm_add_le u (δ • (q.1.1 : Euc2))]
      let p : StandardHandle := (⟨u + δ • (q.1.1 : Euc2), mem_closedBall_zero_iff.mpr hq_norm⟩, q.1.2)
      refine ⟨handleToEuc4 p, ⟨p, ?_, rfl⟩, ?_⟩
      · change ‖u + δ • (q.1.1 : Euc2) - u‖ = δ
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
          mem_sphere_zero_iff_norm.mp q.2, mul_one]
      · rw [← haff_eq, ← hqEq]
        congr 1
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have h1 : handleToEuc4 p ∈ V ∩ {z : Euc4 | δ ≤ ‖(euc4ToEuc2Prod z).1 - u‖} :=
        ⟨hBall_V ⟨p, hp.le, rfl⟩, by
          change δ ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - u‖
          rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp.ge⟩
      refine ⟨⟨handleToEuc4 p, h1, rfl⟩, ?_⟩
      have hsn : ‖δ⁻¹ • ((p.1 : Euc2) - u)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), hp, inv_mul_cancel₀ hδ.ne']
      let q : attachingRegion :=
        ⟨(⟨δ⁻¹ • ((p.1 : Euc2) - u), mem_closedBall_zero_iff.mpr hsn.le⟩, p.2),
          mem_sphere_zero_iff_norm.mpr hsn⟩
      have hmem_t : handleToEuc4 q.1 ∈ t0 '' modelPuncturedTorus4D := by
        have h : handleToEuc4 q.1 ∈ Set.range standardUnitBoundaryA3.map := ⟨q, rfl⟩
        rw [← ht0_inter] at h; exact h.1
      rcases hmem_t with ⟨w, hw, hwEq⟩
      refine ⟨w, hw, ?_⟩
      change F (aff (t0 w)) = F (handleToEuc4 p)
      rw [hwEq]; congr 1
      unfold aff swarmAffineHandle handleToEuc4
      simp only [q, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, smul_inv_smul₀ hδ.ne', add_sub_cancel]
  · intro p hp hpv
    have hsn : ‖δ⁻¹ • ((p.1 : Euc2) - u)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), hp, inv_mul_cancel₀ hδ.ne']
    let q0 : StandardHandle :=
      (⟨δ⁻¹ • ((p.1 : Euc2) - u), mem_closedBall_zero_iff.mpr hsn.le⟩, p.2)
    have haff_q0 : aff (handleToEuc4 q0) = handleToEuc4 p := by
      unfold aff swarmAffineHandle handleToEuc4
      simp only [q0, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, smul_inv_smul₀ hδ.ne', add_sub_cancel]
    obtain ⟨W0, hW0_open, hq0_W0, hW0_sub⟩ := ht0_open_seam q0 hsn hpv
    let W1 : Set Euc4 := W0 ∩ U0
    have hW1_open : IsOpen W1 := hW0_open.inter hU0_open
    have hq0_W1 : handleToEuc4 q0 ∈ W1 := ⟨hq0_W0, hHandle_U0 ⟨q0, rfl⟩⟩
    refine ⟨Φ '' W1,
      isOpen_image_of_contMDiffOn_bijective_fderiv hU0_open hΦ_cd hΦ_bij hW1_open inter_subset_right,
      ⟨handleToEuc4 q0, hq0_W1, congrArg F haff_q0⟩, ?_⟩
    rintro _ ⟨z, ⟨hzW0, hzU0⟩, rfl⟩
    rcases hW0_sub hzW0 with (⟨hz1, hz2⟩ | ⟨w, hw, rfl⟩) | ⟨q, ⟨hq1, hq2⟩, rfl⟩
    · left; left
      refine ⟨aff z, ⟨hzU0, ?_, ?_⟩, rfl⟩
      · have hn := swarmAffineHandle_mem_ball_iff u hδ z
        change ‖(euc4ToEuc2Prod (aff z)).1 - u‖ = δ * ‖(euc4ToEuc2Prod z).1‖ at hn
        rw [hn]; nlinarith
      · rw [swarmAffineHandle_snd]; exact hz2
    · left; right
      exact ⟨w, hw, rfl⟩
    · right
      have hqn : ‖u + δ • (q.1 : Euc2)‖ ≤ 1 := by
        have h1 : ‖δ • (q.1 : Euc2)‖ = δ := by
          rw [norm_smul, Real.norm_of_nonneg hδ.le, hq1, mul_one]
        linarith [norm_add_le u (δ • (q.1 : Euc2))]
      let q' : StandardHandle := (⟨u + δ • (q.1 : Euc2), mem_closedBall_zero_iff.mpr hqn⟩, q.2)
      refine ⟨handleToEuc4 q', ⟨q', ⟨?_, hq2⟩, rfl⟩, ?_⟩
      · change ‖u + δ • (q.1 : Euc2) - u‖ = δ
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le, hq1, mul_one]
      · congr 1

private lemma localFill_upgrade_cap_seam
    {K : Set M} {Φ : Euc4 → M} {U0 : Set Euc4}
    (hΦ_inj : Set.InjOn Φ U0) (hHandle_U0 : Set.range handleToEuc4 ⊆ U0)
    {t0 : Euc4 → Euc4} (ht0_sub : t0 '' modelPuncturedTorus4D ⊆ Set.range handleToEuc4)
    {b0 : FramedDiskBoundary Euc4 ∅} (C0 : SmoothCap4D b0)
    (hC0_sub : Set.range C0.disc.framing ⊆ Set.range handleToEuc4)
    (hC0_disj : Disjoint (C0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (t0 '' modelPuncturedTorus4D))
    {bM : FramedDiskBoundary M K} (CM : SmoothCap4D bM)
    (hCM_eq : ∀ p : StandardHandle, CM.disc.framing p = Φ (C0.disc.framing p))
    (hCM_inj : Function.Injective CM.disc.framing)
    (hbM_in_tor : Set.range bM.map ⊆ (Φ ∘ t0) '' modelPuncturedTorus4D) :
    ∃ G : SmoothModelGrope4D bM 1,
      G.carrier ⊆ Φ '' Set.range C0.disc.framing ∧
      G.bodyCarrier ∩ (Φ ∘ t0) '' modelPuncturedTorus4D = Set.range bM.map ∧
      Disjoint G.openCapsCarrier ((Φ ∘ t0) '' modelPuncturedTorus4D) ∧
      (∀ l, (G.childA l).disc.doublePoints.Finite) ∧
      (∀ l, (G.childB l).disc.doublePoints.Finite) := by
  obtain ⟨G, _, hG_car, hG_body, _, _, _, hG_dpA, hG_dpB, _⟩ :=
    upgrade_embedded_cap_to_height1_A3 CM hCM_inj
  have hCM_range : Set.range CM.disc.framing = Φ '' Set.range C0.disc.framing := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨C0.disc.framing p, ⟨p, rfl⟩, (hCM_eq p).symm⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, hCM_eq p⟩
  have hCM_open : CM.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      Φ '' (C0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    ext y; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨C0.disc.framing p, ⟨p, hp, rfl⟩, (hCM_eq p).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, hCM_eq p⟩
  have hG_open_sub : G.openCapsCarrier ⊆
      CM.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    intro y hy
    have hcar : y ∈ G.carrier := by
      rw [SmoothModelGrope4D.carrier]; right
      rcases hy with hA | hB
      · rcases mem_iUnion.mp hA with ⟨l, ⟨p, _, rfl⟩⟩; exact Or.inl (mem_iUnion.mpr ⟨l, ⟨p, rfl⟩⟩)
      · rcases mem_iUnion.mp hB with ⟨l, ⟨p, _, rfl⟩⟩; exact Or.inr (mem_iUnion.mpr ⟨l, ⟨p, rfl⟩⟩)
    have hnotb : y ∉ Set.range bM.map := by
      have h3 : Disjoint G.openCapsCarrier G.stage.toThickened.thickening :=
        Disjoint.union_left
          (disjoint_iUnion_left.mpr fun l =>
            (G.child_openCaps_disj_body (.inl l)).mono_right (subset_union_left.trans subset_union_left))
          (disjoint_iUnion_left.mpr fun l =>
            (G.child_openCaps_disj_body (.inr l)).mono_right (subset_union_left.trans subset_union_left))
      exact fun hb => Set.disjoint_left.mp (h3.mono_right G.stage.toThickened.bdry_subset) hy hb
    rcases hG_car hcar with ⟨p, rfl⟩
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact ⟨p, hp, rfl⟩
    · have hpn : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
        (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
      exact (hnotb ⟨q, (CM.disc.agrees_boundary q).symm⟩).elim
  have hOpen_disj : Disjoint (CM.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      ((Φ ∘ t0) '' modelPuncturedTorus4D) := by
    rw [hCM_open]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
    have htw_h : t0 w ∈ Set.range handleToEuc4 := ht0_sub ⟨w, hw, rfl⟩
    have hz_h : z ∈ Set.range handleToEuc4 := hC0_sub ((Set.image_subset_range _ _) hz)
    exact Set.disjoint_left.mp hC0_disj hz ⟨w, hw, hΦ_inj (hHandle_U0 htw_h) (hHandle_U0 hz_h) hEq⟩
  refine ⟨G, hCM_range ▸ hG_car, ?_, hOpen_disj.mono_left hG_open_sub,
    fun l => by rw [hG_dpA l]; exact Set.finite_empty,
    fun l => by rw [hG_dpB l]; exact Set.finite_empty⟩
  refine subset_antisymm ?_ ?_
  · rintro y ⟨hyB, hyT⟩
    by_contra hnot
    exact Set.disjoint_left.mp hOpen_disj (hG_body ⟨hyB, hnot⟩) hyT
  · intro y hy
    exact ⟨(G.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy,
      hbM_in_tor hy⟩

private def localFillBoundary {K : Set M} {Φ : Euc4 → M} {U0 : Set Euc4}
    (hEmb_Φ : IsEmbedding (fun x : U0 => Φ x.1))
    (b0 : FramedDiskBoundary Euc4 ∅)
    (hb0_U0 : Set.range b0.map ⊆ U0)
    (hK : Disjoint (Φ '' Set.range b0.map) K) : FramedDiskBoundary M K where
  map := Φ ∘ b0.map
  isEmbedding := hEmb_Φ.comp (b0.isEmbedding.codRestrict (s := U0) fun p => hb0_U0 ⟨p, rfl⟩)
  disjoint_obstacle := by rwa [Set.range_comp]

/-- **Universal Local Puncture Fill (`exists_swarm_local_puncture_fill`)**:
Inside ANY locally injective smooth regular handle neighborhood `V` of `closedBall u δ × ClosedD2`,
constructs a regular embedded punctured torus gluing cleanly onto `∂(closedBall u δ) × D²`
together with upgraded Stage-2 height-1 gropes `GA, GB` strictly inside
`F '' (handleToEuc4 '' {p | ‖p.1 - u‖ < δ ∧ p.2 ∈ OpenD2})`. -/
theorem exists_swarm_local_puncture_fill
    {K : Set M} {F : Euc4 → M} {V : Set Euc4}
    (hV_open : IsOpen V)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V)
    (hF_bij : ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F V)
    {u : Euc2} {δ : ℝ} (hδ : 0 < δ) (hu : ‖u‖ + δ < 1)
    (hBall_V : handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u‖ ≤ δ} ⊆ V)
    (hBall_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u‖ ≤ δ})) K) :
    Nonempty (SwarmLocalPunctureFill K F V u δ hδ hu) := by
  classical
  let aff := swarmAffineHandle u δ
  have haff_cd : ContDiff ℝ ∞ aff := contDiff_swarmAffineHandle u δ
  have haff_bij_f : ∀ z, Bijective (fderiv ℝ aff z) := swarmAffineHandle_bij_fderiv u hδ.ne'
  have haff_inj : Injective aff := (swarmAffineHandle_bijective u hδ.ne').1
  let U0 : Set Euc4 := aff ⁻¹' V
  have hU0_open : IsOpen U0 := hV_open.preimage haff_cd.continuous
  have hHandle_U0 : Set.range handleToEuc4 ⊆ U0 := by
    intro z hz
    change aff z ∈ V
    exact hBall_V ((swarmAffineHandle_image_handle u hδ hu) ▸ ⟨z, hz, rfl⟩)
  obtain ⟨ε, hε, hBox_U0⟩ := exists_open_convex_box_around_handle hU0_open hHandle_U0
  let Ubox : Set Euc4 :=
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + ε ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + ε}
  have hUbox_open : IsOpen Ubox := isOpen_box4D (1 + ε)
  have hUbox_conv : Convex ℝ Ubox := convex_box4D (1 + ε)
  have hHandle_Ubox : Set.range handleToEuc4 ⊆ Ubox := by
    rintro _ ⟨p, rfl⟩
    refine ⟨?_, ?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1‖ < 1 + ε
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2]
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2‖ < 1 + ε
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]
  let Φ : Euc4 → M := F ∘ aff
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U0 :=
    hF_cd.comp haff_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hΦ_bij : ∀ z ∈ U0, Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z) := fun z hz =>
    comp_regular_on_open hV_open hF_cd hF_bij haff_cd.contDiffAt hz (haff_bij_f z)
  have hΦ_inj : Set.InjOn Φ U0 := fun x hx y hy heq => haff_inj (hF_inj hx hy heq)
  obtain ⟨t0, tDom0, bA0, bB0, CA0, CB0, htDom0_open, ht0_cd, ht0_bij, hmod_tDom0, ht0_inj,
    ht0_sub, ht0_glue, ht0_inter, ht0_open_seam, hbA0, hbB0, hCA0_int, hCB0_int,
    hCA0_disj, hCB0_disj, hCA0_inj, hCB0_inj, hCA0_CB0_disj⟩ :=
    exists_unitHandle_localTorus_and_caps_A3
  let torusMap : Euc4 → M := Φ ∘ t0
  let torusOpenDom : Set Euc4 := tDom0 ∩ t0 ⁻¹' U0
  have htor_open : IsOpen torusOpenDom := ht0_cd.continuousOn.isOpen_inter_preimage htDom0_open hU0_open
  have htor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom :=
    hΦ_cd.comp ((ht0_cd.mono inter_subset_left).contMDiffOn) inter_subset_right
  have htor_bij : ∀ z ∈ torusOpenDom,
      Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z) := fun z hz =>
    comp_regular_on_open hU0_open hΦ_cd hΦ_bij
      (ht0_cd.contDiffAt (htDom0_open.mem_nhds hz.1)) hz.2 (ht0_bij z hz.1)
  have htor_dom : modelPuncturedTorus4D ⊆ torusOpenDom := fun z hz =>
    ⟨hmod_tDom0 hz, hHandle_U0 (ht0_sub ⟨z, hz, rfl⟩)⟩
  have htor_inj : Set.InjOn torusMap modelPuncturedTorus4D := fun x hx y hy heq =>
    ht0_inj hx hy (hΦ_inj (hHandle_U0 (ht0_sub ⟨x, hx, rfl⟩)) (hHandle_U0 (ht0_sub ⟨y, hy, rfl⟩)) heq)
  have htor_sub : torusMap '' modelPuncturedTorus4D ⊆
      F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u‖ ≤ δ}) := by
    rw [← swarmAffineHandle_image_handle u hδ hu]
    change ((F ∘ aff) ∘ t0) '' modelPuncturedTorus4D ⊆ F '' (aff '' Set.range handleToEuc4)
    rw [Set.image_comp (F ∘ aff) t0, Set.image_comp F aff]
    exact Set.image_mono (Set.image_mono ht0_sub)
  have htor_K : Disjoint (torusMap '' modelPuncturedTorus4D) K := hBall_K.mono_left htor_sub
  have hOpen_Φ : IsOpenMap (fun x : U0 => Φ x.1) := by
    intro W hW
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
    rw [show (fun x : U0 => Φ x.1) '' (Subtype.val ⁻¹' W') = Φ '' (W' ∩ U0) by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, ⟨hx, x.2⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxu⟩, rfl⟩; exact ⟨⟨x, hxu⟩, hx, rfl⟩]
    exact isOpen_image_of_contMDiffOn_bijective_fderiv hU0_open hΦ_cd hΦ_bij
      (hW'.inter hU0_open) inter_subset_right
  have hEmb_Φ : IsEmbedding (fun x : U0 => Φ x.1) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hΦ_cd.continuousOn.domRestrict
      (fun x y heq => Subtype.ext (hΦ_inj x.2 y.2 heq)) hOpen_Φ).isEmbedding
  have hCA0_sub_h : Set.range CA0.disc.framing ⊆ Set.range handleToEuc4 :=
    hCA0_int.trans (Set.image_subset_range _ _)
  have hCB0_sub_h : Set.range CB0.disc.framing ⊆ Set.range handleToEuc4 :=
    hCB0_int.trans (Set.image_subset_range _ _)
  have hbA0_sub_h : Set.range bA0.map ⊆ Set.range handleToEuc4 := by
    rintro _ ⟨p, rfl⟩; rw [← CA0.disc.agrees_boundary p]; exact hCA0_sub_h ⟨p.1, rfl⟩
  have hbB0_sub_h : Set.range bB0.map ⊆ Set.range handleToEuc4 := by
    rintro _ ⟨p, rfl⟩; rw [← CB0.disc.agrees_boundary p]; exact hCB0_sub_h ⟨p.1, rfl⟩
  have hΦ_handle_K : Disjoint (Φ '' Set.range handleToEuc4) K := by
    change Disjoint ((F ∘ aff) '' Set.range handleToEuc4) K
    rw [Set.image_comp, swarmAffineHandle_image_handle u hδ hu]
    exact hBall_K
  let bA : FramedDiskBoundary M K := localFillBoundary hEmb_Φ bA0
    (hbA0_sub_h.trans hHandle_U0) (hΦ_handle_K.mono_left (Set.image_mono hbA0_sub_h))
  let bB : FramedDiskBoundary M K := localFillBoundary hEmb_Φ bB0
    (hbB0_sub_h.trans hHandle_U0) (hΦ_handle_K.mono_left (Set.image_mono hbB0_sub_h))
  obtain ⟨CA_M, hCAM_eq, hCAM_inj⟩ :=
    localFill_lift_cap hUbox_open hUbox_conv (hΦ_cd.mono hBox_U0)
      (fun z hz => hΦ_bij z (hBox_U0 hz)) (hΦ_inj.mono hBox_U0) hHandle_Ubox
      CA0 hCA0_sub_h hCA0_inj bA (fun _ => rfl) (hΦ_handle_K.mono_left (Set.image_mono hCA0_sub_h))
  obtain ⟨CB_M, hCBM_eq, hCBM_inj⟩ :=
    localFill_lift_cap hUbox_open hUbox_conv (hΦ_cd.mono hBox_U0)
      (fun z hz => hΦ_bij z (hBox_U0 hz)) (hΦ_inj.mono hBox_U0) hHandle_Ubox
      CB0 hCB0_sub_h hCB0_inj bB (fun _ => rfl) (hΦ_handle_K.mono_left (Set.image_mono hCB0_sub_h))
  have hrot_anti_dist : ∀ x : ℝ, |x| ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := fun x hx => by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
    have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
      apply Real.cos_pos_of_mem_Ioo
      have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      constructor <;> linarith [abs_le.mp ha]
    nlinarith
  have hnorm_anti : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  have hbA_in_tor : Set.range bA.map ⊆ torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨p, rfl⟩
    change Φ (bA0.map p) ∈ (Φ ∘ t0) '' modelPuncturedTorus4D
    rw [hbA0 p]
    refine ⟨torusBasisAMap p, ?_, rfl⟩
    refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hnorm_anti]⟩),
      ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
        rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ _ + _
    have hx0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith [hrot_anti_dist ((p.1.2 : Euc 2) 0) hx0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]
  have hbB_in_tor : Set.range bB.map ⊆ torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨p, rfl⟩
    change Φ (bB0.map p) ∈ (Φ ∘ t0) '' modelPuncturedTorus4D
    rw [hbB0 p]
    refine ⟨torusBasisBMap p, ?_, rfl⟩
    refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hnorm_anti]⟩, ⟨p.1.1.1, p.2⟩),
      ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
        rw [mem_closedBall_zero_iff, norm_rotAngle2D, hnorm_anti]⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ _ + _
    have hx0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith [hrot_anti_dist ((p.1.2 : Euc 2) 0) hx0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]
  obtain ⟨GA, hGA_car, hGA_seam, hGA_openCaps_disj_torus, hGA_finA, hGA_finB⟩ :=
    localFill_upgrade_cap_seam hΦ_inj hHandle_U0 ht0_sub CA0 hCA0_sub_h hCA0_disj
      CA_M hCAM_eq hCAM_inj hbA_in_tor
  obtain ⟨GB, hGB_car, hGB_seam, hGB_openCaps_disj_torus, hGB_finA, hGB_finB⟩ :=
    localFill_upgrade_cap_seam hΦ_inj hHandle_U0 ht0_sub CB0 hCB0_sub_h hCB0_disj
      CB_M hCBM_eq hCBM_inj hbB_in_tor
  obtain ⟨hinter_local, hseam_open_local⟩ := localFill_inter_and_seam_open hV_open hF_cd hF_bij hF_inj
    hδ hu hBall_V ht0_sub ht0_inter ht0_open_seam
  have hseam_glue : ∀ p : attachingRegion,
      F (handleToEuc4 (⟨u + δ • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u + δ • (p.1.1 : Euc2)‖ ≤ ‖u‖ + ‖δ • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ.le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := hu.le⟩, p.1.2)) =
        torusMap (torusThickMap
          (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.1.1
          (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.2.1
          p.1.2.1) := fun p => by
    have h1 : handleToEuc4 (⟨u + δ • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u + δ • (p.1.1 : Euc2)‖ ≤ ‖u‖ + ‖δ • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ.le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := hu.le⟩, p.1.2) = aff (handleToEuc4 p.1) := by
      unfold aff swarmAffineHandle handleToEuc4
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1]
    exact (congrArg Φ (ht0_glue p)).symm
  exact ⟨{
    torusMap := torusMap
    torusOpenDom := torusOpenDom
    htor_open := htor_open
    htor_cd := htor_cd
    htor_bij := htor_bij
    htor_dom := htor_dom
    htor_inj := htor_inj
    htor_sub := htor_sub
    htor_K := htor_K
    seamParam := genusOneSeamHomeomorphA3
    hseam_glue := hseam_glue
    hinter_local := hinter_local
    hseam_open_local := hseam_open_local
    bA := bA
    bB := bB
    hbA_map := fun p => congrArg Φ (hbA0 p)
    hbB_map := fun p => congrArg Φ (hbB0 p)
    GA := GA
    GB := GB
    hGA_sub := by
      refine hGA_car.trans ?_
      rw [← swarmAffineHandle_image_handleInterior u hδ hu]
      change (F ∘ aff) '' Set.range CA0.disc.framing ⊆ F '' (aff '' (handleToEuc4 '' handleInterior))
      rw [Set.image_comp]; exact Set.image_mono (Set.image_mono hCA0_int)
    hGB_sub := by
      refine hGB_car.trans ?_
      rw [← swarmAffineHandle_image_handleInterior u hδ hu]
      change (F ∘ aff) '' Set.range CB0.disc.framing ⊆ F '' (aff '' (handleToEuc4 '' handleInterior))
      rw [Set.image_comp]; exact Set.image_mono (Set.image_mono hCB0_int)
    hGA_GB_disj := by
      refine Disjoint.mono hGA_car hGB_car ?_
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      exact Set.disjoint_left.mp hCA0_CB0_disj hx
        (hΦ_inj (hHandle_U0 (hCB0_sub_h hy)) (hHandle_U0 (hCA0_sub_h hx)) heq ▸ hy)
    hGA_seam := hGA_seam
    hGB_seam := hGB_seam
    hGA_openCaps_disj_torus := hGA_openCaps_disj_torus
    hGB_openCaps_disj_torus := hGB_openCaps_disj_torus
    hGA_finA := hGA_finA
    hGA_finB := hGA_finB
    hGB_finA := hGB_finA
    hGB_finB := hGB_finB }⟩

end LocalPunctureFill

section AllLocalAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- When `F` is injective on `UF` containing `Set.range handleToEuc4`, filling EVERY puncture
`j : Fin C.g` locally with `SwarmLocalPunctureFill` produces both `P1ATorusChartPieces_piece_v5` and
`Stage2BasisAttachments` whose entire height-2 grope carrier lies strictly inside
`F '' Set.range handleToEuc4` (and whose open caps lie inside `F '' (handleToEuc4 '' handleInterior)`). -/
theorem exists_all_local_torus_and_stage2
    {Q : P1APreparedStage3Output_piece_v5 η_fill P} {k : Q.S.κ}
    {C : P1APunctureChoice_piece_v5 Q k} {δ : C.Sizes} {a : ℝ}
    (B : P1ABaseFamily_piece_v5 C δ a) (ρ : B.Thinning)
    (hF_dom_all : Set.range handleToEuc4 ⊆ B.UF ρ)
    (hF_inj_all : Set.InjOn (B.F ρ) (Set.range handleToEuc4))
    (hF_K_all : Disjoint (B.F ρ '' Set.range handleToEuc4) (stage3WhitneyObstacle P Q.S.F')) :
    ∃ (t : P1ATorusChartPieces_piece_v5 C δ (B.F ρ))
      (A : Stage2BasisAttachments (P1ATorusChartPieces_piece_v5.tubing B ρ t).stage),
      A.grope.bodyCarrier ⊆ B.F ρ '' Set.range handleToEuc4 ∧
      A.grope.openCapsCarrier ⊆ B.F ρ '' (handleToEuc4 '' handleInterior) ∧
      A.grope.carrier ⊆ B.F ρ '' Set.range handleToEuc4 := by
  classical
  have hOK := B.chartOK ρ
  have hUF_open : IsOpen (B.UF ρ) := hOK.1
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (B.F ρ) (B.UF ρ) := hOK.2.1
  have hF_bij : ∀ z ∈ B.UF ρ, Function.Bijective (fderiv ℝ (chartAt Euc4 (B.F ρ z) ∘ B.F ρ) z) :=
    hOK.2.2.1
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hKh_cpt : IsCompact (Set.range handleToEuc4) :=
    isCompact_range isEmbedding_handleToEuc4.continuous
  obtain ⟨V, _, hV_open, hKh_V, hV_UF, hV_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUF_open hKh_cpt hF_dom_all hF_cd hF_bij hF_inj_all
  have hBall_V (j : Fin C.g) :
      handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - C.u j‖ ≤ δ.1 j} ⊆ V :=
    (Set.image_subset_range _ _).trans hKh_V
  have hBall_K (j : Fin C.g) :
      Disjoint (B.F ρ '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - C.u j‖ ≤ δ.1 j}))
        (stage3WhitneyObstacle P Q.S.F') :=
    hF_K_all.mono_left (Set.image_mono (Set.image_subset_range _ _))
  have hFill (j : Fin C.g) := exists_swarm_local_puncture_fill hV_open (hF_cd.mono hV_UF)
    (fun z hz => hF_bij z (hV_UF hz)) hV_inj (C.size_pos δ j) (C.size_in δ j)
    (hBall_V j) (hBall_K j)
  let L (j : Fin C.g) := Classical.choice (hFill j)
  have hBall_pw : Pairwise fun i j : Fin C.g =>
      Disjoint (B.F ρ '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - C.u i‖ ≤ δ.1 i}))
        (B.F ρ '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - C.u j‖ ≤ δ.1 j})) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
    have hpq : p = q := isEmbedding_handleToEuc4.injective
      (hV_inj (hKh_V ⟨q, rfl⟩) (hKh_V ⟨p, rfl⟩) hEq).symm
    subst hpq
    have hp' : ‖(p.1 : Euc2) - C.u i‖ ≤ δ.1 i := hp
    have hq' : ‖(p.1 : Euc2) - C.u j‖ ≤ δ.1 j := hq
    have hgap := C.size_gap δ hij
    have htri := norm_sub_le (C.u i - (p.1 : Euc2)) (C.u j - (p.1 : Euc2))
    rw [show (C.u i - (p.1 : Euc2)) - (C.u j - (p.1 : Euc2)) = C.u i - C.u j by abel,
      norm_sub_rev (C.u i) (p.1 : Euc2), norm_sub_rev (C.u j) (p.1 : Euc2)] at htri
    linarith
  let t : P1ATorusChartPieces_piece_v5 C δ (B.F ρ) := {
    torusMap := fun j => (L j).torusMap
    torusOpenDom := fun j => (L j).torusOpenDom
    htor_open := fun j => (L j).htor_open
    htor_cd := fun j => (L j).htor_cd
    htor_bij := fun j => (L j).htor_bij
    htor_dom := fun j => (L j).htor_dom
    htor_inj := fun j => (L j).htor_inj
    htor_pw := fun i j hij => (hBall_pw hij).mono (L i).htor_sub (L j).htor_sub
    htor_K := fun j => (L j).htor_K
    seamParam := fun j => (L j).seamParam
    hseam_glue := fun j => (L j).hseam_glue
    hbase_inter_torus := fun j => by
      have hsub : handleToEuc4 '' {p : StandardHandle | ∀ l, δ.1 l ≤ ‖(p.1 : Euc2) - C.u l‖} ⊆
          V ∩ {z : Euc4 | δ.1 j ≤ ‖(euc4ToEuc2Prod z).1 - C.u j‖} := by
        rintro _ ⟨p, hp, rfl⟩
        refine ⟨hKh_V ⟨p, rfl⟩, ?_⟩
        change δ.1 j ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - C.u j‖
        rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp j
      refine subset_antisymm ?_ ?_
      · exact (Set.inter_subset_inter_left _ (Set.image_mono hsub)).trans (L j).hinter_local.subset
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        have hmem_other : ∀ l : Fin C.g, δ.1 l ≤ ‖(p.1 : Euc2) - C.u l‖ := fun l => by
          by_cases hlj : l = j
          · subst hlj; exact hp.ge
          · have hp' : ‖(p.1 : Euc2) - C.u j‖ = δ.1 j := hp
            have hgap := C.size_gap δ hlj
            have htri := norm_sub_le ((p.1 : Euc2) - C.u l) ((p.1 : Euc2) - C.u j)
            rw [show ((p.1 : Euc2) - C.u l) - ((p.1 : Euc2) - C.u j) = C.u j - C.u l by abel,
              norm_sub_rev (C.u j) (C.u l)] at htri
            linarith
        have h1 : B.F ρ (handleToEuc4 p) ∈
            B.F ρ '' (handleToEuc4 '' {q : StandardHandle | ∀ l, δ.1 l ≤ ‖(q.1 : Euc2) - C.u l‖}) :=
          ⟨handleToEuc4 p, ⟨p, hmem_other, rfl⟩, rfl⟩
        have h2 : B.F ρ (handleToEuc4 p) ∈ (L j).torusMap '' modelPuncturedTorus4D := by
          have hmem : B.F ρ (handleToEuc4 p) ∈
              B.F ρ '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc2) - C.u j‖ = δ.1 j}) :=
            ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
          rw [← (L j).hinter_local] at hmem
          exact hmem.2
        exact ⟨h1, h2⟩
    hseam_open := fun j p hp hpv => by
      obtain ⟨W, hW_open, hpW, hW_sub⟩ := (L j).hseam_open_local p hp hpv
      -- Shrink `W` to avoid `∂D²` and all other punctures `l ≠ j` inside `V`!
      have hp_norm : ‖(p.1 : Euc2)‖ < 1 := by
        have htri := norm_add_le (C.u j) ((p.1 : Euc2) - C.u j)
        rw [add_sub_cancel] at htri
        linarith [C.size_in δ j]
      have hp_other : ∀ l : Fin C.g, l ≠ j → δ.1 l < ‖(p.1 : Euc2) - C.u l‖ := fun l hlj => by
        have hgap := C.size_gap δ hlj
        have htri := norm_sub_le ((p.1 : Euc2) - C.u l) ((p.1 : Euc2) - C.u j)
        rw [show ((p.1 : Euc2) - C.u l) - ((p.1 : Euc2) - C.u j) = C.u j - C.u l by abel,
          norm_sub_rev (C.u j) (C.u l)] at htri
        linarith
      let Ugood : Set Euc4 :=
        V ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
          ∀ l : Fin C.g, l ≠ j → δ.1 l < ‖(euc4ToEuc2Prod z).1 - C.u l‖}
      have hUgood_open : IsOpen Ugood := by
        have hEq : Ugood = V ∩ ({z : Euc4 | ‖euc4FstCLM z‖ < 1} ∩
            ({z : Euc4 | ‖euc4SndCLM z‖ < 1} ∩
              ⋂ l : {l : Fin C.g // l ≠ j}, {z : Euc4 | δ.1 l.1 < ‖euc4FstCLM z - C.u l.1‖})) := by
          ext z; simp [Ugood, euc4FstCLM, euc4SndCLM]
        rw [hEq]
        exact hV_open.inter ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
            (isOpen_iInter_of_finite fun l =>
              isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)))
      have hp_Ugood : handleToEuc4 p ∈ Ugood := by
        refine ⟨hKh_V ⟨p, rfl⟩, ?_, ?_, fun l hlj => ?_⟩
        · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp_norm
        · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_zero_iff.mp hpv
        · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp_other l hlj
      have hFUgood_open : IsOpen (B.F ρ '' Ugood) :=
        isOpen_image_of_contMDiffOn_bijective_fderiv hUF_open hF_cd hF_bij hUgood_open
          (inter_subset_left.trans hV_UF)
      refine ⟨W ∩ (B.F ρ '' Ugood), hW_open.inter hFUgood_open, ⟨hpW, ⟨handleToEuc4 p, hp_Ugood, rfl⟩⟩, ?_⟩
      rintro y ⟨hyW, ⟨z, hzGood, rfl⟩⟩
      rcases hW_sub hyW with (⟨z', ⟨hz'V, hz'gt, hz'v⟩, hEq⟩ | hyTor) | hySeam
      · have hzz : z' = z := hV_inj hz'V hzGood.1 hEq
        subst hzz
        left; left
        let q : StandardHandle :=
          (⟨(euc4ToEuc2Prod z').1, mem_closedBall_zero_iff.mpr hzGood.2.1.le⟩,
           ⟨(euc4ToEuc2Prod z').2, mem_closedBall_zero_iff.mpr hzGood.2.2.1.le⟩)
        refine ⟨handleToEuc4 q, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hzGood.2.1,
          mem_ball_zero_iff.mpr hzGood.2.2.1⟩, fun l => ?_⟩, rfl⟩,
          congrArg (B.F ρ) (euc2ProdToEuc4_euc4ToEuc2Prod z')⟩
        by_cases hlj : l = j
        · subst hlj; exact hz'gt
        · exact hzGood.2.2.2 l hlj
      · left; right; exact hyTor
      · right; exact hySeam }
  -- Now construct `Stage2BasisAttachments (T.stage)`!
  let T := P1ATorusChartPieces_piece_v5.tubing B ρ t
  have hProps := (SmoothModelSurfaceStage4D.ofMultiPuncturedBase
    T.hg T.u T.δ T.hδ0 T.hu_in T.hu_disj T.F T.UF T.hUF_open T.hF_cd T.hF_bij T.hF_dom T.hF_inj
    T.hF_K T.hF_b T.torusMap T.torusOpenDom T.htor_open T.htor_cd T.htor_bij T.htor_dom T.htor_inj
    T.htor_pw T.htor_K T.seamParam T.hseam_glue T.hbase_inter_torus T.hseam_open).property
  rcases hProps with ⟨hG_eq, _, hBasisA_eq, hBasisB_eq⟩
  have hThick_eq : T.stage.toThickened.thickening =
      B.F ρ '' (handleToEuc4 '' {p : StandardHandle | ∀ j, δ.1 j ≤ ‖(p.1 : Euc2) - C.u j‖}) ∪
      ⋃ j : Fin C.g, (L j).torusMap '' modelPuncturedTorus4D := T.stage_thickening_eq
  have hbA_eq (j : Fin T.stage.toThickened.genus) :
      (L (j.cast hG_eq)).bA = T.stage.toThickened.basisA j := by
    apply framedDiskBoundary_ext_map
    funext p
    have h1 := (L (j.cast hG_eq)).hbA_map p
    have h2 := hBasisA_eq (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2
    exact h1.trans h2.symm
  have hbB_eq (j : Fin T.stage.toThickened.genus) :
      (L (j.cast hG_eq)).bB = T.stage.toThickened.basisB j := by
    apply framedDiskBoundary_ext_map
    funext p
    have h1 := (L (j.cast hG_eq)).hbB_map p
    have h2 := hBasisB_eq (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2
    exact h1.trans h2.symm
  let GA_j (j : Fin T.stage.toThickened.genus) :
      SmoothModelGrope4D (T.stage.toThickened.basisA j) 1 :=
    grope1CastBoundary (hbA_eq j) (L (j.cast hG_eq)).GA
  let GB_j (j : Fin T.stage.toThickened.genus) :
      SmoothModelGrope4D (T.stage.toThickened.basisB j) 1 :=
    grope1CastBoundary (hbB_eq j) (L (j.cast hG_eq)).GB
  have hGA_carrier_eq (j : Fin T.stage.toThickened.genus) :
      (GA_j j).carrier = (L (j.cast hG_eq)).GA.carrier := grope1CastBoundary_carrier _ _
  have hGB_carrier_eq (j : Fin T.stage.toThickened.genus) :
      (GB_j j).carrier = (L (j.cast hG_eq)).GB.carrier := grope1CastBoundary_carrier _ _
  have hGA_body_eq (j : Fin T.stage.toThickened.genus) :
      (GA_j j).bodyCarrier = (L (j.cast hG_eq)).GA.bodyCarrier := grope1CastBoundary_bodyCarrier _ _
  have hGB_body_eq (j : Fin T.stage.toThickened.genus) :
      (GB_j j).bodyCarrier = (L (j.cast hG_eq)).GB.bodyCarrier := grope1CastBoundary_bodyCarrier _ _
  have hGA_open_eq (j : Fin T.stage.toThickened.genus) :
      (GA_j j).openCapsCarrier = (L (j.cast hG_eq)).GA.openCapsCarrier := grope1CastBoundary_openCapsCarrier _ _
  have hGB_open_eq (j : Fin T.stage.toThickened.genus) :
      (GB_j j).openCapsCarrier = (L (j.cast hG_eq)).GB.openCapsCarrier := grope1CastBoundary_openCapsCarrier _ _
  have hOpenBall_disj_retained (j : Fin C.g) :
      Disjoint
        (B.F ρ '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - C.u j‖ < δ.1 j ∧ (p.2 : Euc2) ∈ OpenD2}))
        (B.F ρ '' (handleToEuc4 '' {p : StandardHandle | ∀ l, δ.1 l ≤ ‖(p.1 : Euc2) - C.u l‖})) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
    have hpq : p = q := isEmbedding_handleToEuc4.injective
      (hV_inj (hKh_V ⟨q, rfl⟩) (hKh_V ⟨p, rfl⟩) hEq).symm
    subst hpq
    linarith [hp.1, hq j]
  have hOpenBall_disj_otherTor (j l : Fin C.g) (hjl : j ≠ l) :
      Disjoint
        (B.F ρ '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - C.u j‖ < δ.1 j ∧ (p.2 : Euc2) ∈ OpenD2}))
        ((L l).torusMap '' modelPuncturedTorus4D) :=
    (hBall_pw hjl).mono (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))) (L l).htor_sub
  have hOpenCaps_sub_carrier {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Q.S.F')}
      (G : SmoothModelGrope4D b' 1) : G.openCapsCarrier ⊆ G.carrier := by
    rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨l, ⟨p, _, rfl⟩⟩
      exact Or.inr (Or.inl (mem_iUnion.mpr ⟨l, ⟨p, rfl⟩⟩))
    · rcases mem_iUnion.mp hB with ⟨l, ⟨p, _, rfl⟩⟩
      exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, ⟨p, rfl⟩⟩))
  let A : Stage2BasisAttachments T.stage := {
    A := GA_j
    B := GB_j
    seamA := fun j => by
      rw [hGA_body_eq j, hThick_eq]
      refine subset_antisymm ?_ ?_
      · rintro y ⟨hyB, hyRet | hyTorU⟩
        · have hyCar : y ∈ (L (j.cast hG_eq)).GA.carrier := Or.inl hyB
          exact (Set.disjoint_left.mp (hOpenBall_disj_retained (j.cast hG_eq))
            ((L (j.cast hG_eq)).hGA_sub hyCar) hyRet).elim
        · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
          by_cases hlj : l = j.cast hG_eq
          · rw [hlj] at hyTor
            have hmem : y ∈ (L (j.cast hG_eq)).GA.bodyCarrier ∩ (L (j.cast hG_eq)).torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
            rw [(L (j.cast hG_eq)).hGA_seam, hbA_eq j] at hmem
            exact hmem
          · have hyCar : y ∈ (L (j.cast hG_eq)).GA.carrier := Or.inl hyB
            exact (Set.disjoint_left.mp (hOpenBall_disj_otherTor (j.cast hG_eq) l (Ne.symm hlj))
              ((L (j.cast hG_eq)).hGA_sub hyCar) hyTor).elim
      · intro y hy
        have h1 : y ∈ (L (j.cast hG_eq)).GA.bodyCarrier := by
          rw [← hGA_body_eq j]
          exact ((GA_j j).stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy
        have h2 : y ∈ T.stage.toThickened.thickening := T.stage.toThickened.basisA_subset j hy
        rw [hThick_eq] at h2
        exact ⟨h1, h2⟩
    seamB := fun j => by
      rw [hGB_body_eq j, hThick_eq]
      refine subset_antisymm ?_ ?_
      · rintro y ⟨hyB, hyRet | hyTorU⟩
        · have hyCar : y ∈ (L (j.cast hG_eq)).GB.carrier := Or.inl hyB
          exact (Set.disjoint_left.mp (hOpenBall_disj_retained (j.cast hG_eq))
            ((L (j.cast hG_eq)).hGB_sub hyCar) hyRet).elim
        · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
          by_cases hlj : l = j.cast hG_eq
          · rw [hlj] at hyTor
            have hmem : y ∈ (L (j.cast hG_eq)).GB.bodyCarrier ∩ (L (j.cast hG_eq)).torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
            rw [(L (j.cast hG_eq)).hGB_seam, hbB_eq j] at hmem
            exact hmem
          · have hyCar : y ∈ (L (j.cast hG_eq)).GB.carrier := Or.inl hyB
            exact (Set.disjoint_left.mp (hOpenBall_disj_otherTor (j.cast hG_eq) l (Ne.symm hlj))
              ((L (j.cast hG_eq)).hGB_sub hyCar) hyTor).elim
      · intro y hy
        have h1 : y ∈ (L (j.cast hG_eq)).GB.bodyCarrier := by
          rw [← hGB_body_eq j]
          exact ((GB_j j).stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy
        have h2 : y ∈ T.stage.toThickened.thickening := T.stage.toThickened.basisB_subset j hy
        rw [hThick_eq] at h2
        exact ⟨h1, h2⟩
    branchBodiesDisjoint := by
      intro x₁ x₂ hne
      rcases x₁ with j₁ | j₁ <;> rcases x₂ with j₂ | j₂
      · simp only [Sum.elim_inl]
        have hne' : j₁.cast hG_eq ≠ j₂.cast hG_eq := fun h =>
          hne (congrArg Sum.inl (Fin.ext (congrArg Fin.val h)))
        rw [hGA_body_eq j₁, hGA_body_eq j₂]
        exact (hBall_pw hne').mono
          ((subset_union_left.trans (L (j₁.cast hG_eq)).hGA_sub).trans
            (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
          ((subset_union_left.trans (L (j₂.cast hG_eq)).hGA_sub).trans
            (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
      · simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hGA_body_eq j₁, hGB_body_eq j₂]
        by_cases heq : j₁ = j₂
        · subst heq; exact (L (j₁.cast hG_eq)).hGA_GB_disj.mono subset_union_left subset_union_left
        · have hne' : j₁.cast hG_eq ≠ j₂.cast hG_eq := fun h => heq (Fin.ext (congrArg Fin.val h))
          exact (hBall_pw hne').mono
            ((subset_union_left.trans (L (j₁.cast hG_eq)).hGA_sub).trans
              (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
            ((subset_union_left.trans (L (j₂.cast hG_eq)).hGB_sub).trans
              (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
      · simp only [Sum.elim_inr, Sum.elim_inl]
        rw [hGB_body_eq j₁, hGA_body_eq j₂]
        by_cases heq : j₁ = j₂
        · subst heq; exact (L (j₁.cast hG_eq)).hGA_GB_disj.symm.mono subset_union_left subset_union_left
        · have hne' : j₁.cast hG_eq ≠ j₂.cast hG_eq := fun h => heq (Fin.ext (congrArg Fin.val h))
          exact (hBall_pw hne').mono
            ((subset_union_left.trans (L (j₁.cast hG_eq)).hGB_sub).trans
              (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
            ((subset_union_left.trans (L (j₂.cast hG_eq)).hGA_sub).trans
              (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
      · simp only [Sum.elim_inr]
        have hne' : j₁.cast hG_eq ≠ j₂.cast hG_eq := fun h =>
          hne (congrArg Sum.inr (Fin.ext (congrArg Fin.val h)))
        rw [hGB_body_eq j₁, hGB_body_eq j₂]
        exact (hBall_pw hne').mono
          ((subset_union_left.trans (L (j₁.cast hG_eq)).hGB_sub).trans
            (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
          ((subset_union_left.trans (L (j₂.cast hG_eq)).hGB_sub).trans
            (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
    openCapsAvoidBody := by
      intro x
      rcases x with j | j
      · simp only [Sum.elim_inl]
        rw [hGA_open_eq j]
        have hSub : (L (j.cast hG_eq)).GA.openCapsCarrier ⊆
            B.F ρ '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc2) - C.u (j.cast hG_eq)‖ < δ.1 (j.cast hG_eq) ∧ (p.2 : Euc2) ∈ OpenD2}) :=
          (hOpenCaps_sub_carrier (L (j.cast hG_eq)).GA).trans (L (j.cast hG_eq)).hGA_sub
        refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
        · rw [hThick_eq]
          refine Disjoint.union_right ((hOpenBall_disj_retained (j.cast hG_eq)).mono_left hSub)
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j.cast hG_eq
          · rw [hlj]; exact (L (j.cast hG_eq)).hGA_openCaps_disj_torus
          · exact (hOpenBall_disj_otherTor (j.cast hG_eq) l (Ne.symm hlj)).mono_left hSub
        · refine disjoint_iUnion_right.mpr fun l => ?_
          rw [hGA_body_eq l]
          by_cases hlj : l = j
          · subst hlj
            exact (Disjoint.union_left
              (disjoint_iUnion_left.mpr fun r =>
                ((L (l.cast hG_eq)).GA.child_openCaps_disj_body (.inl r)).mono_right
                  (subset_union_left.trans subset_union_left))
              (disjoint_iUnion_left.mpr fun r =>
                ((L (l.cast hG_eq)).GA.child_openCaps_disj_body (.inr r)).mono_right
                  (subset_union_left.trans subset_union_left))).mono_right (by
                show (L (l.cast hG_eq)).GA.bodyCarrier ⊆ (L (l.cast hG_eq)).GA.stage.toThickened.thickening
                exact union_subset (union_subset Subset.rfl
                  (iUnion_subset (L (l.cast hG_eq)).GA.stage.toThickened.basisA_subset))
                  (iUnion_subset (L (l.cast hG_eq)).GA.stage.toThickened.basisB_subset))
          · have hne' : j.cast hG_eq ≠ l.cast hG_eq := fun h =>
              hlj (Fin.ext (congrArg Fin.val h)).symm
            exact (hBall_pw hne').mono
              (hSub.trans (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
              ((subset_union_left.trans (L (l.cast hG_eq)).hGA_sub).trans
                (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
        · refine disjoint_iUnion_right.mpr fun l => ?_
          rw [hGB_body_eq l]
          by_cases hlj : l = j
          · subst hlj
            exact (L (l.cast hG_eq)).hGA_GB_disj.mono
              (hOpenCaps_sub_carrier (L (l.cast hG_eq)).GA) subset_union_left
          · have hne' : j.cast hG_eq ≠ l.cast hG_eq := fun h =>
              hlj (Fin.ext (congrArg Fin.val h)).symm
            exact (hBall_pw hne').mono
              (hSub.trans (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
              ((subset_union_left.trans (L (l.cast hG_eq)).hGB_sub).trans
                (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
      · simp only [Sum.elim_inr]
        rw [hGB_open_eq j]
        have hSub : (L (j.cast hG_eq)).GB.openCapsCarrier ⊆
            B.F ρ '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc2) - C.u (j.cast hG_eq)‖ < δ.1 (j.cast hG_eq) ∧ (p.2 : Euc2) ∈ OpenD2}) :=
          (hOpenCaps_sub_carrier (L (j.cast hG_eq)).GB).trans (L (j.cast hG_eq)).hGB_sub
        refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
        · rw [hThick_eq]
          refine Disjoint.union_right ((hOpenBall_disj_retained (j.cast hG_eq)).mono_left hSub)
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j.cast hG_eq
          · rw [hlj]; exact (L (j.cast hG_eq)).hGB_openCaps_disj_torus
          · exact (hOpenBall_disj_otherTor (j.cast hG_eq) l (Ne.symm hlj)).mono_left hSub
        · refine disjoint_iUnion_right.mpr fun l => ?_
          rw [hGA_body_eq l]
          by_cases hlj : l = j
          · subst hlj
            exact (L (l.cast hG_eq)).hGA_GB_disj.symm.mono
              (hOpenCaps_sub_carrier (L (l.cast hG_eq)).GB) subset_union_left
          · have hne' : j.cast hG_eq ≠ l.cast hG_eq := fun h =>
              hlj (Fin.ext (congrArg Fin.val h)).symm
            exact (hBall_pw hne').mono
              (hSub.trans (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
              ((subset_union_left.trans (L (l.cast hG_eq)).hGA_sub).trans
                (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
        · refine disjoint_iUnion_right.mpr fun l => ?_
          rw [hGB_body_eq l]
          by_cases hlj : l = j
          · subst hlj
            exact (Disjoint.union_left
              (disjoint_iUnion_left.mpr fun r =>
                ((L (l.cast hG_eq)).GB.child_openCaps_disj_body (.inl r)).mono_right
                  (subset_union_left.trans subset_union_left))
              (disjoint_iUnion_left.mpr fun r =>
                ((L (l.cast hG_eq)).GB.child_openCaps_disj_body (.inr r)).mono_right
                  (subset_union_left.trans subset_union_left))).mono_right (by
                show (L (l.cast hG_eq)).GB.bodyCarrier ⊆ (L (l.cast hG_eq)).GB.stage.toThickened.thickening
                exact union_subset (union_subset Subset.rfl
                  (iUnion_subset (L (l.cast hG_eq)).GB.stage.toThickened.basisA_subset))
                  (iUnion_subset (L (l.cast hG_eq)).GB.stage.toThickened.basisB_subset))
          · have hne' : j.cast hG_eq ≠ l.cast hG_eq := fun h =>
              hlj (Fin.ext (congrArg Fin.val h)).symm
            exact (hBall_pw hne').mono
              (hSub.trans (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
              ((subset_union_left.trans (L (l.cast hG_eq)).hGB_sub).trans
                (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
    finiteAA := fun j => grope1CastBoundary_finiteA (hbA_eq j) _ (L (j.cast hG_eq)).hGA_finA
    finiteAB := fun j => grope1CastBoundary_finiteB (hbA_eq j) _ (L (j.cast hG_eq)).hGA_finB
    finiteBA := fun j => grope1CastBoundary_finiteA (hbB_eq j) _ (L (j.cast hG_eq)).hGB_finA
    finiteBB := fun j => grope1CastBoundary_finiteB (hbB_eq j) _ (L (j.cast hG_eq)).hGB_finB }
  have hSubHandleInt (j : Fin C.g) :
      {p : StandardHandle | ‖(p.1 : Euc2) - C.u j‖ < δ.1 j ∧ (p.2 : Euc2) ∈ OpenD2} ⊆ handleInterior := by
    intro p hp
    refine ⟨mem_ball_zero_iff.mpr ?_, hp.2⟩
    have htri := norm_add_le (C.u j) ((p.1 : Euc2) - C.u j)
    rw [add_sub_cancel] at htri
    linarith [C.size_in δ j, hp.1]
  have hBodySub : A.grope.bodyCarrier ⊆ B.F ρ '' Set.range handleToEuc4 := by
    change T.stage.toThickened.thickening ∪ (⋃ j, (GA_j j).bodyCarrier) ∪ (⋃ j, (GB_j j).bodyCarrier) ⊆ _
    refine union_subset (union_subset ?_ (iUnion_subset fun j => ?_)) (iUnion_subset fun j => ?_)
    · rw [hThick_eq]
      refine union_subset (Set.image_mono (Set.image_subset_range _ _))
        (iUnion_subset fun j => (L j).htor_sub.trans (Set.image_mono (Set.image_subset_range _ _)))
    · rw [hGA_body_eq j]
      exact (subset_union_left.trans (L (j.cast hG_eq)).hGA_sub).trans
        (Set.image_mono (Set.image_subset_range _ _))
    · rw [hGB_body_eq j]
      exact (subset_union_left.trans (L (j.cast hG_eq)).hGB_sub).trans
        (Set.image_mono (Set.image_subset_range _ _))
  have hOpenCapsSub : A.grope.openCapsCarrier ⊆ B.F ρ '' (handleToEuc4 '' handleInterior) := by
    change (⋃ j, (GA_j j).openCapsCarrier) ∪ (⋃ j, (GB_j j).openCapsCarrier) ⊆ _
    refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · rw [hGA_open_eq j]
      exact ((hOpenCaps_sub_carrier _).trans (L (j.cast hG_eq)).hGA_sub).trans
        (Set.image_mono (Set.image_mono (hSubHandleInt (j.cast hG_eq))))
    · rw [hGB_open_eq j]
      exact ((hOpenCaps_sub_carrier _).trans (L (j.cast hG_eq)).hGB_sub).trans
        (Set.image_mono (Set.image_mono (hSubHandleInt (j.cast hG_eq))))
  have hCarrierSub : A.grope.carrier ⊆ B.F ρ '' Set.range handleToEuc4 :=
    (stage4_grope_carrier_subset_body_union_openCaps _).trans
      (union_subset hBodySub (hOpenCapsSub.trans (Set.image_mono (Set.image_subset_range _ _))))
  exact ⟨t, A, hBodySub, hOpenCapsSub, hCarrierSub⟩

end AllLocalAssembly



end SwarmV5

end Poincare4DModern.Core
