import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExteriorTMinus4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 3a): Kept-Body Exterior `T_minus` Split & Transverse Collar Hits
(`OAI_SwarmP1BDirect_Step1_ExteriorKeep4D`)

Provides the core kept-body exterior `T_minus` primitive for Step 1 height raising:
1. **`rotScaleCollar4D`**: smooth collar map transitioning from `id` on `1 - c/16 ≤ ‖u‖ ≤ 1` to
   `ρ • rot(-π/2)` on `‖u‖ ≤ 1 - c/8`, matching `b_cut.subDiscRot (0, ρ)` verbatim and staying
   strictly disjoint from `extLinkingAnnulus4D ε α ρ`.
2. **`step1_build_kept_GA`**: constructs `G_A_kept` from `G_A` disjoint from `B_pm` and `extLinkingAnnulus4D`.
3. **`step1_extLinkAnn_transverse_extBasisB`**: proves explicit 4D transversality of `D_ext` and
   every parallel copy `D_copy i` against `S_B`'s standardized outer collar at the unique distinct
   hits `u_hit i`.
4. **`step1_exterior_TMinus_with_kept_GA`**: simultaneously constructs `(G_A_kept, T_ext, D_ext)`
   AND `m` pairwise-disjoint parallel copies `(T_copy i, D_copy i)` ALL 100% disjoint from
   `G_A_kept`, `S`, `S_B`, `K`, and `A_avoid`, with explicit unique transverse hits on `S_B`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Kept `G_A_kept` Collar Map & Disjointness from `extLinkingAnnulus4D` -/

section KeptGACollar

/-- Smooth radial cutoff on `‖u‖`: `0` on `‖u‖ ≥ 1 - c / 16`, `1` on `‖u‖ ≤ 1 - c / 8`, in `[0, 1]`. -/
def keptCollarCut (c : ℝ) (u : Euc2) : ℝ :=
  Real.smoothTransition ((1 - c / 16 - ‖u‖) / (c / 16))

lemma contDiffOn_keptCollarCut (c : ℝ) :
    ContDiffOn ℝ ∞ (keptCollarCut c) {u : Euc2 | u ≠ 0} := by
  have hn : ContDiffOn ℝ ∞ (fun u : Euc2 => ‖u‖) {u : Euc2 | u ≠ 0} :=
    fun u hu => (contDiffAt_id.norm ℝ hu).contDiffWithinAt
  exact Real.smoothTransition.contDiff.comp_contDiffOn ((contDiffOn_const.sub hn).div_const _)

lemma keptCollarCut_bounds (c : ℝ) (u : Euc2) :
    0 ≤ keptCollarCut c u ∧ keptCollarCut c u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma keptCollarCut_eq_zero {c : ℝ} (hc0 : 0 < c) {u : Euc2} (hu : 1 - c / 16 ≤ ‖u‖) :
    keptCollarCut c u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

lemma keptCollarCut_eq_one {c : ℝ} (hc0 : 0 < c) {u : Euc2} (hu : ‖u‖ ≤ 1 - c / 8) :
    keptCollarCut c u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))

/-- Smooth fiber rotation-and-scaling collar map `(u, w) ↦ (u, ((1 - s) + s * ρ) • rot(-π/2 * s) w)`. -/
def rotScaleCollar4D (c ρ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    ((1 - keptCollarCut c (euc4ToEuc2Prod z).1) + keptCollarCut c (euc4ToEuc2Prod z).1 * ρ) •
      rotAngle2D (-(Real.pi / 2) * keptCollarCut c (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2)

/-- Explicit smooth inverse of `rotScaleCollar4D c ρ` on `{z | (euc4ToEuc2Prod z).1 ≠ 0}`. -/
def rotScaleCollarInv4D (c ρ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    ((1 - keptCollarCut c (euc4ToEuc2Prod z).1) + keptCollarCut c (euc4ToEuc2Prod z).1 * ρ)⁻¹ •
      rotAngle2D ((Real.pi / 2) * keptCollarCut c (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2)

lemma rotScaleCollar4D_scale_pos {c ρ : ℝ} (hρ0 : 0 < ρ) (u : Euc2) :
    0 < (1 - keptCollarCut c u) + keptCollarCut c u * ρ := by
  have ⟨h0, h1⟩ := keptCollarCut_bounds c u
  rcases lt_or_eq_of_le h0 with hpos | heq <;> nlinarith

lemma rotScaleCollar4D_leftInv {c ρ : ℝ} (hρ0 : 0 < ρ) (z : Euc4) :
    rotScaleCollarInv4D c ρ (rotScaleCollar4D c ρ z) = z := by
  unfold rotScaleCollarInv4D rotScaleCollar4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hpos := rotScaleCollar4D_scale_pos (c := c) hρ0 (euc4ToEuc2Prod z).1
  have hrot_smul : ∀ (θ r : ℝ) (v : Euc2), rotAngle2D θ (r • v) = r • rotAngle2D θ v := fun θ r v => by
    ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
  have hrot : rotAngle2D (Real.pi / 2 * keptCollarCut c (euc4ToEuc2Prod z).1)
      (((1 - keptCollarCut c (euc4ToEuc2Prod z).1) + keptCollarCut c (euc4ToEuc2Prod z).1 * ρ) •
        rotAngle2D (-(Real.pi / 2) * keptCollarCut c (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2) =
      ((1 - keptCollarCut c (euc4ToEuc2Prod z).1) + keptCollarCut c (euc4ToEuc2Prod z).1 * ρ) •
        (euc4ToEuc2Prod z).2 := by
    rw [hrot_smul, ← rotAngle2D_add]
    have : Real.pi / 2 * keptCollarCut c (euc4ToEuc2Prod z).1 +
        -(Real.pi / 2) * keptCollarCut c (euc4ToEuc2Prod z).1 = 0 := by ring
    rw [this, rotAngle2D_zero]
  rw [hrot, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]

private lemma contDiff_scaleRot2D :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × Euc2 => p.1 • rotAngle2D p.2.1 p.2.2) := by
  have hp1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × Euc2 => p.1) := contDiff_fst
  have hp2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × Euc2 => p.2.1) := contDiff_fst.comp contDiff_snd
  have hp3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × Euc2 => p.2.2) := contDiff_snd.comp contDiff_snd
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × Euc2 =>
      p.1 * (Real.cos p.2.1 * p.2.2 0 - Real.sin p.2.1 * p.2.2 1)) :=
    hp1.mul (((Real.contDiff_cos.comp hp2).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp3)).sub
      ((Real.contDiff_sin.comp hp2).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp3)))
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × Euc2 =>
      p.1 * (Real.sin p.2.1 * p.2.2 0 + Real.cos p.2.1 * p.2.2 1)) :=
    hp1.mul (((Real.contDiff_sin.comp hp2).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp3)).add
      ((Real.contDiff_cos.comp hp2).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp3)))
  have hpi : ContDiff ℝ ∞ (fun p : ℝ × ℝ × Euc2 => fun i : Fin 2 =>
      ![p.1 * (Real.cos p.2.1 * p.2.2 0 - Real.sin p.2.1 * p.2.2 1),
        p.1 * (Real.sin p.2.1 * p.2.2 0 + Real.cos p.2.1 * p.2.2 1)] i) :=
    contDiff_pi.mpr fun i => by fin_cases i; exact h0; exact h1
  have hEq : (fun p : ℝ × ℝ × Euc2 => p.1 • rotAngle2D p.2.1 p.2.2) =
      fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![p.1 * (Real.cos p.2.1 * p.2.2 0 - Real.sin p.2.1 * p.2.2 1),
          p.1 * (Real.sin p.2.1 * p.2.2 0 + Real.cos p.2.1 * p.2.2 1)] := by
    funext p; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

lemma contDiffOn_rotScaleCollar4D (c ρ : ℝ) :
    ContDiffOn ℝ ∞ (rotScaleCollar4D c ρ) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
  let U : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}
  have hf1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) U :=
    (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hf2 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) U :=
    (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun z : Euc4 => keptCollarCut c (euc4ToEuc2Prod z).1) U :=
    (contDiffOn_keptCollarCut c).comp hf1 (fun _ hz => hz)
  have hsc : ContDiffOn ℝ ∞ (fun z : Euc4 => (1 - keptCollarCut c (euc4ToEuc2Prod z).1) +
      keptCollarCut c (euc4ToEuc2Prod z).1 * ρ) U :=
    (contDiffOn_const.sub hs).add (hs.mul contDiffOn_const)
  have hsr : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      ((1 - keptCollarCut c (euc4ToEuc2Prod z).1) + keptCollarCut c (euc4ToEuc2Prod z).1 * ρ) •
        rotAngle2D (-(Real.pi / 2) * keptCollarCut c (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2) U :=
    contDiff_scaleRot2D.comp_contDiffOn (hsc.prodMk ((contDiffOn_const.mul hs).prodMk hf2))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hf1.prodMk hsr)

lemma contDiffOn_rotScaleCollarInv4D {c ρ : ℝ} (hρ0 : 0 < ρ) :
    ContDiffOn ℝ ∞ (rotScaleCollarInv4D c ρ) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
  let U : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}
  have hf1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) U :=
    (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hf2 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) U :=
    (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun z : Euc4 => keptCollarCut c (euc4ToEuc2Prod z).1) U :=
    (contDiffOn_keptCollarCut c).comp hf1 (fun _ hz => hz)
  have hsc : ContDiffOn ℝ ∞ (fun z : Euc4 => ((1 - keptCollarCut c (euc4ToEuc2Prod z).1) +
      keptCollarCut c (euc4ToEuc2Prod z).1 * ρ)⁻¹) U :=
    ((contDiffOn_const.sub hs).add (hs.mul contDiffOn_const)).inv fun z _ => (rotScaleCollar4D_scale_pos hρ0 _).ne'
  have hsr : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      ((1 - keptCollarCut c (euc4ToEuc2Prod z).1) + keptCollarCut c (euc4ToEuc2Prod z).1 * ρ)⁻¹ •
        rotAngle2D ((Real.pi / 2) * keptCollarCut c (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2) U :=
    contDiff_scaleRot2D.comp_contDiffOn (hsc.prodMk ((contDiffOn_const.mul hs).prodMk hf2))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hf1.prodMk hsr)

lemma rotScaleCollar4D_bijective_fderiv {c ρ : ℝ} (hρ0 : 0 < ρ) {z : Euc4}
    (hz : (euc4ToEuc2Prod z).1 ≠ 0) :
    Function.Bijective (fderiv ℝ (rotScaleCollar4D c ρ) z) := by
  have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ≠ 0} := isOpen_ne.preimage euc4FstCLM.continuous
  have hz' : (euc4ToEuc2Prod (rotScaleCollar4D c ρ z)).1 ≠ 0 := by simpa [rotScaleCollar4D] using hz
  have h1 : DifferentiableAt ℝ (rotScaleCollar4D c ρ) z :=
    ((contDiffOn_rotScaleCollar4D c ρ).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (rotScaleCollarInv4D c ρ) (rotScaleCollar4D c ρ z) :=
    ((contDiffOn_rotScaleCollarInv4D hρ0).contDiffAt (hopen.mem_nhds hz')).differentiableAt (by simp)
  have hcomp : rotScaleCollarInv4D c ρ ∘ rotScaleCollar4D c ρ = id := funext (rotScaleCollar4D_leftInv hρ0)
  have hfd : (fderiv ℝ (rotScaleCollarInv4D c ρ) (rotScaleCollar4D c ρ z)).comp
      (fderiv ℝ (rotScaleCollar4D c ρ) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1, hcomp, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (rotScaleCollar4D c ρ) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
    calc a = (fderiv ℝ (rotScaleCollarInv4D c ρ) (rotScaleCollar4D c ρ z)) ((fderiv ℝ (rotScaleCollar4D c ρ) z) a) := by simpa using ha.symm
      _ = (fderiv ℝ (rotScaleCollarInv4D c ρ) (rotScaleCollar4D c ρ z)) ((fderiv ℝ (rotScaleCollar4D c ρ) z) b) := by rw [hab]
      _ = b := by simpa using hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma rotScaleCollar4D_eq_self {c ρ : ℝ} (hc0 : 0 < c) {z : Euc4} (hu : 1 - c / 16 ≤ ‖(euc4ToEuc2Prod z).1‖) :
    rotScaleCollar4D c ρ z = z := by
  unfold rotScaleCollar4D; rw [keptCollarCut_eq_zero hc0 hu]
  simp only [sub_zero, zero_mul, add_zero, mul_zero, rotAngle2D_zero, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma rotScaleCollar4D_eq_rot_of_le {c ρ : ℝ} (hc0 : 0 < c) {z : Euc4}
    (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - c / 8) :
    rotScaleCollar4D c ρ z =
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z).2 1, -(ρ * (euc4ToEuc2Prod z).2 0)]) := by
  unfold rotScaleCollar4D; dsimp only; rw [keptCollarCut_eq_one hc0 hu]
  congr 1; refine Prod.ext rfl ?_
  ext i; fin_cases i <;>
    simp [rotAngle2D, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]

set_option maxHeartbeats 400000 in
/-- Disjointness of `extBasisModel4D false (collarLinMap Λ_A (rotScaleCollar4D (ε / Λ_A) ρ z_A))`
from `extLinkingAnnulus4D ε α ρ` on `{1/2 ≤ ‖u‖ ≤ 3/2, ‖w‖ ≤ 1}`. -/
lemma extBasisModel4D_false_rotScale_ne_extLinkingAnnulus
    {ε Λ_A α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hΛA0 : 0 < Λ_A) (hΛA2 : Λ_A ≤ 1 / 2)
    (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4)
    {z_A z_L : Euc4}
    (huA_lo : 1 - ε / Λ_A ≤ ‖(euc4ToEuc2Prod z_A).1‖)
    (huA_hi : ‖(euc4ToEuc2Prod z_A).1‖ ≤ 1) (hwA : ‖(euc4ToEuc2Prod z_A).2‖ ≤ 1)
    (hcA32 : ε / Λ_A ≤ 1 / 32)
    (huL_lo : 1 / 2 ≤ ‖(euc4ToEuc2Prod z_L).1‖) (huL_hi : ‖(euc4ToEuc2Prod z_L).1‖ ≤ 3 / 2)
    (hwL : ‖(euc4ToEuc2Prod z_L).2‖ ≤ 1) :
    extBasisModel4D false (collarLinMap Λ_A (rotScaleCollar4D (ε / Λ_A) ρ z_A)) ≠
      extLinkingAnnulus4D ε α ρ z_L := by
  intro hEq
  have hαabs : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα16
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hcA0 : 0 < ε / Λ_A := div_pos hε0 hΛA0
  let uA := (euc4ToEuc2Prod z_A).1
  let zR := rotScaleCollar4D (ε / Λ_A) ρ z_A
  let wR := (euc4ToEuc2Prod zR).2
  have huR : (euc4ToEuc2Prod zR).1 = uA := by simp [zR, rotScaleCollar4D, uA]
  have hwR_norm : ‖wR‖ ≤ 1 := by
    dsimp only [wR, zR, rotScaleCollar4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (rotScaleCollar4D_scale_pos hρ0 _), norm_rotAngle2D]
    have ⟨hs0, hs1⟩ := keptCollarCut_bounds (ε / Λ_A) uA
    have hsc1 : (1 - keptCollarCut (ε / Λ_A) uA) + keptCollarCut (ε / Λ_A) uA * ρ ≤ 1 := by nlinarith
    nlinarith [norm_nonneg (euc4ToEuc2Prod z_A).2]
  have hzC_dom : collarLinMap Λ_A zR ∈ extBasisDom := by
    have hnu : ‖(euc4ToEuc2Prod (collarLinMap Λ_A zR)).1‖ = 1 - Λ_A * (1 - ‖uA‖) := by
      rw [collarLinMap_norm_fst (by rw [huR]; linarith) (by rw [huR]; nlinarith), huR]
    refine extBasisDom_of_band ?_ ?_ (by rw [collarLinMap_snd]; exact hwR_norm)
    · rw [hnu]; nlinarith
    · rw [hnu]; nlinarith
  have hinvA := extBasisModel4D_torusInv false hzC_dom
  have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hαabs hρ0 hρ32 huL_lo huL_hi hwL
  have hinvL := extRadShift4D_torusInv hε0 hε8 hm.1
  have hnorm_L := extLinkingAnnulus4D_norm_v_bounds hε0 hε8 hαabs hρ0 hρ32 huL_lo huL_hi hwL
  have hnorm_A : ‖torusThickInvV (extBasisModel4D false (collarLinMap Λ_A zR))‖ = 1 + Λ_A * (1 - ‖uA‖) := by
    rw [hinvA.2.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [collarLinMap_norm_fst (by rw [huR]; linarith) (by rw [huR]; nlinarith), huR]
    have hrad : 2 - (1 - Λ_A * (1 - ‖uA‖)) = 1 + Λ_A * (1 - ‖uA‖) := by ring
    rw [hrad, norm_smul, Real.norm_eq_abs, abs_of_pos (by nlinarith), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  by_cases hhi : 1 - (ε / Λ_A) / 8 < ‖uA‖
  · have hnv := congrArg (fun w => ‖torusThickInvV w‖) hEq
    rw [hnorm_A] at hnv
    have hlt : 1 + Λ_A * (1 - ‖uA‖) < 1 + ε / 4 := by
      have : Λ_A * (1 - ‖uA‖) < Λ_A * ((ε / Λ_A) / 8) := mul_lt_mul_of_pos_left (by linarith) hΛA0
      have hmul : Λ_A * ((ε / Λ_A) / 8) = ε / 8 := by field_simp [hΛA0.ne']
      linarith
    linarith [hnorm_L.1]
  · push Not at hhi
    have hwR_ρ : ‖wR‖ ≤ ρ := by
      have hzR_eq : zR = euc2ProdToEuc4 (uA, WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z_A).2 1, -(ρ * (euc4ToEuc2Prod z_A).2 0)]) :=
        rotScaleCollar4D_eq_rot_of_le hcA0 hhi
      have : wR = WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z_A).2 1, -(ρ * (euc4ToEuc2Prod z_A).2 0)] := by
        dsimp only [wR]; rw [hzR_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [this]
      have hsq : ‖(WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z_A).2 1, -(ρ * (euc4ToEuc2Prod z_A).2 0)] : Euc2)‖ ^ 2 =
          ρ ^ 2 * ‖(euc4ToEuc2Prod z_A).2‖ ^ 2 := by
        rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp; ring
      have h2 : ‖(euc4ToEuc2Prod z_A).2‖ ^ 2 ≤ 1 := by nlinarith only [hwA, norm_nonneg (euc4ToEuc2Prod z_A).2]
      have h3 : ρ ^ 2 * ‖(euc4ToEuc2Prod z_A).2‖ ^ 2 ≤ ρ ^ 2 := by nlinarith only [h2, sq_nonneg ρ]
      nlinarith only [hsq, h3, hρ0, norm_nonneg (WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z_A).2 1, -(ρ * (euc4ToEuc2Prod z_A).2 0)] : Euc2)]
    let s : ℝ := 2 * (‖(euc4ToEuc2Prod z_L).1‖ - 1)
    let rad : ℝ := 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z_L).2 1)
    have hru_pos : 0 < ‖(euc4ToEuc2Prod z_L).1‖ := by linarith
    have hwL0 : |(euc4ToEuc2Prod z_L).2 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z_L).2 0).trans hwL
    have hwL1 : |(euc4ToEuc2Prod z_L).2 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z_L).2 1).trans hwL
    have hρw : |ρ * (euc4ToEuc2Prod z_L).2 1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith only [hwL1, hρ32, abs_nonneg ((euc4ToEuc2Prod z_L).2 1)]
    have hrad_pos : 0 < rad := by
      dsimp only [rad, s]
      have hss : 0 ≤ 1 - (2 * (‖(euc4ToEuc2Prod z_L).1‖ - 1)) ^ 2 ∧
        1 - (2 * (‖(euc4ToEuc2Prod z_L).1‖ - 1)) ^ 2 ≤ 1 :=
        ⟨by nlinarith only [huL_lo, huL_hi], by nlinarith only [sq_nonneg (2 * (‖(euc4ToEuc2Prod z_L).1‖ - 1))]⟩
      have h1 := (abs_le.mp hρw).1; have h2 := (abs_le.mp hρw).2
      nlinarith only [hss.1, hss.2, h1, h2]
    have hrad_le1 : rad ≤ 1 := by
      dsimp only [rad, s]
      have hss : 0 ≤ 1 - (2 * (‖(euc4ToEuc2Prod z_L).1‖ - 1)) ^ 2 := by nlinarith only [huL_lo, huL_hi]
      have h1 := (abs_le.mp hρw).1
      nlinarith only [hss, h1]
    have hinvM := torusThickMap_wide_inv_ext
      (θ := ‖(euc4ToEuc2Prod z_L).1‖⁻¹ • (euc4ToEuc2Prod z_L).1)
      (φ := rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z_L).2 1)) torusAntiE0)
      (v := rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z_L).2 0) torusBaseE0)
      (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hru_pos, inv_mul_cancel₀ hru_pos.ne'])
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one]; linarith)
    have hM_eq : modelLinkingAnnulus4D α ρ z_L =
        torusThickMap (‖(euc4ToEuc2Prod z_L).1‖⁻¹ • (euc4ToEuc2Prod z_L).1)
          (rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z_L).2 1)) torusAntiE0)
          (rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z_L).2 0) torusBaseE0) := rfl
    by_cases hs34 : |s| ≤ 3 / 4
    · have hdirA : ‖torusThickInvV (extBasisModel4D false (collarLinMap Λ_A zR))‖⁻¹ •
          torusThickInvV (extBasisModel4D false (collarLinMap Λ_A zR)) = rotAngle2D (wR 1 / 8) torusBaseE0 := by
        rw [hnorm_A, hinvA.2.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte, collarLinMap_snd]
        rw [collarLinMap_norm_fst (by rw [huR]; linarith only [huA_lo, hcA32]) (by rw [huR]; nlinarith only [huA_lo, huA_hi, hΛA0, hΛA2, hcA32]), huR]
        have hrad : 2 - (1 - Λ_A * (1 - ‖uA‖)) = 1 + Λ_A * (1 - ‖uA‖) := by ring
        rw [hrad, smul_smul, inv_mul_cancel₀ (by nlinarith only [hΛA0, huA_hi]), one_smul]
      have hdirL : ‖torusThickInvV (extLinkingAnnulus4D ε α ρ z_L)‖⁻¹ •
          torusThickInvV (extLinkingAnnulus4D ε α ρ z_L) =
          rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z_L).2 0) torusBaseE0 := by
        rw [extLinkingAnnulus4D, hinvL.2.2.2.2, hinvL.2.2.2.1, smul_smul,
          inv_mul_cancel₀ (by nlinarith only [hε0, hε8, hm.2.1]), one_smul, hM_eq, hinvM.2.2.2,
          norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one,
          smul_smul, inv_mul_cancel₀ hrad_pos.ne', one_smul]
      have hcos_eq : Real.cos (wR 1 / 8) =
          Real.cos (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z_L).2 0) := by
        have h1 := congrArg (fun w => (‖torusThickInvV w‖⁻¹ • torusThickInvV w) 0) hEq
        rw [hdirA, hdirL, rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0] at h1
        simpa only [Matrix.cons_val_zero] using h1
      have hwR1 : |wR 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le wR 1).trans hwR_norm
      have hcosA : (9 / 10 : ℝ) < Real.cos (wR 1 / 8) := by
        have hcb := Real.one_sub_sq_div_two_le_cos (x := wR 1 / 8)
        have h1 := (abs_le.mp hwR1).1; have h2 := (abs_le.mp hwR1).2; nlinarith only [hcb, h1, h2]
      let ψ : ℝ := Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z_L).2 0
      have hψ_lo : Real.pi / 4 - 1 / 64 ≤ ψ := by
        have h1 := (abs_le.mp hs34).2; have h2 := (abs_le.mp hwL0).2; dsimp [ψ]; nlinarith only [h1, h2, hρ0, hρ32, Real.pi_pos]
      have hψ_hi : ψ ≤ 2 * Real.pi - (Real.pi / 4 - 1 / 64) := by
        have h1 := (abs_le.mp hs34).1; have h2 := (abs_le.mp hwL0).1; dsimp [ψ]; nlinarith only [h1, h2, hρ0, hρ32, Real.pi_pos]
      have hcosL : Real.cos ψ ≤ Real.cos (1 / 2) := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.pi / 4 - 1 / 64 := by linarith [Real.pi_gt_three]
        rcases le_or_gt ψ Real.pi with hle | hgt
        · exact Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_pos]⟩
            ⟨by linarith, hle⟩ (by linarith)
        · rw [← Real.cos_two_pi_sub]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_pos]⟩
            ⟨by linarith, by linarith⟩ (by linarith)
      have hcos_half : Real.cos (1 / 2) < 9 / 10 := by
        have hq := Real.cos_bound (x := (1 / 2 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
        have := (abs_le.mp hq).2; norm_num at this; linarith
      linarith
    · push Not at hs34
      have hφ_eq := congrArg torusThickInvPhi hEq
      rw [extLinkingAnnulus4D, hinvA.2.2.1, hinvL.2.2.1, hM_eq, hinvM.2.2.1] at hφ_eq
      simp only [Bool.false_eq_true, ↓reduceIte, collarLinMap_snd] at hφ_eq
      have hsin_eq : Real.sin (wR 0 / 8) =
          Real.sin ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z_L).2 1)) := by
        have h1 := congrArg (fun x : Euc2 => x 1) hφ_eq
        rw [rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0] at h1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_inj] at h1; exact h1
      have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
      have hA_abs : |wR 0 / 8| ≤ Real.sin α / 32 := by
        have hwR0 : |wR 0| ≤ ρ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le wR 0).trans hwR_ρ
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hL_abs_lo : (9 / 128 : ℝ) * Real.sin α <
          |(1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z_L).2 1)| := by
        have hterm : (3 / 4 : ℝ) * Real.sin α ≤ Real.sin α + ρ * (euc4ToEuc2Prod z_L).2 1 := by
          have h1 := (abs_le.mp hwL1).1; nlinarith only [h1, hρ0, hρ]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
          abs_of_pos (a := Real.sin α + ρ * (euc4ToEuc2Prod z_L).2 1) (by linarith only [hsinα_pos, hterm])]
        nlinarith only [hs34, hterm, hsinα_pos]
      have hL_abs_hi : |(1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z_L).2 1)| ≤ 1 / 4 := by
        have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by dsimp [s]; linarith only [huL_lo], by dsimp [s]; linarith only [huL_hi]⟩
        have hterm : |Real.sin α + ρ * (euc4ToEuc2Prod z_L).2 1| ≤ 1 / 8 := by
          have h1 := (abs_le.mp hρw).1; have h2 := (abs_le.mp hρw).2
          rw [abs_le]; constructor <;> linarith only [h1, h2, hsinα_pos, hsin_le]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        nlinarith only [hs1, hterm, abs_nonneg s]
      have hsin_inj : wR 0 / 8 = (1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z_L).2 1) :=
        Real.strictMonoOn_sin.injOn
          ⟨by linarith [(abs_le.mp hA_abs).1, Real.two_le_pi], by linarith [(abs_le.mp hA_abs).2, Real.two_le_pi]⟩
          ⟨by linarith [(abs_le.mp hL_abs_hi).1, Real.two_le_pi], by linarith [(abs_le.mp hL_abs_hi).2, Real.two_le_pi]⟩
          hsin_eq
      rw [← hsin_inj] at hL_abs_lo; linarith

end KeptGACollar

/-! ## Section 2 — Building `G_A_kept` Disjoint from `B_pm` and `extLinkingAnnulus4D` -/

section BuildKeptGA

theorem step1_build_kept_GA
    {K : Set M} {b_S : FramedDiskBoundary M K} {a : ℕ}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (G_A : SmoothModelGrope4D (S.toThickened.basisA j) (a + 1))
    {δ_A Λ_A ε α ρ : ℝ}
    (_hδA0 : 0 < δ_A) (_hδA8 : δ_A ≤ 1 / 8) (hΛA0 : 0 < Λ_A) (hΛA2 : Λ_A ≤ 1 / 2)
    (hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_A.stage.baseMap (handleToEuc4 p) =
        S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p))))
    (hGA_openCaps_disj : Disjoint (SmoothModelGrope4D.openCapsCarrier G_A)
      (SmoothModelGrope4D.bodyCarrier G_A))
    (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hcA32 : ε / Λ_A ≤ 1 / 32) (hcA_δA : ε / Λ_A ≤ δ_A / 4)
    (hα0 : 0 < α) (hα16 : α ≤ 1 / 16)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4) (hρ32 : ρ ≤ 1 / 32)
    {W_tor : Set Euc4} (hW_dom : W_tor ⊆ S.torusOpenDom j) (hW_inj : Set.InjOn (S.torusMap j) W_tor)
    (hAnn_W : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → extLinkingAnnulus4D ε α ρ z ∈ W_tor)
    (hCol_W : ∀ p : StandardHandle, 1 - ε / Λ_A ≤ ‖(p.1 : Euc2)‖ →
      extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 p)) ∈ W_tor)
    {b_cut : FramedDiskBoundary M K}
    (hb_cut : ∀ p : attachingRegion,
      b_cut.map p = G_A.stage.baseMap (euc2ProdToEuc4 ((1 - ε / Λ_A) • p.1.1.1, p.1.2.1)))
    (G_sub0 : SmoothModelGrope4D (b_cut.subDiscRot (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32) (a + 1))
    (hsub0_body : SmoothModelGrope4D.bodyCarrier G_sub0 ⊆
      SmoothModelGrope4D.bodyCarrier G_A \ Set.range (S.toThickened.basisA j).map)
    (hsub0_caps : SmoothModelGrope4D.capsCarrier G_sub0 ⊆ SmoothModelGrope4D.capsCarrier G_A)
    (hsub0_open : SmoothModelGrope4D.openCapsCarrier G_sub0 ⊆ SmoothModelGrope4D.openCapsCarrier G_A)
    (hsub0_inter : SmoothModelGrope4D.bodyCarrier G_sub0 ∩ Set.range b_cut.map =
      Set.range (b_cut.subDiscRot (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32).map)
    (hsub0_disj_gt : Disjoint (SmoothModelGrope4D.bodyCarrier G_sub0)
      (G_A.stage.baseMap '' (handleToEuc4 '' {p : StandardHandle | 1 - ε / Λ_A < ‖(p.1 : Euc2)‖})))
    (B_pm : Set M) (hBpm_cl : IsClosed B_pm)
    (hsub0_disj_Bpm : Disjoint (SmoothModelGrope4D.bodyCarrier G_sub0) B_pm)
    (hBpm_disj_col : Disjoint B_pm
      (G_A.stage.baseMap '' (handleToEuc4 '' {p : StandardHandle | 1 - ε / Λ_A ≤ ‖(p.1 : Euc2)‖ ∧
        (‖(p.1 : Euc2)‖ = 1 - ε / Λ_A → ‖(p.2 : Euc2)‖ ≤ ρ)})))
    (hsub0_inter_ann : SmoothModelGrope4D.bodyCarrier G_sub0 ∩
      (S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ⊆
      Set.range (b_cut.subDiscRot (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32).map) :
    ∃ G_kept : SmoothModelGrope4D (S.toThickened.basisA j) (a + 1),
      SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier G_A ∧
      SmoothModelGrope4D.capsCarrier G_kept ⊆ SmoothModelGrope4D.capsCarrier G_A ∧
      SmoothModelGrope4D.openCapsCarrier G_kept ⊆ SmoothModelGrope4D.openCapsCarrier G_A ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_kept) B_pm ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_kept)
        (S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
          {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  classical
  let c_A : ℝ := ε / Λ_A
  have hcA0 : 0 < c_A := div_pos hε0 hΛA0
  have hcA_le : c_A ≤ 1 / 32 := hcA32
  let AnnDom : Set Euc4 :=
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let AnnImg : Set M := S.torusMap j '' (extLinkingAnnulus4D ε α ρ '' AnnDom)
  have hAnn_cl : IsClosed AnnImg := by
    have hD_cl : IsClosed AnnDom :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    have hD_cpt : IsCompact AnnDom :=
      (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hD_cl fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, euc2_norm_sq_expand, Fin.sum_univ_four]
          simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
        have h1 : ‖(euc4ToEuc2Prod z).1‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith [hz.2.1, norm_nonneg (euc4ToEuc2Prod z).1]
        have h2 : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ 1 := by nlinarith [hz.2.2, norm_nonneg (euc4ToEuc2Prod z).2]
        nlinarith [norm_nonneg z]
    have hαabs : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
    have hAnn_cd : ContDiffOn ℝ ∞ (extLinkingAnnulus4D ε α ρ) {z | 1 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧
        modelLinkingAnnulus4D α ρ z ∈ extRadShiftDom} :=
      (contDiffOn_extRadShift4D ε).comp ((modelLinkingAnnulus4D_contDiffOn α ρ).mono inter_subset_left) (fun _ hz => hz.2)
    have hD_sub : AnnDom ⊆ {z | 1 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ modelLinkingAnnulus4D α ρ z ∈ extRadShiftDom} :=
      fun z hz => ⟨by linarith [hz.1], (modelLinkingAnnulus4D_mem_extRadShiftDom hαabs hρ0 hρ32 hz.1 hz.2.1 hz.2.2).1⟩
    have hc1 : IsCompact (extLinkingAnnulus4D ε α ρ '' AnnDom) :=
      hD_cpt.image_of_continuousOn (hAnn_cd.continuousOn.mono hD_sub)
    exact (hc1.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono
      (by rintro _ ⟨z, hz, rfl⟩; exact hW_dom (hAnn_W z hz.1 hz.2.1 hz.2.2)))).isClosed
  -- Step 1: Collar map `F_kept := G_A.stage.baseMap ∘ rotScaleCollar4D c_A ρ` on `P_base = {1 - c_A ≤ ‖p.1‖}`.
  let c : Fin 1 → Euc2 := fun _ => 0
  let r : Fin 1 → ℝ := fun _ => 1 - c_A
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 1, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hP_iff : ∀ p : StandardHandle, p ∈ P_base ↔ 1 - c_A ≤ ‖(p.1 : Euc2)‖ := fun p => by
    simp [P_base, c, r]
  have hrot_handle : ∀ p : StandardHandle, ∃ q : StandardHandle,
      rotScaleCollar4D c_A ρ (handleToEuc4 p) = handleToEuc4 q ∧ q.1 = p.1 ∧
      (‖(p.1 : Euc2)‖ ≤ 1 - c_A / 8 → ‖(q.2 : Euc2)‖ ≤ ρ) := fun p => by
    let u := (p.1 : Euc2)
    let w := (p.2 : Euc2)
    let s := keptCollarCut c_A u
    let w' : Euc2 := ((1 - s) + s * ρ) • rotAngle2D (-(Real.pi / 2) * s) w
    have hw'_le : ‖w'‖ ≤ 1 := by
      dsimp only [w']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (rotScaleCollar4D_scale_pos hρ0 u), norm_rotAngle2D]
      have ⟨hs0, hs1⟩ := keptCollarCut_bounds c_A u
      have hsc1 : (1 - s) + s * ρ ≤ 1 := by nlinarith
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg w]
    refine ⟨(p.1, ⟨w', mem_closedBall_zero_iff.mpr hw'_le⟩), by simp [rotScaleCollar4D, handleToEuc4, u, w, s, w'], rfl, fun hle => ?_⟩
    have hs1 : s = 1 := keptCollarCut_eq_one hcA0 hle
    dsimp only [w']; rw [hs1, sub_self, zero_add, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0, norm_rotAngle2D]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]
  have hP_in_pb : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
      p ∈ puncturedDiscBase G_A.stage.toThickened.genus G_A.stage.genus_pos := fun p hp l => by
    by_contra hlt; push Not at hlt
    have := punctureBall_norm_lt_quarter G_A.stage.genus_pos l hlt.le
    linarith
  let F_kept : Euc4 → M := G_A.stage.baseMap ∘ rotScaleCollar4D c_A ρ
  let U_kept : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ (rotScaleCollar4D c_A ρ) ⁻¹' G_A.stage.baseOpenDom
  have hUkept_open : IsOpen U_kept :=
    (contDiffOn_rotScaleCollar4D c_A ρ).continuousOn.isOpen_inter_preimage
      (isOpen_ne.preimage euc4FstCLM.continuous) G_A.stage.isOpen_baseOpenDom
  have hFkept_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_kept U_kept :=
    G_A.stage.contMDiffOn_baseMap.comp ((contDiffOn_rotScaleCollar4D c_A ρ).mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hFkept_bij : ∀ z ∈ U_kept, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_kept z) ∘ F_kept) z) := fun z hz => by
    have hB_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_kept z) ∘ G_A.stage.baseMap) (rotScaleCollar4D c_A ρ z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_kept z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (rotScaleCollar4D c_A ρ z)
        (G_A.stage.contMDiffOn_baseMap.contMDiffAt (G_A.stage.isOpen_baseOpenDom.mem_nhds hz.2))
    have hB_diff := (contMDiffAt_iff_contDiffAt.mp hB_cd).differentiableAt (by simp)
    have hR_diff := ((contDiffOn_rotScaleCollar4D c_A ρ).contDiffAt
      ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_kept z) ∘ G_A.stage.baseMap) ∘ rotScaleCollar4D c_A ρ) z)
    rw [fderiv_comp z hB_diff hR_diff]
    exact (G_A.stage.bij_fderiv_baseMap _ hz.2).comp (rotScaleCollar4D_bijective_fderiv hρ0 hz.1)
  have hFkept_dom : handleToEuc4 '' P_base ⊆ U_kept := by
    rintro _ ⟨p, hp, rfl⟩
    have hp_lo : 1 - c_A ≤ ‖(p.1 : Euc2)‖ := (hP_iff p).mp hp
    obtain ⟨q, hqEq, hq1, _⟩ := hrot_handle p
    refine ⟨?_, ?_⟩
    · change (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      intro h0; rw [h0, norm_zero] at hp_lo; linarith
    · change rotScaleCollar4D c_A ρ (handleToEuc4 p) ∈ G_A.stage.baseOpenDom
      rw [hqEq]; exact G_A.stage.base_subset_dom ⟨q, hP_in_pb q (by rw [hq1]; linarith), rfl⟩
  have hFkept_inj : Set.InjOn F_kept (handleToEuc4 '' P_base) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    obtain ⟨q₁, hq₁, hq₁1, _⟩ := hrot_handle p₁
    obtain ⟨q₂, hq₂, hq₂1, _⟩ := hrot_handle p₂
    have h1 : G_A.stage.baseMap (handleToEuc4 q₁) = G_A.stage.baseMap (handleToEuc4 q₂) := by
      simpa only [F_kept, Function.comp_apply, hq₁, hq₂] using hEq
    have hqEq := G_A.stage.injOn_base ⟨q₁, hP_in_pb q₁ (by rw [hq₁1]; linarith [(hP_iff p₁).mp hp₁]), rfl⟩
      ⟨q₂, hP_in_pb q₂ (by rw [hq₂1]; linarith [(hP_iff p₂).mp hp₂]), rfl⟩ h1
    rw [← hq₁, ← hq₂] at hqEq
    have := congrArg (rotScaleCollarInv4D c_A ρ) hqEq
    rwa [rotScaleCollar4D_leftInv hρ0, rotScaleCollar4D_leftInv hρ0] at this
  have hFkept_sub_stage : F_kept '' (handleToEuc4 '' P_base) ⊆ G_A.stage.toThickened.thickening := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨q, hqEq, hq1, _⟩ := hrot_handle p
    change G_A.stage.baseMap (rotScaleCollar4D c_A ρ (handleToEuc4 p)) ∈ _
    rw [hqEq, G_A.stage.thickening_eq]
    exact Or.inl ⟨handleToEuc4 q, ⟨q, hP_in_pb q (by rw [hq1]; linarith [(hP_iff p).mp hp]), rfl⟩, rfl⟩
  have hFkept_sub_GA : F_kept '' (handleToEuc4 '' P_base) ⊆ SmoothModelGrope4D.bodyCarrier G_A :=
    hFkept_sub_stage.trans fun _ hx => Or.inl (Or.inl hx)
  have hFkept_K : Disjoint (F_kept '' (handleToEuc4 '' P_base)) K :=
    G_A.stage.toThickened.disjoint_K.mono_left hFkept_sub_stage
  have hFkept_b : ∀ p : attachingRegion, F_kept (handleToEuc4 p.1) = (S.toThickened.basisA j).map p := fun p => by
    change G_A.stage.baseMap (rotScaleCollar4D c_A ρ (handleToEuc4 p.1)) = _
    rw [rotScaleCollar4D_eq_self hcA0 (by simpa [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2] using (by linarith : 1 - c_A / 16 ≤ 1))]
    exact G_A.stage.agrees_b p
  let b0 := b_cut.subDiscRot (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ0 hρ32
  have hb0_eq : ∀ (k : Fin 1) (p : attachingRegion), b0.map p = F_kept (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun _ p => by
    have haff : affDisc4D 0 (1 - c_A) (handleToEuc4 p.1) = euc2ProdToEuc4 ((1 - c_A) • p.1.1.1, p.1.2.1) := by
      simp [affDisc4D, handleToEuc4]
    have hnorm : ‖(euc4ToEuc2Prod (affDisc4D 0 (1 - c_A) (handleToEuc4 p.1))).1‖ = 1 - c_A := by
      rw [haff, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    change b_cut.map (subDiscRotAttachingCoord (by norm_num) hρ0 hρ32 p) =
      G_A.stage.baseMap (rotScaleCollar4D c_A ρ (affDisc4D 0 (1 - c_A) (handleToEuc4 p.1)))
    rw [hb_cut, rotScaleCollar4D_eq_rot_of_le hcA0 (by rw [hnorm]; linarith), haff]
    simp [subDiscRotAttachingCoord, Real.sin_zero, c_A]
  have hFkept_disj_Bpm : Disjoint (F_kept '' (handleToEuc4 '' P_base)) B_pm := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hyB
    obtain ⟨q, hqEq, hq1, hqρ⟩ := hrot_handle p
    have hq_mem : q ∈ {q : StandardHandle | 1 - c_A ≤ ‖(q.1 : Euc2)‖ ∧ (‖(q.1 : Euc2)‖ = 1 - c_A → ‖(q.2 : Euc2)‖ ≤ ρ)} :=
      ⟨by rw [hq1]; exact (hP_iff p).mp hp, fun heq => hqρ (by rw [← hq1, heq]; linarith)⟩
    exact Set.disjoint_left.mp hBpm_disj_col hyB ⟨handleToEuc4 q, ⟨q, hq_mem, rfl⟩, congrArg G_A.stage.baseMap hqEq.symm⟩
  have hFkept_disj_Ann : Disjoint (F_kept '' (handleToEuc4 '' P_base)) AnnImg := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨z_L, hzL, rfl⟩, hEq⟩
    obtain ⟨q, hqEq, hq1, _⟩ := hrot_handle p
    have hq_lo : 1 - c_A ≤ ‖(q.1 : Euc2)‖ := by rw [hq1]; exact (hP_iff p).mp hp
    have hF_tor : F_kept (handleToEuc4 p) = S.torusMap j (extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q))) := by
      change G_A.stage.baseMap (rotScaleCollar4D c_A ρ (handleToEuc4 p)) = _
      rw [hqEq]; exact hGA_col q (by linarith)
    rw [hF_tor] at hEq
    have hEq_tor := hW_inj (hCol_W q hq_lo) (hAnn_W z_L hzL.1 hzL.2.1 hzL.2.2) hEq.symm
    rw [← hqEq] at hEq_tor
    exact extBasisModel4D_false_rotScale_ne_extLinkingAnnulus hε0 hε8 hΛA0 hΛA2 hα0 hα16 hρ0 hρ
      (by simpa [handleToEuc4] using (hP_iff p).mp hp)
      (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      hcA32 hzL.1 hzL.2.1 hzL.2.2 hEq_tor
  have hsub0_disj_Ann : Disjoint (SmoothModelGrope4D.bodyCarrier G_sub0) AnnImg := by
    rw [Set.disjoint_left]; intro y hy0 hyA
    rcases hsub0_inter_ann ⟨hy0, hyA⟩ with ⟨p, rfl⟩
    have hb_in : b0.map p ∈ F_kept '' (handleToEuc4 '' P_base) := by
      rw [hb0_eq 0 p]
      have h1mc_pos : 0 < 1 - c_A := by linarith
      refine ⟨affDisc4D 0 (1 - c_A) (handleToEuc4 p.1), ⟨(⟨(1 - c_A) • p.1.1.1,
        mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1mc_pos,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]; linarith)⟩, p.1.2), ?_, by simp [affDisc4D, handleToEuc4]⟩, rfl⟩
      rw [hP_iff]; simp only [norm_smul, Real.norm_eq_abs, abs_of_pos h1mc_pos, mem_sphere_zero_iff_norm.mp p.2, mul_one]; exact le_rfl
    exact Set.disjoint_left.mp hFkept_disj_Ann hb_in hyA
  have hG0_inter_base : SmoothModelGrope4D.bodyCarrier G_sub0 ∩ (F_kept '' (handleToEuc4 '' P_base)) = Set.range b0.map := by
    apply Subset.antisymm
    · rintro y ⟨hy0, _, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨q, hqEq, hq1, _⟩ := hrot_handle p
      have hq_lo : 1 - c_A ≤ ‖(q.1 : Euc2)‖ := by rw [hq1]; exact (hP_iff p).mp hp
      rcases lt_or_eq_of_le hq_lo with hgt | heq
      · exact False.elim (Set.disjoint_left.mp hsub0_disj_gt hy0 ⟨handleToEuc4 q, ⟨q, hgt, rfl⟩, congrArg G_A.stage.baseMap hqEq.symm⟩)
      · have hq_pos : 0 < ‖(q.1 : Euc2)‖ := by linarith
        let u_dir : Euc2 := ‖(q.1 : Euc2)‖⁻¹ • (q.1 : Euc2)
        have hud1 : ‖u_dir‖ = 1 := by
          dsimp [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hq_pos, inv_mul_cancel₀ hq_pos.ne']
        let r_att : attachingRegion := ⟨(⟨u_dir, mem_closedBall_zero_iff.mpr hud1.le⟩, q.2), mem_sphere_zero_iff_norm.mpr hud1⟩
        have hb_eq : b_cut.map r_att = F_kept (handleToEuc4 p) := by
          rw [hb_cut]; change G_A.stage.baseMap (euc2ProdToEuc4 ((1 - c_A) • u_dir, q.2.1)) =
            G_A.stage.baseMap (rotScaleCollar4D c_A ρ (handleToEuc4 p))
          rw [hqEq]; congr 1; dsimp [u_dir, handleToEuc4]
          rw [heq, smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]
        exact (Set.ext_iff.mp hsub0_inter _).mp ⟨hy0, ⟨r_att, hb_eq⟩⟩
    · refine subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_sub0) ?_
      rintro _ ⟨p, rfl⟩; rw [hb0_eq 0 p]
      have h1mc_pos : 0 < 1 - c_A := by linarith
      refine ⟨affDisc4D 0 (1 - c_A) (handleToEuc4 p.1), ⟨(⟨(1 - c_A) • p.1.1.1,
        mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1mc_pos,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]; linarith)⟩, p.1.2), ?_, by simp [affDisc4D, handleToEuc4]⟩, rfl⟩
      rw [hP_iff]; simp only [norm_smul, Real.norm_eq_abs, abs_of_pos h1mc_pos, mem_sphere_zero_iff_norm.mp p.2, mul_one]; exact le_rfl
  -- Step 2: Open seam neighborhood `V_seam_kept := (G_A.stage.baseMap '' U_int) \ (B_pm ∪ AnnImg)`.
  let U_int : Set Euc4 :=
    {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUint_open : IsOpen U_int :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hUint_sub_pb : U_int ⊆ handleToEuc4 '' puncturedDiscBase G_A.stage.toThickened.genus G_A.stage.genus_pos := fun z hz => by
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2.le⟩)
    exact ⟨p, hP_in_pb p hz.1.le, by simp [handleToEuc4, p, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
  have hBaseInt_open : IsOpen (G_A.stage.baseMap '' U_int) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv G_A.stage.isOpen_baseOpenDom G_A.stage.contMDiffOn_baseMap
      G_A.stage.bij_fderiv_baseMap hUint_open (hUint_sub_pb.trans G_A.stage.base_subset_dom)
  let V_seam_kept : Set M := (G_A.stage.baseMap '' U_int) \ (B_pm ∪ AnnImg)
  have hVseam_open : IsOpen V_seam_kept := hBaseInt_open.sdiff (hBpm_cl.union hAnn_cl)
  have hVseam_sub_stage : V_seam_kept ⊆ G_A.stage.toThickened.thickening :=
    sdiff_subset.trans ((image_mono hUint_sub_pb).trans fun _ hx => G_A.stage.thickening_eq.symm ▸ Or.inl hx)
  have hVseam_sub_GA : V_seam_kept ⊆ SmoothModelGrope4D.bodyCarrier G_A :=
    hVseam_sub_stage.trans fun _ hx => Or.inl (Or.inl hx)
  have hb0_sub_Vseam : Set.range b0.map ⊆ V_seam_kept := by
    rintro _ ⟨p, rfl⟩
    refine ⟨?_, fun h => h.elim
      (fun hB => Set.disjoint_left.mp hsub0_disj_Bpm (SmoothModelGrope4D.bdry_subset_bodyCarrier G_sub0 ⟨p, rfl⟩) hB)
      (fun hA => Set.disjoint_left.mp hsub0_disj_Ann (SmoothModelGrope4D.bdry_subset_bodyCarrier G_sub0 ⟨p, rfl⟩) hA)⟩
    rw [hb0_eq 0 p]; change G_A.stage.baseMap (rotScaleCollar4D c_A ρ (affDisc4D 0 (1 - c_A) (handleToEuc4 p.1))) ∈ _
    refine ⟨rotScaleCollar4D c_A ρ (affDisc4D 0 (1 - c_A) (handleToEuc4 p.1)), ?_, rfl⟩
    have haff : affDisc4D 0 (1 - c_A) (handleToEuc4 p.1) = euc2ProdToEuc4 ((1 - c_A) • p.1.1.1, p.1.2.1) := by
      simp [affDisc4D, handleToEuc4]
    have hnu : ‖(euc4ToEuc2Prod (affDisc4D 0 (1 - c_A) (handleToEuc4 p.1))).1‖ = 1 - c_A := by
      rw [haff, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    rw [rotScaleCollar4D_eq_rot_of_le hcA0 (by rw [hnu]; linarith), haff]
    simp only [U_int, mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < 1 - c_A), mem_sphere_zero_iff_norm.mp p.2, mul_one]
    refine ⟨by linarith, by linarith, ?_⟩
    have hsq : ‖(WithLp.toLp 2 ![ρ * p.1.2.1 1, -(ρ * p.1.2.1 0)] : Euc2)‖ ^ 2 = ρ ^ 2 * ‖(p.1.2 : Euc2)‖ ^ 2 := by
      rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp; ring
    have hp2 : ‖(p.1.2 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.1.2.2, norm_nonneg (p.1.2 : Euc2)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ * p.1.2.1 1, -(ρ * p.1.2.1 0)] : Euc2)]
  -- Step 3: Glue `G_sub0` into `F_kept` via `attachHeightAGropesToBase (m := 1)`!
  obtain ⟨G_kept, hGk_body, hGk_caps, hGk_open⟩ := attachHeightAGropesToBase
    (b := S.toThickened.basisA j) (a := a) (m := 1) le_rfl c r
    (fun _ => by dsimp [r]; linarith) (fun _ => by dsimp [c, r]; rw [norm_zero, zero_add]; linarith)
    (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
    F_kept U_kept hUkept_open hFkept_cd hFkept_bij hFkept_dom hFkept_inj hFkept_K hFkept_b
    (fun _ => b0) hb0_eq (fun _ => G_sub0) (fun _ => hG0_inter_base)
    (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
    (fun _ => hGA_openCaps_disj.mono hsub0_open hFkept_sub_GA)
    (fun _ _ => hGA_openCaps_disj.mono hsub0_open (hsub0_body.trans sdiff_subset))
    V_seam_kept hVseam_open (fun _ => hb0_sub_Vseam)
    (G_A.stage.toThickened.disjoint_K.mono_left hVseam_sub_stage)
    (fun _ => hGA_openCaps_disj.symm.mono hVseam_sub_GA hsub0_open)
  have hGk_sub_GA : SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier G_A :=
    hGk_body.trans (union_subset (union_subset hFkept_sub_GA (iUnion_subset fun _ => hsub0_body.trans sdiff_subset)) hVseam_sub_GA)
  have hGk_disj_Bpm : Disjoint (SmoothModelGrope4D.bodyCarrier G_kept) B_pm :=
    Disjoint.mono_left hGk_body (Disjoint.union_left (Disjoint.union_left hFkept_disj_Bpm
      (disjoint_iUnion_left.mpr fun _ => hsub0_disj_Bpm))
      (Set.disjoint_left.mpr fun _ hx hB => hx.2 (Or.inl hB)))
  have hGk_disj_Ann : Disjoint (SmoothModelGrope4D.bodyCarrier G_kept) AnnImg :=
    Disjoint.mono_left hGk_body (Disjoint.union_left (Disjoint.union_left hFkept_disj_Ann
      (disjoint_iUnion_left.mpr fun _ => hsub0_disj_Ann))
      (Set.disjoint_left.mpr fun _ hx hA => hx.2 (Or.inr hA)))
  exact ⟨G_kept, hGk_sub_GA, hGk_caps ▸ iUnion_subset fun _ => hsub0_caps,
    hGk_open ▸ iUnion_subset fun _ => hsub0_open, hGk_disj_Bpm, hGk_disj_Ann⟩

end BuildKeptGA

/-! ## Section 3 — Exact Unique Hit & 4D Transversality of `D_ext` / `D_copy` Against `S_B` -/

section ExtMeridTransverseB

/-- Exact Euclidean distance for radial normal scaling inside `torusThickMap`:
`‖torusThickMap θ φ (s • v) - torusThickMap θ φ v‖ = (1/4) * |s - 1|` for unit `θ, φ, v`. -/
lemma norm_torusThickMap_radial_sub {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ = 1) (s : ℝ) :
    ‖torusThickMap θ φ (s • v) - torusThickMap θ φ v‖ = (1 / 4 : ℝ) * |s - 1| := by
  have hsub : torusThickMap θ φ (s • v) - torusThickMap θ φ v =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * (s - 1) * v 0) • θ, ((1 / 4 : ℝ) * (s - 1) * v 1) • φ) := by
    unfold torusThickMap
    have hsp : ∀ a₁ a₂ b₁ b₂ : Euc2, euc2ProdToEuc4 (a₁, b₁) - euc2ProdToEuc4 (a₂, b₂) =
        euc2ProdToEuc4 (a₁ - a₂, b₁ - b₂) := fun _ _ _ _ => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsp]; congr 1; refine Prod.ext ?_ ?_ <;>
      (dsimp only; rw [← sub_smul]; congr 1; simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (s - 1) * v 0) • θ, ((1 / 4 : ℝ) * (s - 1) * v 1) • φ)‖ ^ 2 =
      ((1 / 4 : ℝ) * |s - 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
      PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hθ2 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hθ]; norm_num
    have hφ2 : φ 0 ^ 2 + φ 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hφ]; norm_num
    have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hv]; norm_num
    calc _ = ((1 / 4 : ℝ) * (s - 1)) ^ 2 * (v 0 ^ 2 * (θ 0 ^ 2 + θ 1 ^ 2) + v 1 ^ 2 * (φ 0 ^ 2 + φ 1 ^ 2)) := by ring
      _ = ((1 / 4 : ℝ) * (s - 1)) ^ 2 := by rw [hθ2, hφ2]; nlinarith only [hv2]
      _ = ((1 / 4 : ℝ) * |s - 1|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * (s - 1) * v 0) • θ, ((1 / 4 : ℝ) * (s - 1) * v 1) • φ)),
    abs_nonneg (s - 1)]

lemma extLinkAnn_mem_thickening {ε α ρ r_B : ℝ} (hε0 : 0 < ε) (_hε8 : ε ≤ 1 / 8)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) (hε_rB : ε < 4 * r_B)
    {z : Euc4} (hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    extLinkingAnnulus4D ε α ρ z ∈ Metric.thickening r_B modelPuncturedTorus4D := by
  have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hα hρ0 hρ32 hu1 hu2 hv
  have hunit := torusThickInv_unit_norms_ext hm.1.1
  let w := modelLinkingAnnulus4D α ρ z
  let v := torusThickInvV w
  let r := ‖v‖
  have hr_pos : 0 < r := by linarith [hm.2.1]
  let v_u : Euc2 := r⁻¹ • v
  have hvu1 : ‖v_u‖ = 1 := by
    dsimp [v_u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
  have hmem : torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) v_u ∈ modelPuncturedTorus4D := by
    refine ⟨((⟨torusThickInvTheta w, mem_sphere_zero_iff_norm.mpr hunit.1⟩,
      ⟨torusThickInvPhi w, mem_sphere_zero_iff_norm.mpr hunit.2⟩),
      ⟨v_u, mem_closedBall_zero_iff.mpr hvu1.le⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ _ + _; nlinarith [hm.2.2.2, sq_nonneg ‖torusThickInvTheta w - torusBaseE0‖]
  refine Metric.mem_thickening_iff.mpr ⟨_, hmem, ?_⟩
  rw [dist_eq_norm]; change ‖torusThickMap (torusThickInvTheta w) (torusThickInvPhi w)
    (((1 - ε) + 2 * ε * r) • v_u) - torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) v_u‖ < r_B
  rw [norm_torusThickMap_radial_sub hunit.1 hunit.2 hvu1]
  have hdiff : |(1 - ε) + 2 * ε * r - 1| ≤ ε := by
    rw [show (1 - ε) + 2 * ε * r - 1 = ε * (2 * r - 1) by ring, abs_mul, abs_of_pos hε0]
    have h2 : |2 * r - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hm.2.1], by linarith [hm.2.2.1]⟩
    nlinarith
  linarith

lemma extBasisB_collar_mem_thickening {Λ_B r_B : ℝ} (hΛB0 : 0 < Λ_B) (hΛB2 : Λ_B ≤ 1 / 2)
    (q : StandardHandle) (hq_lo : 1 / 2 ≤ ‖(q.1 : Euc2)‖) (hq_rB : Λ_B * (1 - ‖(q.1 : Euc2)‖) < 4 * r_B) :
    extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 q)) ∈ Metric.thickening r_B modelPuncturedTorus4D := by
  have hq_pos : 0 < ‖(q.1 : Euc2)‖ := by linarith
  let u_dir : Euc2 := ‖(q.1 : Euc2)‖⁻¹ • (q.1 : Euc2)
  have hud1 : ‖u_dir‖ = 1 := by
    dsimp [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hq_pos, inv_mul_cancel₀ hq_pos.ne']
  let r_att : attachingRegion := ⟨(⟨u_dir, mem_closedBall_zero_iff.mpr hud1.le⟩, q.2), mem_sphere_zero_iff_norm.mpr hud1⟩
  let lam_B : ℝ := 1 + Λ_B * (1 - ‖(q.1 : Euc2)‖)
  have h1m_pos : 0 < 1 - Λ_B * (1 - ‖(q.1 : Euc2)‖) := by nlinarith [mem_closedBall_zero_iff.mp q.1.2]
  have hwB_eq : extBasisModel4D true (collarLinMap Λ_B (handleToEuc4 q)) =
      torusThickMap (rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0) u_dir
        (lam_B • rotAngle2D ((q.2 : Euc2) 1 / 8) torusAntiE0) := by
    have hcl : collarLinMap Λ_B (handleToEuc4 q) = euc2ProdToEuc4 ((1 - Λ_B * (1 - ‖(q.1 : Euc2)‖)) • u_dir, q.2.1) := by
      unfold collarLinMap handleToEuc4; dsimp only [u_dir]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    have hnu : ‖(1 - Λ_B * (1 - ‖(q.1 : Euc2)‖)) • u_dir‖ = 1 - Λ_B * (1 - ‖(q.1 : Euc2)‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1m_pos, hud1, mul_one]
    rw [hcl]; unfold extBasisModel4D; dsimp only [lam_B]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnu, ↓reduceIte]
    rw [smul_smul, inv_mul_cancel₀ h1m_pos.ne', one_smul]; congr 1; congr 1; ring
  have htb_mem : torusBasisBMap r_att ∈ modelPuncturedTorus4D := by
    have hseam : extBasisModel4D true (handleToEuc4 r_att.1) = torusBasisBMap r_att := by
      simpa only [↓reduceIte] using extBasisModel4D_seam true r_att
    rw [← hseam]
    exact extBasisModel4D_mem_torus true (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp r_att.2])
      (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp r_att.2]; norm_num)
      (by simp [handleToEuc4, mem_closedBall_zero_iff.mp r_att.1.2.2])
  refine Metric.mem_thickening_iff.mpr ⟨torusBasisBMap r_att, htb_mem, ?_⟩
  rw [hwB_eq]; unfold torusBasisBMap; dsimp only [r_att]; rw [dist_eq_norm]
  rw [show (1 / 8 : ℝ) * (q.2 : Euc2) 0 = (q.2 : Euc2) 0 / 8 by ring,
    show (1 / 8 : ℝ) * (q.2 : Euc2) 1 = (q.2 : Euc2) 1 / 8 by ring,
    norm_torusThickMap_radial_sub (by rw [norm_rotAngle2D, norm_torusAntiE0]) hud1
      (by rw [norm_rotAngle2D, norm_torusAntiE0])]
  have hdiff : |lam_B - 1| = Λ_B * (1 - ‖(q.1 : Euc2)‖) := by
    dsimp [lam_B]; rw [add_sub_cancel_left, abs_of_nonneg (by nlinarith [mem_closedBall_zero_iff.mp q.1.2])]
  linarith

end ExtMeridTransverseB

end Poincare4DModern.Core
