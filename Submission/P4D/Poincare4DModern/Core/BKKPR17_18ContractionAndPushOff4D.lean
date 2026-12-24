import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SeamCollarAndGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapters 15 & 17 — Basis-Swap Symmetry, Smooth Quarter-Circle Bend & Asymmetric Surface Contraction

This module provides:
1. **Part 1 — Exact Basis Swap (`SmoothModelSurfaceStage4D.swapBasis`, `SmoothModelAsymGrope4D.swap`)
   and Isometric `DiscAuto2D` Builders (`DiscAuto2D.neg`, `DiscAuto2D.conjEps`)**.
2. **Part 2 — Smooth Quarter-Circle Frenet Bend (`qbAngle`, `qbX`, `qbY`, `qbFrenet`)**:
   globally injective & non-singular `C^∞` 90° bend from horizontal (`t ≤ 1/4`) to vertical (`t ≥ 3/4`).
3. **Part 3 — Smooth Asymmetric Surface Contraction (`asymmetricContractSurfaceStageA`,
   `asymmetricContractSurfaceStageB`)** (added next).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Basis-Swap Diffeomorphism on `SmoothModelSurfaceStage4D` & Isometric `DiscAuto2D`s -/

section BasisSwapAndDiscAutos

/-- Smooth cutoff `χ_swap(θ, φ) ∈ [0, 1]` vanishing near the puncture seam `‖θ - e₀‖² + ‖φ - e₀‖² = 1/16`
(for `≤ 1/8`) and equal to `1` for `‖θ - e₀‖² + ‖φ - e₀‖² ≥ 1/4` (covering `basisA` and `basisB`). -/
def torusSwapChi (θ φ : Euc2) : ℝ :=
  Real.smoothTransition (8 * (‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - 1 / 8))

lemma torusSwapChi_symm (θ φ : Euc2) : torusSwapChi φ θ = torusSwapChi θ φ := by
  unfold torusSwapChi; ring_nf

lemma torusSwapChi_eq_zero {θ φ : Euc2}
    (h : ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 ≤ 1 / 8) :
    torusSwapChi θ φ = 0 := by
  unfold torusSwapChi
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma torusSwapChi_eq_one {θ φ : Euc2}
    (h : 1 / 4 ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2) :
    torusSwapChi θ φ = 1 := by
  unfold torusSwapChi
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma contDiff_torusSwapChi :
    ContDiff ℝ ∞ (fun p : Euc2 × Euc2 => torusSwapChi p.1 p.2) := by
  unfold torusSwapChi
  have h1 : ContDiff ℝ ∞ (fun p : Euc2 × Euc2 => ‖p.1 - torusBaseE0‖ ^ 2) := by
    have heq : (fun p : Euc2 × Euc2 => ‖p.1 - torusBaseE0‖ ^ 2) =
        fun p => (p.1 0 - 1) ^ 2 + (p.1 1) ^ 2 := by
      funext p; rw [euc2_norm_sq_expand]
      simp [torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [heq]
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst).sub contDiff_const).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst).pow 2)
  have h2 : ContDiff ℝ ∞ (fun p : Euc2 × Euc2 => ‖p.2 - torusBaseE0‖ ^ 2) := by
    have heq : (fun p : Euc2 × Euc2 => ‖p.2 - torusBaseE0‖ ^ 2) =
        fun p => (p.2 0 - 1) ^ 2 + (p.2 1) ^ 2 := by
      funext p; rw [euc2_norm_sq_expand]
      simp [torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [heq]
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).sub contDiff_const).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).pow 2)
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul ((h1.add h2).sub contDiff_const))

/-- Rotation-invariant open neighborhood `{z ∈ torusThickOpenDom | ‖torusThickInvV z‖ < 3 / 2}` of
`modelPuncturedTorus4D` inside `torusThickOpenDom`. -/
def torusSwapOpenDom : Set Euc4 :=
  {z : Euc4 | z ∈ torusThickOpenDom ∧ ‖torusThickInvV z‖ < 3 / 2}

lemma isOpen_torusSwapOpenDom : IsOpen torusSwapOpenDom := by
  have hinv_cont : ContinuousOn torusThickInvV torusThickOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hopen_lt : IsOpen {z : Euc4 | z ∈ torusThickOpenDom ∧ ‖torusThickInvV z‖ < 3 / 2} := by
    have h1 := hinv_cont.norm.isOpen_inter_preimage isOpen_torusThickOpenDom
      (isOpen_lt continuous_id (continuous_const (y := (3 / 2 : ℝ))))
    simpa [Set.inter_def, Set.mem_preimage] using h1
  exact hopen_lt

lemma torusThickMap_mem_torusSwapOpenDom {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 3 / 2) :
    torusThickMap θ φ v ∈ torusSwapOpenDom := by
  have hv0 : |v 0| < 3 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt hv
  have hv1 : |v 1| < 3 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hv
  have hp0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith only [(abs_lt.mp hv0).1]
  have hp1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith only [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφ, mul_one]
  have hdom : torusThickMap θ φ v ∈ torusThickOpenDom := by
    change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ < 3 / 2 ∧
      (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ < 3 / 2
    rw [hn1, hn2]
    rcases abs_lt.mp hv0 with ⟨h0l, h0u⟩; rcases abs_lt.mp hv1 with ⟨h1l, h1u⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hinv_v : torusThickInvV (torusThickMap θ φ v) = v := by
    unfold torusThickInvV; rw [hn1, hn2]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨hdom, hinv_v.symm ▸ hv⟩

lemma modelPuncturedTorus4D_subset_torusSwapOpenDom :
    modelPuncturedTorus4D ⊆ torusSwapOpenDom := by
  rintro _ ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
  exact torusThickMap_mem_torusSwapOpenDom
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
    (lt_of_le_of_lt (mem_closedBall_zero_iff.mp v.2) (by norm_num))

/-- Smooth `C^∞` diffeomorphism of `torusSwapOpenDom` swapping `θ ↔ φ` and rotating `v` by
`sgn * π * torusSwapChi(θ, φ)`. -/
def torusSwapAB4DWithSign (sgn : ℝ) (z : Euc4) : Euc4 :=
  let θ := torusThickInvTheta z
  let φ := torusThickInvPhi z
  let v := torusThickInvV z
  torusThickMap φ θ (rotAngle2D (sgn * Real.pi * torusSwapChi θ φ) v)

/-- Forward basis-swap diffeomorphism `torusSwapAB4D` (`basisA ↔ basisB`). -/
def torusSwapAB4D (z : Euc4) : Euc4 := torusSwapAB4DWithSign 1 z

/-- Exact smooth inverse of `torusSwapAB4D` on `torusSwapOpenDom`. -/
def torusSwapAB4DInv (z : Euc4) : Euc4 := torusSwapAB4DWithSign (-1) z

private lemma rotAngle2D_pi_apply (v : Euc2) : rotAngle2D Real.pi v = -v := by
  ext i; fin_cases i <;>
    simp [rotAngle2D, Real.cos_pi, Real.sin_pi, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma torusThickInv_eq_of_lt32 {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 3 / 2) :
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 3 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt hv
  have hv1 : |v 1| < 3 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hv
  have hp0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith only [(abs_lt.mp hv0).1]
  have hp1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith only [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφ, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · unfold torusThickInvTheta; rw [hn1]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hp0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
  · unfold torusThickInvV; rw [hn1, hn2]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

lemma torusSwapAB4DWithSign_apply {sgn : ℝ} {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 3 / 2) :
    torusSwapAB4DWithSign sgn (torusThickMap θ φ v) =
      torusThickMap φ θ (rotAngle2D (sgn * Real.pi * torusSwapChi θ φ) v) := by
  unfold torusSwapAB4DWithSign
  rcases torusThickInv_eq_of_lt32 hθ hφ hv with ⟨ht, hp, hv'⟩
  rw [ht, hp, hv']

lemma torusSwapAB4DWithSign_mem_swapOpenDom (sgn : ℝ) {z : Euc4} (hz : z ∈ torusSwapOpenDom) :
    torusSwapAB4DWithSign sgn z ∈ torusSwapOpenDom := by
  have hθ : ‖torusThickInvTheta z‖ = 1 := by
    have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [hz.1.1]
    unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hφ : ‖torusThickInvPhi z‖ = 1 := by
    have hpos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith only [hz.1.2.2.1]
    unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  exact torusThickMap_mem_torusSwapOpenDom hφ hθ (by rw [norm_rotAngle2D]; exact hz.2)

lemma torusSwapAB4D_leftInv {z : Euc4} (hz : z ∈ torusSwapOpenDom) :
    torusSwapAB4DInv (torusSwapAB4D z) = z := by
  have hθ : ‖torusThickInvTheta z‖ = 1 := by
    have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [hz.1.1]
    unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hφ : ‖torusThickInvPhi z‖ = 1 := by
    have hpos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith only [hz.1.2.2.1]
    unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  unfold torusSwapAB4DInv torusSwapAB4D
  have h1 : torusSwapAB4DWithSign 1 z =
      torusThickMap (torusThickInvPhi z) (torusThickInvTheta z)
        (rotAngle2D (1 * Real.pi * torusSwapChi (torusThickInvTheta z) (torusThickInvPhi z)) (torusThickInvV z)) := rfl
  rw [h1, torusSwapAB4DWithSign_apply hφ hθ (by rw [norm_rotAngle2D]; exact hz.2),
    ← rotAngle2D_add, torusSwapChi_symm]
  have h0 : (-1 : ℝ) * Real.pi * torusSwapChi (torusThickInvTheta z) (torusThickInvPhi z) +
      1 * Real.pi * torusSwapChi (torusThickInvTheta z) (torusThickInvPhi z) = 0 := by ring
  rw [h0, rotAngle2D_zero]
  exact torusThickMap_rightInverse hz.1

lemma torusSwapAB4D_rightInv {z : Euc4} (hz : z ∈ torusSwapOpenDom) :
    torusSwapAB4D (torusSwapAB4DInv z) = z := by
  have hθ : ‖torusThickInvTheta z‖ = 1 := by
    have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [hz.1.1]
    unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hφ : ‖torusThickInvPhi z‖ = 1 := by
    have hpos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith only [hz.1.2.2.1]
    unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  unfold torusSwapAB4D torusSwapAB4DInv
  have h1 : torusSwapAB4DWithSign (-1) z =
      torusThickMap (torusThickInvPhi z) (torusThickInvTheta z)
        (rotAngle2D ((-1) * Real.pi * torusSwapChi (torusThickInvTheta z) (torusThickInvPhi z)) (torusThickInvV z)) := rfl
  rw [h1, torusSwapAB4DWithSign_apply hφ hθ (by rw [norm_rotAngle2D]; exact hz.2),
    ← rotAngle2D_add, torusSwapChi_symm]
  have h0 : (1 : ℝ) * Real.pi * torusSwapChi (torusThickInvTheta z) (torusThickInvPhi z) +
      (-1) * Real.pi * torusSwapChi (torusThickInvTheta z) (torusThickInvPhi z) = 0 := by ring
  rw [h0, rotAngle2D_zero]
  exact torusThickMap_rightInverse hz.1

private lemma contDiff_rotAngle2D_pair :
    ContDiff ℝ ∞ (fun p : ℝ × Euc2 => rotAngle2D p.1 p.2) := by
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1) :=
    ((Real.contDiff_cos.comp contDiff_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).sub
      ((Real.contDiff_sin.comp contDiff_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1) :=
    ((Real.contDiff_sin.comp contDiff_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).add
      ((Real.contDiff_cos.comp contDiff_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
  have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => ![Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1,
      Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1]) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact h0
    · exact h1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma contDiffOn_torusSwapWithFun (sgn : ℝ) (f : Euc2 × Euc2 → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (fun z => torusThickMap (torusThickInvPhi z) (torusThickInvTheta z)
      (rotAngle2D (sgn * Real.pi * f (torusThickInvTheta z, torusThickInvPhi z)) (torusThickInvV z)))
      torusThickOpenDom := by
  have hinv := contDiffOn_torusThickInv
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hang : ContDiffOn ℝ ∞ (fun z => sgn * Real.pi * f (torusThickInvTheta z, torusThickInvPhi z)) torusThickOpenDom :=
    contDiffOn_const.mul (hf.comp_contDiffOn (hθ.prodMk hφ))
  have hv_rot := contDiff_rotAngle2D_pair.comp_contDiffOn (hang.prodMk hv)
  have hv0 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) *
      (rotAngle2D (sgn * Real.pi * f (torusThickInvTheta z, torusThickInvPhi z)) (torusThickInvV z)) 0)
      torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv_rot))
  have hv1 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) *
      (rotAngle2D (sgn * Real.pi * f (torusThickInvTheta z, torusThickInvPhi z)) (torusThickInvV z)) 1)
      torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv_rot))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hv0.smul hφ).prodMk (hv1.smul hθ))

lemma contDiffOn_torusSwapAB4DWithSign (sgn : ℝ) :
    ContDiffOn ℝ ∞ (torusSwapAB4DWithSign sgn) torusSwapOpenDom :=
  (contDiffOn_torusSwapWithFun sgn (fun p => torusSwapChi p.1 p.2) contDiff_torusSwapChi).mono fun _ hz => hz.1

lemma torusSwapAB4D_bijective_fderiv {z : Euc4} (hz : z ∈ torusSwapOpenDom) :
    Function.Bijective (fderiv ℝ torusSwapAB4D z) := by
  have h1 : DifferentiableAt ℝ torusSwapAB4D z :=
    ((contDiffOn_torusSwapAB4DWithSign 1).contDiffAt (isOpen_torusSwapOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ torusSwapAB4DInv (torusSwapAB4D z) :=
    ((contDiffOn_torusSwapAB4DWithSign (-1)).contDiffAt
      (isOpen_torusSwapOpenDom.mem_nhds (torusSwapAB4DWithSign_mem_swapOpenDom 1 hz))).differentiableAt (by simp)
  have hev : (torusSwapAB4DInv ∘ torusSwapAB4D) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (isOpen_torusSwapOpenDom.mem_nhds hz) fun w hw => torusSwapAB4D_leftInv hw
  have hcomp : fderiv ℝ torusSwapAB4DInv (torusSwapAB4D z) ∘L fderiv ℝ torusSwapAB4D z =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ torusSwapAB4D z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma torusSwapAB4D_basisA (p : attachingRegion) :
    torusSwapAB4D (torusBasisAMap p) = torusBasisBMap p := by
  unfold torusSwapAB4D torusBasisAMap torusBasisBMap
  have hθ : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ < 3 / 2 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]; norm_num
  rw [torusSwapAB4DWithSign_apply hθ hφ hv]
  have hw0 : |(p.1.2 : Euc2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hφ0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) 0 ≤ -(1 / 2) := by
    rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8) ^ 2 := by
      rw [← sq_abs]
      have habs : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
      nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    linarith
  have hφ_ge : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    nlinarith [sq_nonneg ((rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) 1)]
  have hchi : torusSwapChi p.1.1.1 (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) = 1 :=
    torusSwapChi_eq_one (by nlinarith [sq_nonneg ‖(p.1.1 : Euc2) - torusBaseE0‖])
  rw [hchi, one_mul, mul_one, rotAngle2D_pi_apply]
  congr 1
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one]

lemma torusSwapAB4D_basisB (p : attachingRegion) :
    torusSwapAB4D (torusBasisBMap p) = torusBasisAMap p := by
  unfold torusSwapAB4D torusBasisBMap torusBasisAMap
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0‖ < 3 / 2 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]; norm_num
  rw [torusSwapAB4DWithSign_apply hθ hφ hv]
  have hw0 : |(p.1.2 : Euc2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hθ0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) 0 ≤ -(1 / 2) := by
    rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8) ^ 2 := by
      rw [← sq_abs]
      have habs : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
      nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    linarith
  have hθ_ge : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    nlinarith [sq_nonneg ((rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) 1)]
  have hchi : torusSwapChi (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) p.1.1.1 = 1 :=
    torusSwapChi_eq_one (by nlinarith [sq_nonneg ‖(p.1.1 : Euc2) - torusBaseE0‖])
  rw [hchi, one_mul, mul_one, rotAngle2D_pi_apply]
  congr 1
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one]

lemma torusSwapAB4D_seam {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1)
    (hb : ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 = 1 / 16) :
    torusSwapAB4D (torusThickMap θ φ v) = torusThickMap φ θ v := by
  unfold torusSwapAB4D
  rw [torusSwapAB4DWithSign_apply hθ hφ (lt_of_le_of_lt hv (by norm_num)),
    torusSwapChi_eq_zero (by linarith), mul_zero, rotAngle2D_zero]

lemma torusSwapAB4D_image_modelPuncturedTorus4D :
    torusSwapAB4D '' modelPuncturedTorus4D = modelPuncturedTorus4D := by
  ext y; constructor
  · rintro ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, -⟩, rfl⟩, rfl⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have hv := mem_closedBall_zero_iff.mp v.2
    have h1' : (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := h1
    unfold torusSwapAB4D
    rw [torusSwapAB4DWithSign_apply hθ hφ (lt_of_le_of_lt hv (by norm_num))]
    let v' : ClosedD2 := ⟨rotAngle2D (1 * Real.pi * torusSwapChi θ.1 φ.1) v.1,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D]; exact hv)⟩
    exact ⟨((φ, θ), v'), ⟨by change (1 / 16 : ℝ) ≤ ‖(φ : Euc2) - torusBaseE0‖ ^ 2 + ‖(θ : Euc2) - torusBaseE0‖ ^ 2; linarith, trivial⟩, rfl⟩
  · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, -⟩, rfl⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have hv := mem_closedBall_zero_iff.mp v.2
    have h1' : (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := h1
    let v' : ClosedD2 := ⟨rotAngle2D ((-1) * Real.pi * torusSwapChi θ.1 φ.1) v.1,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D]; exact hv)⟩
    refine ⟨torusThickMap φ.1 θ.1 v'.1, ⟨((φ, θ), v'), ⟨by change (1 / 16 : ℝ) ≤ ‖(φ : Euc2) - torusBaseE0‖ ^ 2 + ‖(θ : Euc2) - torusBaseE0‖ ^ 2; linarith, trivial⟩, rfl⟩, ?_⟩
    unfold torusSwapAB4D
    rw [torusSwapAB4DWithSign_apply hφ hθ (lt_of_le_of_lt (mem_closedBall_zero_iff.mp v'.2) (by norm_num)),
      torusSwapChi_symm]
    dsimp only [v']; rw [← rotAngle2D_add]
    have h0 : (1 : ℝ) * Real.pi * torusSwapChi θ.1 φ.1 + (-1) * Real.pi * torusSwapChi θ.1 φ.1 = 0 := by ring
    rw [h0, rotAngle2D_zero]

lemma torusSwapAB4D_image_modelPuncturedTorus4DInt :
    torusSwapAB4D '' modelPuncturedTorus4DInt = modelPuncturedTorus4DInt := by
  ext y; constructor
  · rintro ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, hv_op⟩, rfl⟩, rfl⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have hv_lt : ‖(v : Euc2)‖ < 1 := mem_ball_zero_iff.mp hv_op
    have h1' : (1 / 16 : ℝ) < ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := h1
    unfold torusSwapAB4D
    rw [torusSwapAB4DWithSign_apply hθ hφ (lt_trans hv_lt (by norm_num))]
    let v' : ClosedD2 := ⟨rotAngle2D (1 * Real.pi * torusSwapChi θ.1 φ.1) v.1,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D]; exact hv_lt.le)⟩
    refine ⟨((φ, θ), v'), ⟨by change (1 / 16 : ℝ) < ‖(φ : Euc2) - torusBaseE0‖ ^ 2 + ‖(θ : Euc2) - torusBaseE0‖ ^ 2; linarith, ?_⟩, rfl⟩
    change (v' : Euc2) ∈ OpenD2
    rw [OpenD2, mem_ball_zero_iff]; dsimp [v']; rw [norm_rotAngle2D]; exact hv_lt
  · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, hv_op⟩, rfl⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have hv_lt : ‖(v : Euc2)‖ < 1 := mem_ball_zero_iff.mp hv_op
    have h1' : (1 / 16 : ℝ) < ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := h1
    let v' : ClosedD2 := ⟨rotAngle2D ((-1) * Real.pi * torusSwapChi θ.1 φ.1) v.1,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D]; exact hv_lt.le)⟩
    refine ⟨torusThickMap φ.1 θ.1 v'.1, ⟨((φ, θ), v'), ⟨by change (1 / 16 : ℝ) < ‖(φ : Euc2) - torusBaseE0‖ ^ 2 + ‖(θ : Euc2) - torusBaseE0‖ ^ 2; linarith, ?_⟩, rfl⟩, ?_⟩
    · change (v' : Euc2) ∈ OpenD2
      rw [OpenD2, mem_ball_zero_iff]; dsimp [v']; rw [norm_rotAngle2D]; exact hv_lt
    · unfold torusSwapAB4D
      rw [torusSwapAB4DWithSign_apply hφ hθ (lt_of_le_of_lt (mem_closedBall_zero_iff.mp v'.2) (by norm_num)),
        torusSwapChi_symm]
      dsimp only [v']; rw [← rotAngle2D_add]
      have h0 : (1 : ℝ) * Real.pi * torusSwapChi θ.1 φ.1 + (-1) * Real.pi * torusSwapChi θ.1 φ.1 = 0 := by ring
      rw [h0, rotAngle2D_zero]

lemma torusSwapAB4D_image_modelPuncturedTorusCore :
    torusSwapAB4D '' modelPuncturedTorusCore = modelPuncturedTorusCore := by
  ext y; constructor
  · rintro ⟨_, ⟨⟨θ, φ⟩, h1, rfl⟩, rfl⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have h1' : (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := h1
    unfold torusSwapAB4D
    rw [torusSwapAB4DWithSign_apply hθ hφ (by simp)]
    have hrot0 : rotAngle2D (1 * Real.pi * torusSwapChi θ.1 φ.1) 0 = 0 := by
      ext i; fin_cases i <;> simp [rotAngle2D]
    rw [hrot0]
    exact ⟨(φ, θ), by change (1 / 16 : ℝ) ≤ ‖(φ : Euc2) - torusBaseE0‖ ^ 2 + ‖(θ : Euc2) - torusBaseE0‖ ^ 2; linarith, rfl⟩
  · rintro ⟨⟨θ, φ⟩, h1, rfl⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have h1' : (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := h1
    refine ⟨torusThickMap φ.1 θ.1 0, ⟨(φ, θ), by change (1 / 16 : ℝ) ≤ ‖(φ : Euc2) - torusBaseE0‖ ^ 2 + ‖(θ : Euc2) - torusBaseE0‖ ^ 2; linarith, rfl⟩, ?_⟩
    unfold torusSwapAB4D
    rw [torusSwapAB4DWithSign_apply hφ hθ (by simp)]
    have hrot0 : rotAngle2D (1 * Real.pi * torusSwapChi φ.1 θ.1) 0 = 0 := by
      ext i; fin_cases i <;> simp [rotAngle2D]
    rw [hrot0]

/-- Coordinate-swapping homeomorphism `torusPuncturedBdry ≃ₜ torusPuncturedBdry`, `(θ, φ) ↦ (φ, θ)`. -/
def torusPuncturedBdrySwap : torusPuncturedBdry ≃ₜ torusPuncturedBdry where
  toFun := fun q => ⟨(q.1.2, q.1.1), by
    have hq : ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := q.2
    change ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16; linarith⟩
  invFun := fun q => ⟨(q.1.2, q.1.1), by
    have hq : ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := q.2
    change ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16; linarith⟩
  left_inv := fun q => by cases q; rfl
  right_inv := fun q => by cases q; rfl
  continuous_toFun := ((continuous_snd.comp continuous_subtype_val).prodMk
    (continuous_fst.comp continuous_subtype_val)).subtype_mk fun q => by
      have hq : ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := q.2
      change ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16; linarith
  continuous_invFun := ((continuous_snd.comp continuous_subtype_val).prodMk
    (continuous_fst.comp continuous_subtype_val)).subtype_mk fun q => by
      have hq : ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := q.2
      change ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16; linarith

/-- **Basis-Swapped `SmoothModelSurfaceStage4D` (`SmoothModelSurfaceStage4D.swapBasis`)**:
Swaps `basisA ↔ basisB` while fixing `baseMap`, `thickening`, `intSet`, and `coreSurface` identically! -/
def SmoothModelSurfaceStage4D.swapBasis
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b) :
    SmoothModelSurfaceStage4D b where
  toThickened := S.toThickened.swapBasis
  genus_pos := S.genus_pos
  baseMap := S.baseMap
  baseOpenDom := S.baseOpenDom
  isOpen_baseOpenDom := S.isOpen_baseOpenDom
  contMDiffOn_baseMap := S.contMDiffOn_baseMap
  bij_fderiv_baseMap := S.bij_fderiv_baseMap
  base_subset_dom := S.base_subset_dom
  injOn_base := S.injOn_base
  agrees_b := S.agrees_b
  torusMap := fun j => S.torusMap j ∘ torusSwapAB4D
  torusOpenDom := fun j => torusSwapOpenDom ∩ torusSwapAB4D ⁻¹' (S.torusOpenDom j)
  isOpen_torusOpenDom := fun j =>
    (contDiffOn_torusSwapAB4DWithSign 1).continuousOn.isOpen_inter_preimage
      isOpen_torusSwapOpenDom (S.isOpen_torusOpenDom j)
  contMDiffOn_torusMap := fun j =>
    (S.contMDiffOn_torusMap j).comp
      (((contDiffOn_torusSwapAB4DWithSign 1).contMDiffOn).mono inter_subset_left) inter_subset_right
  bij_fderiv_torusMap := fun j x hx => by
    have h1 : DifferentiableAt ℝ torusSwapAB4D x :=
      ((contDiffOn_torusSwapAB4DWithSign 1).contDiffAt (isOpen_torusSwapOpenDom.mem_nhds hx.1)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (torusSwapAB4D x)) ∘ S.torusMap j) (torusSwapAB4D x) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hx.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S.torusMap j (torusSwapAB4D x)))
          (S.torusMap j (torusSwapAB4D x)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact ((hch.comp (torusSwapAB4D x) hcd).contDiffAt).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.torusMap j (torusSwapAB4D x)) ∘ S.torusMap j) ∘ torusSwapAB4D) x)
    rw [fderiv_comp x h2 h1]
    exact (S.bij_fderiv_torusMap j (torusSwapAB4D x) hx.2).comp (torusSwapAB4D_bijective_fderiv hx.1)
  torus_subset_dom := fun j z hz =>
    ⟨modelPuncturedTorus4D_subset_torusSwapOpenDom hz,
      S.torus_subset_dom j (torusSwapAB4D_image_modelPuncturedTorus4D ▸ ⟨z, hz, rfl⟩)⟩
  injOn_torus := fun j z₁ hz₁ z₂ hz₂ hEq => by
    have ht₁ : torusSwapAB4D z₁ ∈ modelPuncturedTorus4D :=
      torusSwapAB4D_image_modelPuncturedTorus4D ▸ ⟨z₁, hz₁, rfl⟩
    have ht₂ : torusSwapAB4D z₂ ∈ modelPuncturedTorus4D :=
      torusSwapAB4D_image_modelPuncturedTorus4D ▸ ⟨z₂, hz₂, rfl⟩
    have h1 := S.injOn_torus j ht₁ ht₂ hEq
    have h2 := congrArg torusSwapAB4DInv h1
    rwa [torusSwapAB4D_leftInv (modelPuncturedTorus4D_subset_torusSwapOpenDom hz₁),
      torusSwapAB4D_leftInv (modelPuncturedTorus4D_subset_torusSwapOpenDom hz₂)] at h2
  torus_pw_disjoint := fun j₁ j₂ hne => by
    change Disjoint ((S.torusMap j₁ ∘ torusSwapAB4D) '' modelPuncturedTorus4D)
      ((S.torusMap j₂ ∘ torusSwapAB4D) '' modelPuncturedTorus4D)
    rw [Set.image_comp, Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact S.torus_pw_disjoint hne
  seamParam := fun j => (S.seamParam j).trans torusPuncturedBdrySwap
  seam_glue := fun j p => by
    dsimp only [Function.comp_apply, Homeomorph.trans_apply, torusPuncturedBdrySwap]
    change S.baseMap (handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p)) = _
    rw [S.seam_glue j p]
    congr 1
    let q := S.seamParam j ⟨p.1.1.1, p.2⟩
    have hθ : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.1.2
    have hφ : ‖(q.1.2 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2.2
    have hv : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hq : ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := q.2
    have hsw : ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := by
      linarith only [hq]
    exact (torusSwapAB4D_seam hφ hθ hv hsw).symm
  base_inter_torus := fun j => by
    rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact S.base_inter_torus j
  thickening_eq := by
    change S.toThickened.thickening = _ ∪ ⋃ j, (S.torusMap j ∘ torusSwapAB4D) '' modelPuncturedTorus4D
    simp_rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact S.thickening_eq
  intSet_eq := by
    change S.toThickened.intSet = _ ∪ (⋃ j, (S.torusMap j ∘ torusSwapAB4D) '' modelPuncturedTorus4DInt) ∪ _
    simp_rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4DInt]
    exact S.intSet_eq
  coreSurface_eq := by
    change S.toThickened.coreSurface = _ ∪ ⋃ j, (S.torusMap j ∘ torusSwapAB4D) '' modelPuncturedTorusCore
    simp_rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorusCore]
    exact S.coreSurface_eq
  basisA_subset_bdry := fun j => by
    change Set.range (S.toThickened.basisB j).map ⊆ (S.torusMap j ∘ torusSwapAB4D) '' modelPuncturedTorus4D \ S.toThickened.intSet
    rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact S.basisB_subset_bdry j
  basisB_subset_bdry := fun j => by
    change Set.range (S.toThickened.basisA j).map ⊆ (S.torusMap j ∘ torusSwapAB4D) '' modelPuncturedTorus4D \ S.toThickened.intSet
    rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact S.basisA_subset_bdry j
  basisA_eq := fun j p => by
    change (S.toThickened.basisB j).map p = S.torusMap j (torusSwapAB4D (torusBasisAMap p))
    rw [torusSwapAB4D_basisA, S.basisB_eq j p]
  basisB_eq := fun j p => by
    change (S.toThickened.basisA j).map p = S.torusMap j (torusSwapAB4D (torusBasisBMap p))
    rw [torusSwapAB4D_basisB, S.basisA_eq j p]

/-- **Side-Swap on `SmoothModelAsymGrope4D` (`SmoothModelAsymGrope4D.swap`)**:
Swaps the `(+)`-side (height `a`) and `(-)`-side (height `b'`) while fixing `bodyCarrier` and
`stage.toThickened.intSet` identically! -/
def SmoothModelAsymGrope4D.swap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (G : SmoothModelAsymGrope4D b a b') : SmoothModelAsymGrope4D b b' a where
  stage := G.stage.swapBasis
  childA := G.childB
  childB := G.childA
  childA_inter_stage := G.childB_inter_stage
  childB_inter_stage := G.childA_inter_stage
  child_body_pw := fun x y hne => by
    rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂
    · exact @G.child_body_pw (Sum.inr j₁) (Sum.inr j₂) (fun h => hne (by cases h; rfl))
    · exact @G.child_body_pw (Sum.inr j₁) (Sum.inl j₂) (by simp)
    · exact @G.child_body_pw (Sum.inl j₁) (Sum.inr j₂) (by simp)
    · exact @G.child_body_pw (Sum.inl j₁) (Sum.inl j₂) (fun h => hne (by cases h; rfl))
  child_openCaps_disj_body := fun x => by
    have hsub : G.stage.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j)) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ⊆
        G.stage.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j)) := by
      rintro y ((hy | hy) | hy)
      · exact Or.inl (Or.inl hy)
      · exact Or.inr hy
      · exact Or.inl (Or.inr hy)
    rcases x with j | j
    · exact (G.child_openCaps_disj_body (Sum.inr j)).mono_right hsub
    · exact (G.child_openCaps_disj_body (Sum.inl j)).mono_right hsub

lemma SmoothModelAsymGrope4D.swap_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (G : SmoothModelAsymGrope4D b a b') :
    G.swap.bodyCarrier = G.bodyCarrier := by
  unfold SmoothModelAsymGrope4D.bodyCarrier SmoothModelAsymGrope4D.swap
  ext p; simp only [mem_union]; tauto

lemma SmoothModelAsymGrope4D.swap_capsA
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (G : SmoothModelAsymGrope4D b a b') :
    G.swap.capsACarrier = G.capsBCarrier := rfl

lemma SmoothModelAsymGrope4D.swap_capsB
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (G : SmoothModelAsymGrope4D b a b') :
    G.swap.capsBCarrier = G.capsACarrier := rfl

/-- Antipodal rotation `u ↦ -u` as a `DiscAuto2D`. -/
def DiscAuto2D.neg : DiscAuto2D where
  toFun := fun u => -u
  invFun := fun u => -u
  contDiffOn_toFun := contDiff_neg.contDiffOn
  contDiffOn_invFun := contDiff_neg.contDiffOn
  left_inv := fun _ _ => neg_neg _
  right_inv := fun _ _ => neg_neg _
  norm_le_one_iff := fun _ _ => by rw [norm_neg]
  norm_lt_one_iff := fun _ _ => by rw [norm_neg]
  inv_norm_le_one := fun _ hz => by rwa [norm_neg]
  preimage_ball := fun {c} {r} hr0 hcr =>
    ⟨-c, r, hr0, by rw [norm_neg]; linarith, fun u _ => by
      have h : ‖-u - c‖ = ‖u - -c‖ := by rw [← norm_neg (-u - c)]; congr 1; abel
      rw [h]; exact ⟨Iff.rfl, Iff.rfl⟩⟩

/-- Reflection/identity `conjEps2D ε` (`ε = ±1`) as a `DiscAuto2D`. -/
def DiscAuto2D.conjEps {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : DiscAuto2D where
  toFun := conjEps2D ε
  invFun := conjEps2D ε
  contDiffOn_toFun := by
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)).contDiffOn
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  contDiffOn_invFun := by
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)).contDiffOn
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  left_inv := fun u _ => by
    ext i; fin_cases i
    · simp [conjEps2D, Matrix.cons_val_zero]
    · change ε * (ε * u 1) = u 1; rcases hε with rfl | rfl <;> ring
  right_inv := fun u _ => by
    ext i; fin_cases i
    · simp [conjEps2D, Matrix.cons_val_zero]
    · change ε * (ε * u 1) = u 1; rcases hε with rfl | rfl <;> ring
  norm_le_one_iff := fun u _ => by rw [norm_conjEps2D hε]
  norm_lt_one_iff := fun u _ => by rw [norm_conjEps2D hε]
  inv_norm_le_one := fun z hz => by rwa [norm_conjEps2D hε]
  preimage_ball := fun {c} {r} hr0 hcr =>
    ⟨conjEps2D ε c, r, hr0, by rw [norm_conjEps2D hε]; linarith, fun u _ => by
      have h : ‖conjEps2D ε u - c‖ = ‖u - conjEps2D ε c‖ := by
        rw [← norm_conjEps2D hε (u - conjEps2D ε c)]
        congr 1; ext i; fin_cases i
        · simp [conjEps2D, Matrix.cons_val_zero]
        · change conjEps2D ε u 1 - c 1 = ε * (u 1 - ε * c 1)
          change ε * u 1 - c 1 = ε * (u 1 - ε * c 1)
          rcases hε with rfl | rfl <;> ring
      rw [h]; exact ⟨Iff.rfl, Iff.rfl⟩⟩

end BasisSwapAndDiscAutos

/-! ## Part 2 — Smooth Quarter-Circle Frenet Bend (`qbAngle`, `qbX`, `qbY`, `qbFrenet`) -/

section QuarterCircleFrenetBend

/-- Smooth monotone bend angle `qbAngle t ∈ [0, π/2]`, equal to `0` for `t ≤ 1/4`, `π/2` for
`t ≥ 3/4`, and satisfying `qbAngle (1 - t) = π/2 - qbAngle t` identically! -/
def qbAngle (t : ℝ) : ℝ :=
  (Real.pi / 2) * symSmoothTransition (2 * (t - 1 / 4))

lemma contDiff_qbAngle : ContDiff ℝ ∞ qbAngle :=
  contDiff_const.mul (contDiff_symSmoothTransition.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

lemma qbAngle_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : qbAngle t = 0 := by
  unfold qbAngle; rw [symSmoothTransition_zero_of_nonpos (by linarith), mul_zero]

lemma qbAngle_eq_pi_div_two {t : ℝ} (ht : 3 / 4 ≤ t) : qbAngle t = Real.pi / 2 := by
  unfold qbAngle; rw [symSmoothTransition_one_of_one_le (by linarith), mul_one]

lemma qbAngle_symm (t : ℝ) : qbAngle (1 - t) = Real.pi / 2 - qbAngle t := by
  unfold qbAngle
  rw [show 2 * (1 - t - 1 / 4) = 1 - 2 * (t - 1 / 4) by ring, symSmoothTransition_symm]; ring

lemma qbAngle_bounds (t : ℝ) : 0 ≤ qbAngle t ∧ qbAngle t ≤ Real.pi / 2 := by
  unfold qbAngle
  have hb := symSmoothTransition_bounds (2 * (t - 1 / 4))
  exact ⟨mul_nonneg (by positivity) hb.1, by nlinarith [Real.pi_pos, hb.2]⟩

lemma qbAngle_mono : Monotone qbAngle := fun _ _ h =>
  mul_le_mul_of_nonneg_left (symSmoothTransition_mono (by linarith)) (by positivity)

lemma deriv_qbAngle_bound : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv qbAngle t| ≤ M := by
  have hcd := contDiff_qbAngle
  have hcont : Continuous (deriv qbAngle) := hcd.continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hB t ht).trans (le_max_right _ _)
  · have h0 : deriv qbAngle t = 0 := by
      rcases lt_or_ge t 0 with hlt | hge
      · have hev : qbAngle =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds (by linarith : t < 1 / 4)) fun s hs => qbAngle_eq_zero hs.le
        rw [hev.deriv_eq, deriv_const]
      · have hgt : 1 < t := by by_contra hle; push Not at hle; exact ht ⟨hge, hle⟩
        have hev : qbAngle =ᶠ[𝓝 t] fun _ => Real.pi / 2 :=
          Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : 3 / 4 < t)) fun s hs => qbAngle_eq_pi_div_two hs.le
        rw [hev.deriv_eq, deriv_const]
    rw [h0, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)

/-- Horizontal coordinate `qbX t = ∫₀ᵗ cos(qbAngle s) ds` of the smooth unit-speed 90° bend. -/
def qbX (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.cos (qbAngle s)

/-- Vertical coordinate `qbY t = ∫₀ᵗ sin(qbAngle s) ds` of the smooth unit-speed 90° bend. -/
def qbY (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.sin (qbAngle s)

lemma hasDerivAt_qbX (t : ℝ) : HasDerivAt qbX (Real.cos (qbAngle t)) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((Real.continuous_cos.comp contDiff_qbAngle.continuous).intervalIntegrable _ _)
    ((Real.continuous_cos.comp contDiff_qbAngle.continuous).stronglyMeasurableAtFilter _ _)
    (Real.continuous_cos.comp contDiff_qbAngle.continuous).continuousAt

lemma hasDerivAt_qbY (t : ℝ) : HasDerivAt qbY (Real.sin (qbAngle t)) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((Real.continuous_sin.comp contDiff_qbAngle.continuous).intervalIntegrable _ _)
    ((Real.continuous_sin.comp contDiff_qbAngle.continuous).stronglyMeasurableAtFilter _ _)
    (Real.continuous_sin.comp contDiff_qbAngle.continuous).continuousAt

lemma contDiff_qbX : ContDiff ℝ ∞ qbX := by
  have hderiv : deriv qbX = fun t => Real.cos (qbAngle t) := funext fun t => (hasDerivAt_qbX t).deriv
  have hdiff : Differentiable ℝ qbX := fun t => (hasDerivAt_qbX t).differentiableAt
  rw [contDiff_infty]
  intro n
  cases n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    exact ⟨hdiff, by simp, hderiv ▸ (Real.contDiff_cos.comp contDiff_qbAngle).of_le (by simp)⟩

lemma contDiff_qbY : ContDiff ℝ ∞ qbY := by
  have hderiv : deriv qbY = fun t => Real.sin (qbAngle t) := funext fun t => (hasDerivAt_qbY t).deriv
  have hdiff : Differentiable ℝ qbY := fun t => (hasDerivAt_qbY t).differentiableAt
  rw [contDiff_infty]
  intro n
  cases n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    exact ⟨hdiff, by simp, hderiv ▸ (Real.contDiff_sin.comp contDiff_qbAngle).of_le (by simp)⟩

lemma qbX_zero : qbX 0 = 0 := by unfold qbX; simp
lemma qbY_zero : qbY 0 = 0 := by unfold qbY; simp

lemma qbX_eq_id_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : qbX t = t := by
  unfold qbX
  have hEq : Set.EqOn (fun s => Real.cos (qbAngle s)) (fun _ => (1 : ℝ)) (Set.uIcc 0 t) := fun s hs => by
    have hs14 : s ≤ 1 / 4 := (Set.mem_uIcc.mp hs).elim (fun h => h.2.trans ht) (fun h => h.2.trans (by norm_num))
    dsimp only; rw [qbAngle_eq_zero hs14, Real.cos_zero]
  rw [intervalIntegral.integral_congr hEq]; simp

lemma qbY_eq_zero_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : qbY t = 0 := by
  unfold qbY
  have hEq : Set.EqOn (fun s => Real.sin (qbAngle s)) (fun _ => (0 : ℝ)) (Set.uIcc 0 t) := fun s hs => by
    have hs14 : s ≤ 1 / 4 := (Set.mem_uIcc.mp hs).elim (fun h => h.2.trans ht) (fun h => h.2.trans (by norm_num))
    dsimp only; rw [qbAngle_eq_zero hs14, Real.sin_zero]
  rw [intervalIntegral.integral_congr hEq]; simp

lemma qbX_eq_const_of_ge_three_quarters {t : ℝ} (ht : 3 / 4 ≤ t) : qbX t = qbX 1 := by
  have hcont : Continuous (fun s => Real.cos (qbAngle s)) := Real.continuous_cos.comp contDiff_qbAngle.continuous
  have hdiff : qbX t - qbX 1 = ∫ s in (1 : ℝ)..t, Real.cos (qbAngle s) := by
    unfold qbX
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 t)]
    ring
  have hEq : Set.EqOn (fun s => Real.cos (qbAngle s)) (fun _ => (0 : ℝ)) (Set.uIcc 1 t) := fun s hs => by
    have hs34 : 3 / 4 ≤ s := (Set.mem_uIcc.mp hs).elim (fun h => (by norm_num : (3 / 4 : ℝ) ≤ 1).trans h.1)
      (fun h => ht.trans h.1)
    dsimp only; rw [qbAngle_eq_pi_div_two hs34, Real.cos_pi_div_two]
  rw [intervalIntegral.integral_congr hEq] at hdiff
  simp at hdiff; linarith

lemma qbY_eq_linear_of_ge_three_quarters {t : ℝ} (ht : 3 / 4 ≤ t) : qbY t = qbY 1 + (t - 1) := by
  have hcont : Continuous (fun s => Real.sin (qbAngle s)) := Real.continuous_sin.comp contDiff_qbAngle.continuous
  have hdiff : qbY t - qbY 1 = ∫ s in (1 : ℝ)..t, Real.sin (qbAngle s) := by
    unfold qbY
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 t)]
    ring
  have hEq : Set.EqOn (fun s => Real.sin (qbAngle s)) (fun _ => (1 : ℝ)) (Set.uIcc 1 t) := fun s hs => by
    have hs34 : 3 / 4 ≤ s := (Set.mem_uIcc.mp hs).elim (fun h => (by norm_num : (3 / 4 : ℝ) ≤ 1).trans h.1)
      (fun h => ht.trans h.1)
    dsimp only; rw [qbAngle_eq_pi_div_two hs34, Real.sin_pi_div_two]
  rw [intervalIntegral.integral_congr hEq] at hdiff
  simp at hdiff; linarith

lemma qbX_one_eq_qbY_one : qbX 1 = qbY 1 := by
  unfold qbX qbY
  have hcomp := intervalIntegral.integral_comp_sub_left (fun s => Real.cos (qbAngle s)) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [qbAngle_symm s, Real.cos_pi_div_two_sub]

lemma qbY_one_bounds : 1 / 4 ≤ qbY 1 ∧ qbY 1 ≤ 1 := by
  have hcont : Continuous (fun s => Real.sin (qbAngle s)) := Real.continuous_sin.comp contDiff_qbAngle.continuous
  have hge : 1 / 4 ≤ qbY 1 := by
    unfold qbY
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (3 / 4))
      (hcont.intervalIntegrable (3 / 4) 1)]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..(3 / 4), Real.sin (qbAngle s) :=
      intervalIntegral.integral_nonneg (by norm_num) fun s _ =>
        Real.sin_nonneg_of_nonneg_of_le_pi (qbAngle_bounds s).1 (by linarith [(qbAngle_bounds s).2, Real.pi_pos])
    have h2 : ∫ s in (3 / 4 : ℝ)..1, Real.sin (qbAngle s) = 1 / 4 := by
      have hEq : Set.EqOn (fun s => Real.sin (qbAngle s)) (fun _ => (1 : ℝ)) (Set.uIcc (3 / 4) 1) := fun s hs => by
        rw [Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1)] at hs
        dsimp only; rw [qbAngle_eq_pi_div_two hs.1, Real.sin_pi_div_two]
      rw [intervalIntegral.integral_congr hEq]; norm_num
    linarith
  have hle : qbY 1 ≤ 1 := by
    unfold qbY
    have h1 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hcont.intervalIntegrable 0 1) (intervalIntegrable_const (μ := MeasureTheory.volume))
      (fun s _ => Real.sin_le_one _)
    simpa using h1
  exact ⟨hge, hle⟩

lemma qbX_mono : Monotone qbX := fun t₁ t₂ h => by
  have hcont : Continuous (fun s => Real.cos (qbAngle s)) := Real.continuous_cos.comp contDiff_qbAngle.continuous
  have hdiff : qbX t₂ - qbX t₁ = ∫ s in t₁..t₂, Real.cos (qbAngle s) := by
    unfold qbX
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 t₁)
      (hcont.intervalIntegrable t₁ t₂)]
    ring
  have hnn : 0 ≤ ∫ s in t₁..t₂, Real.cos (qbAngle s) :=
    intervalIntegral.integral_nonneg h fun s _ =>
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(qbAngle_bounds s).1, Real.pi_pos], (qbAngle_bounds s).2⟩
  linarith

lemma qbY_mono : Monotone qbY := fun t₁ t₂ h => by
  have hcont : Continuous (fun s => Real.sin (qbAngle s)) := Real.continuous_sin.comp contDiff_qbAngle.continuous
  have hdiff : qbY t₂ - qbY t₁ = ∫ s in t₁..t₂, Real.sin (qbAngle s) := by
    unfold qbY
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 t₁)
      (hcont.intervalIntegrable t₁ t₂)]
    ring
  have hnn : 0 ≤ ∫ s in t₁..t₂, Real.sin (qbAngle s) :=
    intervalIntegral.integral_nonneg h fun s _ =>
      Real.sin_nonneg_of_nonneg_of_le_pi (qbAngle_bounds s).1 (by linarith [(qbAngle_bounds s).2, Real.pi_pos])
  linarith

/-- Frenet tubular coordinates `(t, w) ↦ (qbX t - w sin(qbAngle t), qbY t + w cos(qbAngle t))`
for the smooth 90° bend. -/
def qbFrenet (t w : ℝ) : ℝ × ℝ :=
  (qbX t - w * Real.sin (qbAngle t), qbY t + w * Real.cos (qbAngle t))

lemma contDiff_qbFrenet : ContDiff ℝ ∞ (fun p : ℝ × ℝ => qbFrenet p.1 p.2) :=
  ((contDiff_qbX.comp contDiff_fst).sub (contDiff_snd.mul (Real.contDiff_sin.comp (contDiff_qbAngle.comp contDiff_fst)))).prodMk
    ((contDiff_qbY.comp contDiff_fst).add (contDiff_snd.mul (Real.contDiff_cos.comp (contDiff_qbAngle.comp contDiff_fst))))

/-- Uniform curvature-safe half-width `qbMaxWidth ∈ (0, 1/8]` for `qbFrenet`. -/
def qbMaxWidth : ℝ := min (1 / 8) (1 / (4 * deriv_qbAngle_bound.choose))

lemma qbMaxWidth_pos : 0 < qbMaxWidth :=
  lt_min (by norm_num) (div_pos zero_lt_one (mul_pos (by norm_num) deriv_qbAngle_bound.choose_spec.1))

lemma qbMaxWidth_le : qbMaxWidth ≤ 1 / 8 := min_le_left _ _

lemma qbMaxWidth_curv {t w : ℝ} (hw : |w| ≤ qbMaxWidth) :
    |w * deriv qbAngle t| ≤ 1 / 4 := by
  let M := deriv_qbAngle_bound.choose
  have hM0 : 0 < M := deriv_qbAngle_bound.choose_spec.1
  have hd : |deriv qbAngle t| ≤ M := deriv_qbAngle_bound.choose_spec.2 t
  have hw' : |w| ≤ 1 / (4 * M) := hw.trans (min_le_right _ _)
  rw [abs_mul]
  calc |w| * |deriv qbAngle t| ≤ (1 / (4 * M)) * M := mul_le_mul hw' hd (abs_nonneg _) (by positivity)
    _ = 1 / 4 := by field_simp [hM0.ne']

/-- **Global Injectivity of `qbFrenet` on `ℝ × [-qbMaxWidth, qbMaxWidth]`**:
Clean 15-line proof via the chordal projection `u = (cos α₁ + cos α₂, sin α₁ + sin α₂)`. -/
theorem qbFrenet_injOn :
    Set.InjOn (fun p : ℝ × ℝ => qbFrenet p.1 p.2) {p : ℝ × ℝ | |p.2| ≤ qbMaxWidth} := by
  rintro ⟨t₁, w₁⟩ hw₁ ⟨t₂, w₂⟩ hw₂ hEq
  wlog hle : t₁ ≤ t₂ generalizing t₁ w₁ t₂ w₂
  · exact (this t₂ w₂ hw₂ t₁ w₁ hw₁ hEq.symm (le_of_not_ge hle)).symm
  have hxEq : qbX t₂ - qbX t₁ = w₂ * Real.sin (qbAngle t₂) - w₁ * Real.sin (qbAngle t₁) := by
    have h1 := (Prod.mk.inj hEq).1; dsimp [qbFrenet] at h1; linarith
  have hyEq : qbY t₂ - qbY t₁ = -(w₂ * Real.cos (qbAngle t₂) - w₁ * Real.cos (qbAngle t₁)) := by
    have h2 := (Prod.mk.inj hEq).2; dsimp [qbFrenet] at h2; linarith
  let α₁ := qbAngle t₁
  let α₂ := qbAngle t₂
  let u₀ := Real.cos α₁ + Real.cos α₂
  let u₁ := Real.sin α₁ + Real.sin α₂
  have hα_le : α₁ ≤ α₂ := qbAngle_mono hle
  have hα1_b := qbAngle_bounds t₁
  have hα2_b := qbAngle_bounds t₂
  -- Projection of curve displacement `(qbX t₂ - qbX t₁, qbY t₂ - qbY t₁)` onto `(u₀, u₁)` is `≥ t₂ - t₁`!
  have hcurve_proj : t₂ - t₁ ≤ u₀ * (qbX t₂ - qbX t₁) + u₁ * (qbY t₂ - qbY t₁) := by
    have hcontC : Continuous (fun s => Real.cos (qbAngle s)) := Real.continuous_cos.comp contDiff_qbAngle.continuous
    have hcontS : Continuous (fun s => Real.sin (qbAngle s)) := Real.continuous_sin.comp contDiff_qbAngle.continuous
    have hX : qbX t₂ - qbX t₁ = ∫ s in t₁..t₂, Real.cos (qbAngle s) := by
      unfold qbX
      rw [← intervalIntegral.integral_add_adjacent_intervals (hcontC.intervalIntegrable 0 t₁)
        (hcontC.intervalIntegrable t₁ t₂)]; ring
    have hY : qbY t₂ - qbY t₁ = ∫ s in t₁..t₂, Real.sin (qbAngle s) := by
      unfold qbY
      rw [← intervalIntegral.integral_add_adjacent_intervals (hcontS.intervalIntegrable 0 t₁)
        (hcontS.intervalIntegrable t₁ t₂)]; ring
    rw [hX, hY, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hcontC.intervalIntegrable t₁ t₂).const_mul u₀)
        ((hcontS.intervalIntegrable t₁ t₂).const_mul u₁)]
    have h1 : t₂ - t₁ = ∫ _ in t₁..t₂, (1 : ℝ) := by simp
    rw [h1]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (((hcontC.intervalIntegrable t₁ t₂).const_mul u₀).add ((hcontS.intervalIntegrable t₁ t₂).const_mul u₁))
      fun s hs => ?_
    have htrig : u₀ * Real.cos (qbAngle s) + u₁ * Real.sin (qbAngle s) =
        Real.cos (qbAngle s - α₁) + Real.cos (α₂ - qbAngle s) := by
      dsimp only [u₀, u₁]; rw [Real.cos_sub, Real.cos_sub]; ring
    rw [htrig]
    -- `a = qbAngle s - α₁ ≥ 0`, `b = α₂ - qbAngle s ≥ 0`, `a + b = α₂ - α₁ ≤ π/2` ⇒ `cos a + cos b ≥ 1`!
    have ha0 : 0 ≤ qbAngle s - α₁ := sub_nonneg.mpr (qbAngle_mono hs.1)
    have hb0 : 0 ≤ α₂ - qbAngle s := sub_nonneg.mpr (qbAngle_mono hs.2)
    have hab : (qbAngle s - α₁) + (α₂ - qbAngle s) ≤ Real.pi / 2 := by linarith only [hα1_b.1, hα2_b.2]
    have hsum : Real.cos (qbAngle s - α₁) + Real.cos (α₂ - qbAngle s) =
        2 * Real.cos (((qbAngle s - α₁) + (α₂ - qbAngle s)) / 2) *
          Real.cos (((qbAngle s - α₁) - (α₂ - qbAngle s)) / 2) := Real.cos_add_cos _ _
    rw [hsum]
    have hhalf1 : Real.cos (Real.pi / 4) ≤ Real.cos (((qbAngle s - α₁) + (α₂ - qbAngle s)) / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith only [ha0, hb0], by linarith only [hab, Real.pi_pos]⟩
        ⟨by positivity, by linarith only [Real.pi_pos]⟩ (by linarith only [hab])
    have hhalf2 : Real.cos (Real.pi / 4) ≤ Real.cos (((qbAngle s - α₁) - (α₂ - qbAngle s)) / 2) := by
      rw [← Real.cos_abs (((qbAngle s - α₁) - (α₂ - qbAngle s)) / 2)]
      have habs : |((qbAngle s - α₁) - (α₂ - qbAngle s)) / 2| ≤ Real.pi / 4 :=
        abs_le.mpr ⟨by linarith only [ha0, hb0, hab], by linarith only [ha0, hb0, hab]⟩
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith only [Real.pi_pos])⟩
        ⟨by positivity, by linarith only [Real.pi_pos]⟩ habs
    have hc4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hsq2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    have hpos4 : 0 ≤ Real.cos (Real.pi / 4) := by rw [hc4]; positivity
    have hmul := mul_le_mul hhalf1 hhalf2 hpos4 (hpos4.trans hhalf1)
    rw [hc4, hsq2] at hmul; linarith
  -- Projection of normal-offset difference onto `(u₀, u₁)` is `= (w₁ + w₂) * sin(α₂ - α₁)`!
  have hnorm_proj : u₀ * (qbX t₂ - qbX t₁) + u₁ * (qbY t₂ - qbY t₁) =
      (w₁ + w₂) * Real.sin (α₂ - α₁) := by
    rw [hxEq, hyEq]; dsimp only [u₀, u₁, α₁, α₂]; rw [Real.sin_sub]; ring
  have hα_lip : α₂ - α₁ ≤ deriv_qbAngle_bound.choose * (t₂ - t₁) := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := qbAngle) (s := Set.univ)
      (C := deriv_qbAngle_bound.choose)
      (fun x _ => (contDiff_qbAngle.differentiable (by simp) x))
      (fun x _ => Real.norm_eq_abs _ ▸ deriv_qbAngle_bound.choose_spec.2 x)
      convex_univ (mem_univ t₁) (mem_univ t₂)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hα_le),
      abs_of_nonneg (sub_nonneg.mpr hle)] at hmv
    exact hmv
  have hsin_le : |Real.sin (α₂ - α₁)| ≤ deriv_qbAngle_bound.choose * (t₂ - t₁) :=
    (Real.abs_sin_le_abs).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hα_le)]; exact hα_lip)
  have hw_sum : |w₁ + w₂| ≤ 2 * qbMaxWidth := by
    have hw₁' : |w₁| ≤ qbMaxWidth := hw₁
    have hw₂' : |w₂| ≤ qbMaxWidth := hw₂
    linarith [abs_add_le w₁ w₂]
  have hproj_le : u₀ * (qbX t₂ - qbX t₁) + u₁ * (qbY t₂ - qbY t₁) ≤ (1 / 2 : ℝ) * (t₂ - t₁) := by
    rw [hnorm_proj]
    have hM0 := deriv_qbAngle_bound.choose_spec.1
    have hqbM : 2 * qbMaxWidth * deriv_qbAngle_bound.choose ≤ 1 / 2 := by
      have h1 : qbMaxWidth ≤ 1 / (4 * deriv_qbAngle_bound.choose) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) hM0.le
      have h3 : 2 * (1 / (4 * deriv_qbAngle_bound.choose)) * deriv_qbAngle_bound.choose = 1 / 2 := by
        field_simp [hM0.ne']; ring
      linarith
    calc (w₁ + w₂) * Real.sin (α₂ - α₁)
        ≤ |(w₁ + w₂) * Real.sin (α₂ - α₁)| := le_abs_self _
      _ = |w₁ + w₂| * |Real.sin (α₂ - α₁)| := abs_mul _ _
      _ ≤ (2 * qbMaxWidth) * (deriv_qbAngle_bound.choose * (t₂ - t₁)) :=
          mul_le_mul hw_sum hsin_le (abs_nonneg _) (mul_nonneg (by norm_num) qbMaxWidth_pos.le)
      _ = (2 * qbMaxWidth * deriv_qbAngle_bound.choose) * (t₂ - t₁) := by ring
      _ ≤ (1 / 2 : ℝ) * (t₂ - t₁) := mul_le_mul_of_nonneg_right hqbM (sub_nonneg.mpr hle)
  have ht_eq : t₁ = t₂ := by linarith
  subst ht_eq
  have hx0 : (w₂ - w₁) * Real.sin (qbAngle t₁) = 0 := by linarith
  have hy0 : (w₂ - w₁) * Real.cos (qbAngle t₁) = 0 := by linarith
  have hcs := Real.cos_sq_add_sin_sq (qbAngle t₁)
  have hw_eq : w₁ = w₂ := by
    have : (w₂ - w₁) ^ 2 = 0 := by nlinarith [hx0, hy0, hcs]
    nlinarith
  exact Prod.ext rfl hw_eq

/-- Bijective differential of `qbFrenet` whenever `|w| ≤ qbMaxWidth` (Jacobian `1 - w * qbAngle' t ≥ 3/4`). -/
theorem qbFrenet_bijective_fderiv {t w : ℝ} (hw : |w| ≤ qbMaxWidth) :
    Function.Bijective (fderiv ℝ (fun p : ℝ × ℝ => qbFrenet p.1 p.2) (t, w)) := by
  have hαd := (contDiff_qbAngle.differentiable (by simp) t).hasDerivAt
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => qbX p.1 - p.2 * Real.sin (qbAngle p.1))
      ((Real.cos (qbAngle t) - w * Real.cos (qbAngle t) * deriv qbAngle t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Real.sin (qbAngle t)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, w) := by
    have hX := (hasDerivAt_qbX t).hasFDerivAt.comp (t, w) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hS := ((Real.hasDerivAt_sin (qbAngle t)).comp t hαd).hasFDerivAt.comp (t, w)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hm := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul hS
    have hsub := hX.sub hm
    have hsub' : HasFDerivAt (fun p : ℝ × ℝ => qbX p.1 - p.2 * Real.sin (qbAngle p.1)) _ (t, w) := hsub
    convert hsub' using 1
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => qbY p.1 + p.2 * Real.cos (qbAngle p.1))
      ((Real.sin (qbAngle t) - w * Real.sin (qbAngle t) * deriv qbAngle t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.cos (qbAngle t)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, w) := by
    have hY := (hasDerivAt_qbY t).hasFDerivAt.comp (t, w) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hC := ((Real.hasDerivAt_cos (qbAngle t)).comp t hαd).hasFDerivAt.comp (t, w)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hm := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul hC
    have hadd := hY.add hm
    have hadd' : HasFDerivAt (fun p : ℝ × ℝ => qbY p.1 + p.2 * Real.cos (qbAngle p.1)) _ (t, w) := hadd
    convert hadd' using 1
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
  have hfd : HasFDerivAt (fun p : ℝ × ℝ => qbFrenet p.1 p.2) _ (t, w) := h1.prodMk h2
  have hinj : Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => qbFrenet p.1 p.2) (t, w)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [hfd.fderiv] at hab
    have hEq1 := (Prod.mk.inj hab).1
    have hEq2 := (Prod.mk.inj hab).2
    simp at hEq1 hEq2
    have hcs := Real.cos_sq_add_sin_sq (qbAngle t)
    have hcurv : 3 / 4 ≤ 1 - w * deriv qbAngle t := by linarith only [(abs_le.mp (qbMaxWidth_curv (t := t) hw)).2]
    have ha_fac : (1 - w * deriv qbAngle t) * a = 0 := by
      have hlin : (1 - w * deriv qbAngle t) * a * (Real.cos (qbAngle t) ^ 2 + Real.sin (qbAngle t) ^ 2) =
          Real.cos (qbAngle t) * ((Real.cos (qbAngle t) - w * Real.cos (qbAngle t) * deriv qbAngle t) * a +
            -(Real.sin (qbAngle t) * b)) +
          Real.sin (qbAngle t) * ((Real.sin (qbAngle t) - w * Real.sin (qbAngle t) * deriv qbAngle t) * a +
            Real.cos (qbAngle t) * b) := by ring
      rw [hEq1, hEq2, hcs] at hlin; linarith
    have ha0 : a = 0 := (mul_eq_zero.mp ha_fac).resolve_left (by linarith)
    rw [ha0, mul_zero, zero_add] at hEq1 hEq2
    have hb0 : b = 0 := by
      have : b ^ 2 = 0 := by nlinarith [hEq1, hEq2, hcs]
      nlinarith
    exact Prod.ext ha0 hb0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end QuarterCircleFrenetBend

end Poincare4DModern.Core
