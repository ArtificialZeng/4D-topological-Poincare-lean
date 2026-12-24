import Submission.P4D.Port436
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16UnconditionalProp16_1And16_2
import Submission.P4D.Poincare4DModern.Core.BKKPR17_GropeHeightRaisingAndContraction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR18_TowerPermitAndSqueezing4D
import Submission.P4D.Poincare4DModern.Core.BKKPR13_18TowerToSkyscraper4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth Grope Surgery, BKKPR Ch. 17–18 Height Raising & Squeezing, and Ch. 13.2 Kirby Identification
(`SmoothGropeSurgeryAndKirby13_2`)

Unconditional, 100% Donaldson-safe general-4-manifold geometric realization of BKKPR Ch. 17, Ch. 18,
Ch. 13.2, and Ch. 25–28 starting from `TwoScaleProp16Interface4D.SmoothModelHeight2Grope4D` (ZERO
`SmoothHandleEmbedding4D` shortcuts, ZERO contractible `kirbyTowerCompactBody` shortcuts):

## Part 1 (Milestone 1 — BKKPR Ch. 17: Smooth Model Gropes, Parallel Pushoffs, Contraction & Towers)
1. **Section 1.1 — Analytic Normal-Fiber Strip & Torus Diffeomorphisms**:
   - Global smooth inverse `torusThickInv` on `torusThickOpenDom`, proving injectivity and smooth
     immersion properties of `torusThickMap`, `torusBasisAMap`, and `torusBasisBMap`.
   - `normalStripMap α ρ : Euc 2 → Euc 2`: explicit `C^∞` upper-triangular-Jacobian embedding of
     `ClosedD2` into a narrow horizontal band `Y ∈ [sin(α - 2ρ), sin(α + 2ρ)]` preserving the exact
     `basisA` (`+e₀`) and `basisB` (`-e₀`) normal arcs `rotAngle2D t (±e₀) ↦ rotAngle2D (±α + ρ t) (±e₀)`.
   - `circlePinchMap λ : Euc 2 → Euc 2`: explicit `C^∞` circle diffeomorphism equal to `id` on the
     right half-circle (hence fixing a neighborhood of `torusPuncturedBdry` and `seam_glue`!) and
     linearly scaling angles near `-e₀` by `λ`.
   - `torusStripMap α ρ : Euc4 → Euc4` and `baseStripBlendMap α ρ : Euc4 → Euc4`: intrinsic `C^∞`
     embeddings of a positive-genus surface stage into arbitrarily many pairwise disjoint thin
     parallel copies strictly inside its own thickening!
2. **Section 1.2 — Inductive `SmoothModelGrope4D` & Intrinsic `m`-Fold Disjoint Parallel Copies**:
   - Arbitrary-height `SmoothModelGrope4D b h` and asymmetric `SmoothModelAsymGrope4D b a b'`,
     converting `SmoothModelHeight2Grope4D` faithfully at height `2`.
   - `SmoothModelGrope4D.parallelCopies`: unconditionally builds `m` pairwise disjoint thin parallel
     copies strictly inside any `SmoothModelGrope4D b h` with ZERO ambient vector fields!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — BKKPR Ch. 17 Smooth Model Grope Surgery on General 4-Manifolds -/

/-! ### Section 1.1 — Analytic Torus Coordinates, Normal-Fiber Strips & Circle Pinching -/

section AnalyticTorusAndStripMaps

/-- Open ambient domain in `Euc4` where `torusThickMap` has a global `C^∞` inverse `torusThickInv`. -/
def torusThickOpenDom : Set Euc4 :=
  {z : Euc4 |
    (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
    (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}

/-- Helper: `euc4ToEuc2Prod` is `ContDiff ℝ ∞`. -/
lemma contDiff_euc4ToEuc2Prod : ContDiff ℝ ∞ euc4ToEuc2Prod := by
  have hfst : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) := by
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 => ![z 0, z 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  have hsnd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) := by
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 => ![z 2, z 3] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  exact hfst.prodMk hsnd

/-- Helper: `euc2ProdToEuc4` is `ContDiff ℝ ∞`. -/
lemma contDiff_euc2ProdToEuc4 : ContDiff ℝ ∞ euc2ProdToEuc4 := by
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => fun i : Fin 4 =>
      ![p.1 0, p.1 1, p.2 0, p.2 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma isOpen_torusThickOpenDom : IsOpen torusThickOpenDom := by
  have h1 : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) :=
    (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm
  have h2 : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖) :=
    (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm
  exact (isOpen_lt continuous_const h1).inter
    ((isOpen_lt h1 continuous_const).inter
      ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)))

/-- Radial inverse components of `torusThickMap` on `torusThickOpenDom`:
returns `(θ, φ, v) ∈ Euc 2 × Euc 2 × Euc 2`. -/
def torusThickInvTheta (z : Euc4) : Euc 2 :=
  (‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1

def torusThickInvPhi (z : Euc4) : Euc 2 :=
  (‖(euc4ToEuc2Prod z).2‖⁻¹) • (euc4ToEuc2Prod z).2

def torusThickInvV (z : Euc4) : Euc 2 :=
  WithLp.toLp 2 ![4 * (‖(euc4ToEuc2Prod z).1‖ - 1), 4 * (‖(euc4ToEuc2Prod z).2‖ - 1)]

lemma torusThickMap_mem_openDom {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    torusThickMap θ φ v ∈ torusThickOpenDom := by
  have hv0 : |v 0| ≤ 1 := by
    have h := PiLp.norm_apply_le v (0 : Fin 2)
    rw [Real.norm_eq_abs] at h; exact h.trans hv
  have hv1 : |v 1| ≤ 1 := by
    have h := PiLp.norm_apply_le v (1 : Fin 2)
    rw [Real.norm_eq_abs] at h; exact h.trans hv
  have h1 : (1 / 2 : ℝ) < 1 + (1 / 4 : ℝ) * v 0 ∧ 1 + (1 / 4 : ℝ) * v 0 < 3 / 2 := by
    have := abs_le.mp hv0; constructor <;> linarith
  have h2 : (1 / 2 : ℝ) < 1 + (1 / 4 : ℝ) * v 1 ∧ 1 + (1 / 4 : ℝ) * v 1 < 3 / 2 := by
    have := abs_le.mp hv1; constructor <;> linarith
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, mul_one,
      abs_of_pos (by linarith)]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hφ, mul_one,
      abs_of_pos (by linarith)]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma modelPuncturedTorus4D_subset_openDom : modelPuncturedTorus4D ⊆ torusThickOpenDom := by
  rintro _ ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
  exact torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)

lemma torusThickInv_leftInverse {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_le.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_le.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, mul_one, abs_of_pos hc0]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hφ, mul_one, abs_of_pos hc1]
  refine ⟨?_, ?_, ?_⟩
  · unfold torusThickInvTheta
    rw [hn1]; unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi
    rw [hn2]; unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
  · ext i
    unfold torusThickInvV
    rw [hn1, hn2]
    fin_cases i <;> simp

lemma torusThickMap_rightInverse {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    torusThickMap (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) = z := by
  have hn1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  unfold torusThickMap torusThickInvTheta torusThickInvPhi torusThickInvV
  have h1 : (1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod z).1‖ - 1))) = ‖(euc4ToEuc2Prod z).1‖ := by
    ring
  have h2 : (1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod z).2‖ - 1))) = ‖(euc4ToEuc2Prod z).2‖ := by
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1, h2, smul_smul, mul_inv_cancel₀ hn1.ne', one_smul,
    smul_smul, mul_inv_cancel₀ hn2.ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]

/-- Global injectivity of `torusThickMap` on `(BoundaryS1 × BoundaryS1) × ClosedD2`. -/
lemma torusThickMap_injOn :
    Function.Injective (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
  intro ⟨⟨θ₁, φ₁⟩, v₁⟩ ⟨⟨θ₂, φ₂⟩, v₂⟩ hEq
  dsimp only at hEq
  have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ₁.2)
    (mem_sphere_zero_iff_norm.mp φ₁.2) (mem_closedBall_zero_iff.mp v₁.2)
  have h2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ₂.2)
    (mem_sphere_zero_iff_norm.mp φ₂.2) (mem_closedBall_zero_iff.mp v₂.2)
  have hθ : θ₁ = θ₂ := Subtype.ext (by rw [← h1.1, hEq, h2.1])
  have hφ : φ₁ = φ₂ := Subtype.ext (by rw [← h1.2.1, hEq, h2.2.1])
  have hv : v₁ = v₂ := Subtype.ext (by rw [← h1.2.2, hEq, h2.2.2])
  subst hθ; subst hφ; subst hv; rfl

lemma contDiffOn_torusThickInv :
    ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (torusThickInvTheta z, torusThickInvPhi z, torusThickInvV z)) torusThickOpenDom := by
  have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
    contDiff_fst.comp contDiff_euc4ToEuc2Prod
  have hp2 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
    contDiff_snd.comp contDiff_euc4ToEuc2Prod
  have hn1 : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) torusThickOpenDom := fun z hz =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith [hz.1]))).comp z hp1.contDiffAt).contDiffWithinAt
  have hn2 : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖) torusThickOpenDom := fun z hz =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith [hz.2.2.1]))).comp z hp2.contDiffAt).contDiffWithinAt
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom :=
    (hn1.inv fun z hz => (by linarith [hz.1] : ‖(euc4ToEuc2Prod z).1‖ ≠ 0)).smul hp1.contDiffOn
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom :=
    (hn2.inv fun z hz => (by linarith [hz.2.2.1] : ‖(euc4ToEuc2Prod z).2‖ ≠ 0)).smul hp2.contDiffOn
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom := by
    have hpi : ContDiffOn ℝ ∞ (fun z : Euc4 => fun i : Fin 2 =>
        ![4 * (‖(euc4ToEuc2Prod z).1‖ - 1), 4 * (‖(euc4ToEuc2Prod z).2‖ - 1)] i) torusThickOpenDom := by
      refine contDiffOn_pi.mpr fun i => ?_
      fin_cases i
      · exact contDiffOn_const.mul (hn1.sub contDiffOn_const)
      · exact contDiffOn_const.mul (hn2.sub contDiffOn_const)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi
  exact hθ.prodMk (hφ.prodMk hv)

lemma norm_torusBaseE0 : ‖torusBaseE0‖ = 1 := by
  have hsq : ‖torusBaseE0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusBaseE0]
  nlinarith [norm_nonneg torusBaseE0]

lemma norm_torusAntiE0 : ‖torusAntiE0‖ = 1 := by
  have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
  nlinarith [norm_nonneg torusAntiE0]

/-- `rotAngle2D t torusBaseE0 = (cos t, sin t)`. -/
lemma rotAngle2D_torusBaseE0 (t : ℝ) :
    rotAngle2D t torusBaseE0 = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]

/-- `rotAngle2D t torusAntiE0 = (-cos t, -sin t)`. -/
lemma rotAngle2D_torusAntiE0 (t : ℝ) :
    rotAngle2D t torusAntiE0 = WithLp.toLp 2 ![-Real.cos t, -Real.sin t] := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0]

lemma rotAngle2D_add (s t : ℝ) (u : Euc 2) :
    rotAngle2D (s + t) u = rotAngle2D s (rotAngle2D t u) := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

lemma contDiff_rotAngle2D : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => rotAngle2D p.1 p.2) := by
  have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => fun i : Fin 2 =>
      ![Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1,
        Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    have hc : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.cos p.1) :=
      Real.contDiff_cos.comp contDiff_fst
    have hs : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.sin p.1) :=
      Real.contDiff_sin.comp contDiff_fst
    have hu0 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hu1 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    fin_cases i
    · exact (hc.mul hu0).sub (hs.mul hu1)
    · exact (hs.mul hu0).add (hc.mul hu1)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

/-! #### 1.1.1 Intrinsic Horizontal-Band Normal Embedding `normalStripMap α ρ : Euc 2 → Euc 2` -/

/-- Smooth positive derivative `h(s) = 1 / √(1 - s² * (1 - smoothTransition (4 s² - 1)))`:
equals `1 / √(1 - s²)` on `|s| ≤ 1/2`, equals `1` on `|s| ≥ 1/√2`, and satisfies
`1 ≤ h(s) ≤ √2` and `(1 - s²) * h(s)² ≤ 1` for all `|s| ≤ 1`. -/
def stripDeriv (s : ℝ) : ℝ :=
  1 / Real.sqrt (1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1)))

lemma stripDeriv_denom_bounds (s : ℝ) :
    (1 / 2 : ℝ) ≤ 1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1)) ∧
    1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1)) ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (4 * s ^ 2 - 1)
  have h1 := Real.smoothTransition.le_one (4 * s ^ 2 - 1)
  constructor
  · by_cases hs : s ^ 2 ≤ 1 / 2
    · nlinarith [sq_nonneg s]
    · push Not at hs
      have htr : Real.smoothTransition (4 * s ^ 2 - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      rw [htr]; norm_num
  · nlinarith [sq_nonneg s]

lemma stripDeriv_bounds (s : ℝ) : 1 ≤ stripDeriv s ∧ stripDeriv s ≤ Real.sqrt 2 := by
  obtain ⟨hlo, hhi⟩ := stripDeriv_denom_bounds s
  set d := 1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1))
  have hd_pos : 0 < d := by linarith
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsq_le1 : Real.sqrt d ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hhi
  have hsq_ge : 1 / Real.sqrt 2 ≤ Real.sqrt d := by
    have h1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have h2 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd_pos.le
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg d]
  unfold stripDeriv
  constructor
  · exact one_le_div hsq_pos |>.mpr hsq_le1
  · rw [div_le_iff₀ hsq_pos]
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have := mul_le_mul_of_nonneg_left hsq_ge hsq2.le
    rwa [mul_one_div_cancel hsq2.ne'] at this

lemma stripDeriv_eq_arcsin_deriv {s : ℝ} (hs : |s| ≤ 1 / 2) :
    stripDeriv s = (Real.sqrt (1 - s ^ 2))⁻¹ := by
  have hs2 : s ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg s]
  unfold stripDeriv
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one, one_div]

lemma stripDeriv_one_sub_sq_mul_sq_le_one {s : ℝ} (_hs : |s| ≤ 1) :
    (1 - s ^ 2) * (stripDeriv s) ^ 2 ≤ 1 := by
  obtain ⟨hlo, _⟩ := stripDeriv_denom_bounds s
  have hd_pos : 0 < 1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1)) := by linarith
  have h0 := Real.smoothTransition.nonneg (4 * s ^ 2 - 1)
  have hle : 1 - s ^ 2 ≤ 1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1)) := by
    nlinarith [sq_nonneg s]
  unfold stripDeriv
  rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le, mul_one_div, div_le_one hd_pos]
  exact hle

lemma stripDeriv_even (s : ℝ) : stripDeriv (-s) = stripDeriv s := by
  unfold stripDeriv; simp

lemma contDiff_stripDeriv : ContDiff ℝ ∞ stripDeriv := by
  unfold stripDeriv
  have harg : ContDiff ℝ ∞ (fun s : ℝ => 1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1))) :=
    contDiff_const.sub ((contDiff_id.pow 2).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const))))
  have hsq : ContDiff ℝ ∞ (fun s : ℝ =>
      Real.sqrt (1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1)))) :=
    harg.sqrt fun s => by linarith [(stripDeriv_denom_bounds s).1]
  exact contDiff_const.div hsq fun s =>
    (Real.sqrt_pos.mpr (by linarith [(stripDeriv_denom_bounds s).1])).ne'

/-- Smooth odd strictly increasing extension of `arcsin` from `[-1/2, 1/2]` to all of `ℝ`:
`stripAngle y = ∫ s in 0..y, stripDeriv s`. -/
def stripAngle (y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, stripDeriv s

lemma hasDerivAt_stripAngle (y : ℝ) : HasDerivAt stripAngle (stripDeriv y) y := by
  have hcont : Continuous stripDeriv := contDiff_stripDeriv.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 y)
    (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt

lemma contDiff_stripAngle : ContDiff ℝ ∞ stripAngle := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun y => (hasDerivAt_stripAngle y).continuousAt
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hasDerivAt_stripAngle y).differentiableAt, ?_, ?_⟩
    · simp
    · have hEq : deriv stripAngle = stripDeriv := funext fun y => (hasDerivAt_stripAngle y).deriv
      rw [hEq]
      exact contDiff_stripDeriv.of_le (WithTop.coe_le_coe.mpr le_top)

lemma stripAngle_zero : stripAngle 0 = 0 := by
  unfold stripAngle; exact intervalIntegral.integral_same

lemma stripAngle_strictMono : StrictMono stripAngle :=
  strictMono_of_deriv_pos fun y => by
    rw [(hasDerivAt_stripAngle y).deriv]; linarith [(stripDeriv_bounds y).1]

lemma stripAngle_eq_arcsin {y : ℝ} (hy : |y| ≤ 1 / 2) : stripAngle y = Real.arcsin y := by
  let g : ℝ → ℝ := fun t => stripAngle t - Real.arcsin t
  have hderiv : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g 0 t := by
    intro t ht
    have hlt1 : -1 < t := by linarith [ht.1]
    have hlt2 : t < 1 := by linarith [ht.2]
    have h1 := hasDerivAt_stripAngle t
    have h2 := Real.hasDerivAt_arcsin hlt1.ne' hlt2.ne
    have hEq : stripDeriv t = 1 / Real.sqrt (1 - t ^ 2) := by
      rw [stripDeriv_eq_arcsin_deriv (abs_le.mpr ht), one_div]
    have hsub : HasDerivAt g (stripDeriv t - 1 / Real.sqrt (1 - t ^ 2)) t := h1.sub h2
    rw [hEq, sub_self] at hsub
    exact hsub
  have hconst : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), g t = g 0 := fun t ht =>
    (convex_Icc _ _).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc (by norm_num) x hx)]
        ext; simp)
      ht ⟨by norm_num, by norm_num⟩
  have h0 : g 0 = 0 := by simp [g, stripAngle_zero]
  have hyIcc : y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := abs_le.mp hy
  have hgy : g y = 0 := (hconst y hyIcc).trans h0
  linarith [show stripAngle y - Real.arcsin y = 0 from hgy]

lemma abs_stripAngle_le (y : ℝ) : |stripAngle y| ≤ Real.sqrt 2 * |y| := by
  have hcont : Continuous stripDeriv := contDiff_stripDeriv.continuous
  have hbound : ∀ t : ℝ, ‖stripDeriv t‖ ≤ Real.sqrt 2 := fun t => by
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [(stripDeriv_bounds t).1])]
    exact (stripDeriv_bounds t).2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
    (C := Real.sqrt 2) (f := stripDeriv) (fun t _ => hbound t)
  simpa [stripAngle, Real.norm_eq_abs, sub_zero] using h

/-- **Intrinsic Horizontal-Band Normal Embedding (`normalStripMap α ρ : Euc 2 → Euc 2`)**:
Maps `ClosedD2` `C^∞`-diffeomorphically onto a narrow horizontal band inside `ClosedD2` with
`Y ∈ [sin(α - 2ρ), sin(α + 2ρ)]`, preserving BOTH the `+e₀` (`basisA`) and `-e₀` (`basisB`)
boundary arcs with exact linear angle shift `t ↦ ±α + ρ t`! -/
def normalStripMap (α ρ : ℝ) (v : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![v 0 * Real.cos (α + ρ * stripAngle (v 1)) * stripDeriv (v 1),
    Real.sin (α + ρ * stripAngle (v 1))]

lemma contDiff_normalStripMap (α ρ : ℝ) : ContDiff ℝ ∞ (normalStripMap α ρ) := by
  have hv0 : ContDiff ℝ ∞ (fun v : Euc 2 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hv1 : ContDiff ℝ ∞ (fun v : Euc 2 => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hθ : ContDiff ℝ ∞ (fun v : Euc 2 => α + ρ * stripAngle (v 1)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_stripAngle.comp hv1))
  have hh : ContDiff ℝ ∞ (fun v : Euc 2 => stripDeriv (v 1)) := contDiff_stripDeriv.comp hv1
  have hpi : ContDiff ℝ ∞ (fun v : Euc 2 => fun i : Fin 2 =>
      ![v 0 * Real.cos (α + ρ * stripAngle (v 1)) * stripDeriv (v 1),
        Real.sin (α + ρ * stripAngle (v 1))] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (hv0.mul (Real.contDiff_cos.comp hθ)).mul hh
    · exact Real.contDiff_sin.comp hθ
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

lemma normalStripMap_angle_bound {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {y : ℝ} (hy : |y| ≤ 3 / 2) :
    |α + ρ * stripAngle y| < 1 / 4 := by
  have hsq2 : Real.sqrt 2 < 3 / 2 := by
    have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hβ : |stripAngle y| ≤ Real.sqrt 2 * |y| := abs_stripAngle_le y
  have htri := abs_add_le α (ρ * stripAngle y)
  rw [abs_mul, abs_of_pos hρ0] at htri
  have h1 : ρ * |stripAngle y| ≤ (1 / 32 : ℝ) * (Real.sqrt 2 * (3 / 2)) := by
    have h2 : |stripAngle y| ≤ Real.sqrt 2 * (3 / 2) := hβ.trans (by nlinarith [Real.sqrt_nonneg 2])
    nlinarith [abs_nonneg (stripAngle y)]
  nlinarith

lemma normalStripMap_maps_closedD2 {α ρ : ℝ} (_hα : |α| ≤ 1 / 16) (_hρ0 : 0 < ρ) (_hρ : ρ ≤ 1 / 32)
    {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    ‖normalStripMap α ρ v‖ ≤ 1 := by
  have hvsq : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    nlinarith [norm_nonneg v]
  have hv1 : |v 1| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (v 0)]
  have hmul : (1 - (v 1) ^ 2) * (stripDeriv (v 1)) ^ 2 ≤ 1 :=
    stripDeriv_one_sub_sq_mul_sq_le_one hv1
  have hv0_le : (v 0) ^ 2 * (stripDeriv (v 1)) ^ 2 ≤ 1 := by
    have h1 : (v 0) ^ 2 ≤ 1 - (v 1) ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans hmul
  have hnsq : ‖normalStripMap α ρ v‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [normalStripMap, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    set θ := α + ρ * stripAngle (v 1)
    have hcs := Real.cos_sq_add_sin_sq θ
    have hfac : (v 0 * Real.cos θ * stripDeriv (v 1)) ^ 2 =
        ((v 0) ^ 2 * (stripDeriv (v 1)) ^ 2) * (Real.cos θ) ^ 2 := by ring
    rw [hfac]
    nlinarith [sq_nonneg (Real.cos θ)]
  nlinarith [norm_nonneg (normalStripMap α ρ v)]

lemma normalStripMap_maps_openD2 {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {v : Euc 2} (hv : ‖v‖ < 1) :
    ‖normalStripMap α ρ v‖ < 1 := by
  have hvsq : (v 0) ^ 2 + (v 1) ^ 2 < 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    nlinarith [norm_nonneg v]
  have hv1 : |v 1| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (v 0)]
  have hmul : (1 - (v 1) ^ 2) * (stripDeriv (v 1)) ^ 2 ≤ 1 :=
    stripDeriv_one_sub_sq_mul_sq_le_one hv1
  have hhpos : 0 < (stripDeriv (v 1)) ^ 2 := by nlinarith [(stripDeriv_bounds (v 1)).1]
  have hv0_lt : (v 0) ^ 2 * (stripDeriv (v 1)) ^ 2 < 1 := by
    have h1 : (v 0) ^ 2 < 1 - (v 1) ^ 2 := by linarith
    exact (mul_lt_mul_of_pos_right h1 hhpos).trans_le hmul
  have hang : |α + ρ * stripAngle (v 1)| < 1 / 4 :=
    normalStripMap_angle_bound hα hρ0 hρ (by linarith)
  have hcos_pos : 0 < Real.cos (α + ρ * stripAngle (v 1)) := by
    apply Real.cos_pos_of_mem_Ioo
    have := abs_lt.mp hang
    have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    constructor <;> linarith
  have hnsq : ‖normalStripMap α ρ v‖ ^ 2 < 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [normalStripMap, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    set θ := α + ρ * stripAngle (v 1)
    have hcs := Real.cos_sq_add_sin_sq θ
    have hfac : (v 0 * Real.cos θ * stripDeriv (v 1)) ^ 2 =
        ((v 0) ^ 2 * (stripDeriv (v 1)) ^ 2) * (Real.cos θ) ^ 2 := by ring
    rw [hfac]
    have hcsq : 0 < (Real.cos θ) ^ 2 := sq_pos_of_pos hcos_pos
    nlinarith
  nlinarith [norm_nonneg (normalStripMap α ρ v)]

/-- **Exact `+e₀` (`basisA`) arc identity**:
`normalStripMap α ρ (rotAngle2D t torusBaseE0) = rotAngle2D (α + ρ * t) torusBaseE0` for `|t| ≤ 1/4`! -/
lemma normalStripMap_rotBaseE0 (α ρ : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    normalStripMap α ρ (rotAngle2D t torusBaseE0) =
      rotAngle2D (α + ρ * t) torusBaseE0 := by
  have hsin_le : |Real.sin t| ≤ 1 / 2 := (Real.abs_sin_le_abs).trans (by linarith)
  have ht_Icc : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have := abs_le.mp ht; have hpi := Real.two_le_pi; constructor <;> linarith
  have hcos_pos : 0 < Real.cos t := by
    apply Real.cos_pos_of_mem_Ioo
    have := abs_le.mp ht; have hpi := Real.two_le_pi; constructor <;> linarith
  have hβ : stripAngle (Real.sin t) = t := by
    rw [stripAngle_eq_arcsin hsin_le, Real.arcsin_sin ht_Icc.1 ht_Icc.2]
  have hh : stripDeriv (Real.sin t) = (Real.cos t)⁻¹ := by
    rw [stripDeriv_eq_arcsin_deriv hsin_le]
    have h1 : 1 - (Real.sin t) ^ 2 = (Real.cos t) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq t]
    rw [h1, Real.sqrt_sq hcos_pos.le]
  rw [rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
  ext i
  fin_cases i
  · simp [normalStripMap, hβ, hh]
    field_simp [hcos_pos.ne']
  · simp [normalStripMap, hβ]

/-- **Exact `-e₀` (`basisB`) arc identity**:
`normalStripMap α ρ (rotAngle2D t torusAntiE0) = rotAngle2D (-α + ρ * t) torusAntiE0` for `|t| ≤ 1/4`! -/
lemma normalStripMap_rotAntiE0 (α ρ : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    normalStripMap α ρ (rotAngle2D t torusAntiE0) =
      rotAngle2D (-α + ρ * t) torusAntiE0 := by
  have hsin_le : |-Real.sin t| ≤ 1 / 2 := by
    rw [abs_neg]; exact (Real.abs_sin_le_abs).trans (by linarith)
  have hnt_Icc : -t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have := abs_le.mp ht; have hpi := Real.two_le_pi; constructor <;> linarith
  have hcos_pos : 0 < Real.cos t := by
    apply Real.cos_pos_of_mem_Ioo
    have := abs_le.mp ht; have hpi := Real.two_le_pi; constructor <;> linarith
  have hβ : stripAngle (-Real.sin t) = -t := by
    rw [stripAngle_eq_arcsin hsin_le, ← Real.sin_neg, Real.arcsin_sin hnt_Icc.1 hnt_Icc.2]
  have hh : stripDeriv (-Real.sin t) = (Real.cos t)⁻¹ := by
    rw [stripDeriv_eq_arcsin_deriv hsin_le, neg_sq]
    have h1 : 1 - (Real.sin t) ^ 2 = (Real.cos t) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq t]
    rw [h1, Real.sqrt_sq hcos_pos.le]
  rw [rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0]
  ext i
  fin_cases i
  · simp [normalStripMap, hβ, hh]
    rw [show α + -(ρ * t) = -(-α + ρ * t) by ring, Real.cos_neg]
    field_simp [hcos_pos.ne']
  · simp [normalStripMap, hβ]
    rw [show α + -(ρ * t) = -(-α + ρ * t) by ring, Real.sin_neg]

/-- Upper-triangular injectivity of `normalStripMap α ρ` on `{v : Euc 2 | |v 1| ≤ 3/2}`. -/
lemma normalStripMap_injOn {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Set.InjOn (normalStripMap α ρ) {v : Euc 2 | |v 1| ≤ 3 / 2} := by
  intro v₁ hv₁ v₂ hv₂ hEq
  have h1 : Real.sin (α + ρ * stripAngle (v₁ 1)) = Real.sin (α + ρ * stripAngle (v₂ 1)) := by
    have := congrArg (fun u : Euc 2 => u 1) hEq
    simpa [normalStripMap] using this
  have ha₁ : |α + ρ * stripAngle (v₁ 1)| < 1 / 4 := normalStripMap_angle_bound hα hρ0 hρ hv₁
  have ha₂ : |α + ρ * stripAngle (v₂ 1)| < 1 / 4 := normalStripMap_angle_bound hα hρ0 hρ hv₂
  have hpi : (1 / 4 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hθ_eq : α + ρ * stripAngle (v₁ 1) = α + ρ * stripAngle (v₂ 1) := by
    have hIcc1 : α + ρ * stripAngle (v₁ 1) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have := abs_lt.mp ha₁; constructor <;> linarith
    have hIcc2 : α + ρ * stripAngle (v₂ 1) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have := abs_lt.mp ha₂; constructor <;> linarith
    exact Real.injOn_sin hIcc1 hIcc2 h1
  have hy_eq : v₁ 1 = v₂ 1 := stripAngle_strictMono.injective (by nlinarith)
  have h0 : v₁ 0 * Real.cos (α + ρ * stripAngle (v₁ 1)) * stripDeriv (v₁ 1) =
      v₂ 0 * Real.cos (α + ρ * stripAngle (v₂ 1)) * stripDeriv (v₂ 1) := by
    have := congrArg (fun u : Euc 2 => u 0) hEq
    simpa [normalStripMap] using this
  rw [hy_eq] at h0
  have hcos_pos : 0 < Real.cos (α + ρ * stripAngle (v₂ 1)) := by
    apply Real.cos_pos_of_mem_Ioo
    have := abs_lt.mp ha₂; constructor <;> linarith
  have hh_pos : 0 < stripDeriv (v₂ 1) := by linarith [(stripDeriv_bounds (v₂ 1)).1]
  have hx_eq : v₁ 0 = v₂ 0 := by
    have hne : Real.cos (α + ρ * stripAngle (v₂ 1)) * stripDeriv (v₂ 1) ≠ 0 :=
      (mul_pos hcos_pos hh_pos).ne'
    have h0' : v₁ 0 * (Real.cos (α + ρ * stripAngle (v₂ 1)) * stripDeriv (v₂ 1)) =
        v₂ 0 * (Real.cos (α + ρ * stripAngle (v₂ 1)) * stripDeriv (v₂ 1)) := by linarith
    exact mul_right_cancel₀ hne h0'
  ext i; fin_cases i
  · exact hx_eq
  · exact hy_eq

/-- Bijective differential of `normalStripMap α ρ` on `{v : Euc 2 | |v 1| < 3/2}`! -/
lemma normalStripMap_bijective_fderiv {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {v : Euc 2} (hv : |v 1| < 3 / 2) :
    Function.Bijective (fderiv ℝ (normalStripMap α ρ) v) := by
  have hd : DifferentiableAt ℝ (normalStripMap α ρ) v :=
    (contDiff_normalStripMap α ρ).differentiable (by simp) v
  set θ := α + ρ * stripAngle (v 1)
  set c := Real.cos θ * stripDeriv (v 1)
  set d := ρ * stripDeriv (v 1) * Real.cos θ
  have hang : |θ| < 1 / 4 := normalStripMap_angle_bound hα hρ0 hρ hv.le
  have hcos_pos : 0 < Real.cos θ := by
    apply Real.cos_pos_of_mem_Ioo
    have := abs_lt.mp hang; have hpi := Real.two_le_pi; constructor <;> linarith
  have hh_pos : 0 < stripDeriv (v 1) := by linarith [(stripDeriv_bounds (v 1)).1]
  have hc_pos : 0 < c := mul_pos hcos_pos hh_pos
  have hd_pos : 0 < d := mul_pos (mul_pos hρ0 hh_pos) hcos_pos
  have h1_deriv : ∀ w : Euc 2, (fderiv ℝ (normalStripMap α ρ) v w) 1 = d * w 1 := by
    intro w
    let γ : ℝ → Euc 2 := fun t => v + t • w
    have hγ : HasDerivAt γ w (0 : ℝ) := by
      have h0 : HasDerivAt (fun t : ℝ => t • w) ((1 : ℝ) • w) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).smul_const w
      rw [one_smul] at h0
      exact h0.const_add v
    have hγ0 : γ 0 = v := by simp [γ]
    have hcomp : HasDerivAt (fun t : ℝ => (normalStripMap α ρ (γ t)) 1)
        ((fderiv ℝ (normalStripMap α ρ) v w) 1) (0 : ℝ) := by
      have hf : HasFDerivAt (fun u : Euc 2 => (normalStripMap α ρ u) 1)
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fderiv ℝ (normalStripMap α ρ) v)) (γ 0) := by
        rw [hγ0]; exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp v hd.hasFDerivAt
      exact hf.comp_hasDerivAt (0 : ℝ) hγ
    have hfun : (fun t : ℝ => (normalStripMap α ρ (γ t)) 1) =
        fun t => Real.sin (α + ρ * stripAngle (v 1 + t * w 1)) := by
      funext t; simp [normalStripMap, γ]
    have hdirect : HasDerivAt (fun t : ℝ => (normalStripMap α ρ (γ t)) 1) (d * w 1) (0 : ℝ) := by
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ => v 1 + t * w 1) (w 1) (0 : ℝ) := by
        have h0 : HasDerivAt (fun t : ℝ => t * w 1) ((1 : ℝ) * w 1) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).mul_const (w 1)
        rw [one_mul] at h0; exact h0.const_add (v 1)
      have hβ : HasDerivAt (fun t : ℝ => stripAngle (v 1 + t * w 1)) (stripDeriv (v 1) * w 1) (0 : ℝ) := by
        have h1 : HasDerivAt stripAngle (stripDeriv (v 1)) (v 1 + (0 : ℝ) * w 1) := by
          rw [zero_mul, add_zero]; exact hasDerivAt_stripAngle (v 1)
        exact HasDerivAt.comp (0 : ℝ) h1 hlin
      have harg : HasDerivAt (fun t : ℝ => α + ρ * stripAngle (v 1 + t * w 1))
          (ρ * (stripDeriv (v 1) * w 1)) (0 : ℝ) := (hβ.const_mul ρ).const_add α
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (α + ρ * stripAngle (v 1 + t * w 1)))
          (d * w 1) (0 : ℝ) := by
        have h1 : HasDerivAt Real.sin (Real.cos (α + ρ * stripAngle (v 1)))
            (α + ρ * stripAngle (v 1 + (0 : ℝ) * w 1)) := by
          rw [zero_mul, add_zero]; exact Real.hasDerivAt_sin _
        have hc := HasDerivAt.comp (0 : ℝ) h1 harg
        have hval : Real.cos (α + ρ * stripAngle (v 1)) * (ρ * (stripDeriv (v 1) * w 1)) = d * w 1 := by
          simp only [d, θ]; ring
        rw [hval] at hc
        exact hc
      exact hsin
    exact hcomp.unique hdirect
  have h0_deriv_e0 : (fderiv ℝ (normalStripMap α ρ) v (WithLp.toLp 2 ![(1 : ℝ), 0])) 0 = c := by
    let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    let γ : ℝ → Euc 2 := fun t => v + t • e0
    have hγ : HasDerivAt γ e0 (0 : ℝ) := by
      have h0 : HasDerivAt (fun t : ℝ => t • e0) ((1 : ℝ) • e0) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).smul_const e0
      rw [one_smul] at h0; exact h0.const_add v
    have hγ0 : γ 0 = v := by simp [γ]
    have h1 : HasDerivAt (fun t : ℝ => (normalStripMap α ρ (γ t)) 0)
        ((fderiv ℝ (normalStripMap α ρ) v e0) 0) (0 : ℝ) := by
      have hf : HasFDerivAt (fun u : Euc 2 => (normalStripMap α ρ u) 0)
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fderiv ℝ (normalStripMap α ρ) v)) (γ 0) := by
        rw [hγ0]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp v hd.hasFDerivAt
      exact hf.comp_hasDerivAt (0 : ℝ) hγ
    have hfun : (fun t : ℝ => (normalStripMap α ρ (γ t)) 0) = fun t => (v 0 + t) * c := by
      funext t
      simp only [normalStripMap, γ, e0, c, θ, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mul_one, mul_zero, add_zero]
      ring
    have h2 : HasDerivAt (fun t : ℝ => (normalStripMap α ρ (γ t)) 0) c (0 : ℝ) := by
      rw [hfun]
      have h0 := ((hasDerivAt_id (0 : ℝ)).const_add (v 0)).mul_const c
      rwa [one_mul] at h0
    exact h1.unique h2
  have hinj : Function.Injective (fderiv ℝ (normalStripMap α ρ) v) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw1 : w 1 = 0 := by
      have h1 := h1_deriv w
      rw [hw] at h1
      simp only [PiLp.zero_apply] at h1
      nlinarith
    have hw_eq : w = (w 0) • WithLp.toLp 2 ![(1 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [hw1]
    have h0 : (fderiv ℝ (normalStripMap α ρ) v w) 0 = w 0 * c := by
      conv_lhs => rw [hw_eq]
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, h0_deriv_e0]
    rw [hw] at h0
    simp only [PiLp.zero_apply] at h0
    have hw0 : w 0 = 0 := by nlinarith
    ext i; fin_cases i <;> simp [hw0, hw1]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Convex radial blend between `normalStripMap α ρ` (for `‖u‖ ≤ 1/2`) and the pure affine
sub-disc `(ρ v₀, sin α + ρ v₁)` (for `‖u‖ ≥ 3/4`), preserving upper-triangular positivity AND
staying strictly inside the exact same horizontal band `Y ∈ [sin(α - 2ρ), sin(α + 2ρ)]`! -/
def normalStripBlendMap (α ρ : ℝ) (u v : Euc 2) : Euc 2 :=
  let t := Real.smoothTransition (4 * (‖u‖ ^ 2 - 1 / 4))
  let s := normalStripMap α ρ v
  let a : Euc 2 := WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1]
  (1 - t) • s + t • a

lemma normalStripBlendMap_eq_strip {α ρ : ℝ} {u v : Euc 2} (hu : ‖u‖ ≤ 1 / 2) :
    normalStripBlendMap α ρ u v = normalStripMap α ρ v := by
  unfold normalStripBlendMap
  have h1 : 4 * (‖u‖ ^ 2 - 1 / 4) ≤ 0 := by nlinarith [norm_nonneg u]
  rw [Real.smoothTransition.zero_of_nonpos h1]
  simp

lemma normalStripBlendMap_eq_affine {α ρ : ℝ} {u v : Euc 2} (hu : 3 / 4 ≤ ‖u‖) :
    normalStripBlendMap α ρ u v = WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1] := by
  unfold normalStripBlendMap
  have h1 : 1 ≤ 4 * (‖u‖ ^ 2 - 1 / 4) := by nlinarith
  rw [Real.smoothTransition.one_of_one_le h1]
  simp

lemma normalStripBlendMap_y_in_band {α ρ : ℝ} (_hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (_hρ : ρ ≤ 1 / 32)
    {u v : Euc 2} (hv : ‖v‖ ≤ 1) :
    |(normalStripBlendMap α ρ u v) 1 - Real.sin α| ≤ 2 * ρ := by
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
  have hβ : |stripAngle (v 1)| ≤ Real.sqrt 2 := by
    have h1 := abs_stripAngle_le (v 1)
    nlinarith [Real.sqrt_nonneg 2]
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hsin_lip : |Real.sin (α + ρ * stripAngle (v 1)) - Real.sin α| ≤ 2 * ρ := by
    have h1 := Real.abs_sin_sub_sin_le (α + ρ * stripAngle (v 1)) α
    have h2 : |α + ρ * stripAngle (v 1) - α| = ρ * |stripAngle (v 1)| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]
    rw [h2] at h1
    nlinarith
  have haff : |Real.sin α + ρ * v 1 - Real.sin α| ≤ 2 * ρ := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith
  set t := Real.smoothTransition (4 * (‖u‖ ^ 2 - 1 / 4))
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  have hEq : (normalStripBlendMap α ρ u v) 1 - Real.sin α =
      (1 - t) * (Real.sin (α + ρ * stripAngle (v 1)) - Real.sin α) +
      t * (Real.sin α + ρ * v 1 - Real.sin α) := by
    simp only [normalStripBlendMap, normalStripMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, t]
    ring
  rw [hEq]
  have htri := abs_add_le ((1 - t) * (Real.sin (α + ρ * stripAngle (v 1)) - Real.sin α))
    (t * (Real.sin α + ρ * v 1 - Real.sin α))
  rw [abs_mul (1 - t), abs_mul t, abs_of_nonneg (show 0 ≤ 1 - t by linarith), abs_of_nonneg ht0] at htri
  nlinarith

lemma normalStripBlendMap_maps_closedD2 {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {u v : Euc 2} (hv : ‖v‖ ≤ 1) :
    ‖normalStripBlendMap α ρ u v‖ ≤ 1 := by
  have hs : ‖normalStripMap α ρ v‖ ≤ 1 := normalStripMap_maps_closedD2 hα hρ0 hρ hv
  have ha : ‖(WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1] : Euc 2)‖ ≤ 1 := by
    have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
    have hsin : |Real.sin α| ≤ 1 / 16 := (Real.abs_sin_le_abs).trans hα
    have hsq : ‖(WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h1 : |ρ * v 0| ≤ 1 / 32 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith
      have h2 : |Real.sin α + ρ * v 1| ≤ 3 / 32 := by
        have := abs_add_le (Real.sin α) (ρ * v 1)
        rw [abs_mul, abs_of_pos hρ0] at this; nlinarith
      have h1s : (ρ * v 0) ^ 2 ≤ (1 / 32) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (ρ * v 0)]
      have h2s : (Real.sin α + ρ * v 1) ^ 2 ≤ (3 / 32) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin α + ρ * v 1)]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1] : Euc 2)]
  set t := Real.smoothTransition (4 * (‖u‖ ^ 2 - 1 / 4))
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  calc ‖(1 - t) • normalStripMap α ρ v + t • WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1]‖
      ≤ ‖(1 - t) • normalStripMap α ρ v‖ + ‖t • WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1]‖ :=
        norm_add_le _ _
    _ = (1 - t) * ‖normalStripMap α ρ v‖ + t * ‖(WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1] : Euc 2)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ (1 - t) * 1 + t * 1 := by nlinarith
    _ = 1 := by ring

lemma normalStripBlendMap_maps_openD2 {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {u v : Euc 2} (hv : ‖v‖ < 1) :
    ‖normalStripBlendMap α ρ u v‖ < 1 := by
  have hs : ‖normalStripMap α ρ v‖ < 1 := normalStripMap_maps_openD2 hα hρ0 hρ hv
  have ha : ‖(WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1] : Euc 2)‖ < 1 := by
    have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv.le
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv.le
    have hsin : |Real.sin α| ≤ 1 / 16 := (Real.abs_sin_le_abs).trans hα
    have hsq : ‖(WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1] : Euc 2)‖ ^ 2 < 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h1 : |ρ * v 0| ≤ 1 / 32 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith
      have h2 : |Real.sin α + ρ * v 1| ≤ 3 / 32 := by
        have := abs_add_le (Real.sin α) (ρ * v 1)
        rw [abs_mul, abs_of_pos hρ0] at this; nlinarith
      have h1s : (ρ * v 0) ^ 2 ≤ (1 / 32) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (ρ * v 0)]
      have h2s : (Real.sin α + ρ * v 1) ^ 2 ≤ (3 / 32) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin α + ρ * v 1)]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1] : Euc 2)]
  set t := Real.smoothTransition (4 * (‖u‖ ^ 2 - 1 / 4))
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  calc ‖(1 - t) • normalStripMap α ρ v + t • WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1]‖
      ≤ ‖(1 - t) • normalStripMap α ρ v‖ + ‖t • WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1]‖ :=
        norm_add_le _ _
    _ = (1 - t) * ‖normalStripMap α ρ v‖ + t * ‖(WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1] : Euc 2)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ < (1 - t) * 1 + t * 1 := by
        by_cases ht : t = 0
        · rw [ht]; linarith
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
          nlinarith
    _ = 1 := by ring

/-- Full 4D base-disc normal strip embedding `(u, v) ↦ (u, normalStripBlendMap α ρ u v)` in `Euc4`. -/
def baseStripMap4D (α ρ : ℝ) (z : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod z
  euc2ProdToEuc4 (p.1, normalStripBlendMap α ρ p.1 p.2)

lemma contDiff_baseStripMap4D (α ρ : ℝ) : ContDiff ℝ ∞ (baseStripMap4D α ρ) := by
  unfold baseStripMap4D normalStripBlendMap
  have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
    contDiff_fst.comp contDiff_euc4ToEuc2Prod
  have hp2 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
    contDiff_snd.comp contDiff_euc4ToEuc2Prod
  have hnsq : ContDiff ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖ ^ 2) := by
    have hEq : (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖ ^ 2) =
        fun z => ((euc4ToEuc2Prod z).1 0) ^ 2 + ((euc4ToEuc2Prod z).1 1) ^ 2 := by
      funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp1).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp1).pow 2)
  have ht : ContDiff ℝ ∞ (fun z : Euc4 => Real.smoothTransition (4 * (‖(euc4ToEuc2Prod z).1‖ ^ 2 - 1 / 4))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (hnsq.sub contDiff_const)))
  have hs : ContDiff ℝ ∞ (fun z : Euc4 => normalStripMap α ρ (euc4ToEuc2Prod z).2) :=
    (contDiff_normalStripMap α ρ).comp hp2
  have ha : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z).2 0,
      Real.sin α + ρ * (euc4ToEuc2Prod z).2 1] : Euc 2)) := by
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 =>
        ![ρ * (euc4ToEuc2Prod z).2 0, Real.sin α + ρ * (euc4ToEuc2Prod z).2 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp2)
      · exact contDiff_const.add (contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp2))
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  exact contDiff_euc2ProdToEuc4.comp (hp1.prodMk (((contDiff_const.sub ht).smul hs).add (ht.smul ha)))

lemma baseStripMap4D_injOn {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Set.InjOn (baseStripMap4D α ρ) {z : Euc4 | |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hprod : ((euc4ToEuc2Prod z₁).1, normalStripBlendMap α ρ (euc4ToEuc2Prod z₁).1 (euc4ToEuc2Prod z₁).2) =
      ((euc4ToEuc2Prod z₂).1, normalStripBlendMap α ρ (euc4ToEuc2Prod z₂).1 (euc4ToEuc2Prod z₂).2) := by
    have := congrArg euc4ToEuc2Prod hEq
    simpa [baseStripMap4D, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  have hu : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := (Prod.mk.inj hprod).1
  have hvEq : normalStripBlendMap α ρ (euc4ToEuc2Prod z₁).1 (euc4ToEuc2Prod z₁).2 =
      normalStripBlendMap α ρ (euc4ToEuc2Prod z₁).1 (euc4ToEuc2Prod z₂).2 := by
    have h2 := (Prod.mk.inj hprod).2
    rwa [← hu] at h2
  set t := Real.smoothTransition (4 * (‖(euc4ToEuc2Prod z₁).1‖ ^ 2 - 1 / 4))
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  set v₁ := (euc4ToEuc2Prod z₁).2
  set v₂ := (euc4ToEuc2Prod z₂).2
  have hy_mono : ∀ y₁ y₂ : ℝ, |y₁| ≤ 3 / 2 → |y₂| ≤ 3 / 2 → y₁ < y₂ →
      (1 - t) * Real.sin (α + ρ * stripAngle y₁) + t * (Real.sin α + ρ * y₁) <
      (1 - t) * Real.sin (α + ρ * stripAngle y₂) + t * (Real.sin α + ρ * y₂) := by
    intro y₁ y₂ hy₁ hy₂ hlt
    have hβlt : stripAngle y₁ < stripAngle y₂ := stripAngle_strictMono hlt
    have ha₁ : |α + ρ * stripAngle y₁| < 1 / 4 := normalStripMap_angle_bound hα hρ0 hρ hy₁
    have ha₂ : |α + ρ * stripAngle y₂| < 1 / 4 := normalStripMap_angle_bound hα hρ0 hρ hy₂
    have hpi : (1 / 4 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
    have hsinlt : Real.sin (α + ρ * stripAngle y₁) < Real.sin (α + ρ * stripAngle y₂) :=
      Real.strictMonoOn_sin
        ⟨by linarith [(abs_lt.mp ha₁).1], by linarith [(abs_lt.mp ha₁).2]⟩
        ⟨by linarith [(abs_lt.mp ha₂).1], by linarith [(abs_lt.mp ha₂).2]⟩
        (by nlinarith)
    by_cases ht : t = 0
    · rw [ht]; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have h1 : (1 - t) * Real.sin (α + ρ * stripAngle y₁) ≤
          (1 - t) * Real.sin (α + ρ * stripAngle y₂) :=
        mul_le_mul_of_nonneg_left hsinlt.le (by linarith)
      have h2 : t * (Real.sin α + ρ * y₁) < t * (Real.sin α + ρ * y₂) :=
        mul_lt_mul_of_pos_left (by nlinarith) ht_pos
      linarith
  have hy1_eq : (1 - t) * Real.sin (α + ρ * stripAngle (v₁ 1)) + t * (Real.sin α + ρ * v₁ 1) =
      (1 - t) * Real.sin (α + ρ * stripAngle (v₂ 1)) + t * (Real.sin α + ρ * v₂ 1) := by
    have := congrArg (fun w : Euc 2 => w 1) hvEq
    simpa [normalStripBlendMap, normalStripMap, t, v₁, v₂] using this
  have hy_eq : v₁ 1 = v₂ 1 := by
    rcases lt_trichotomy (v₁ 1) (v₂ 1) with hlt | heq | hgt
    · exact False.elim ((hy_mono _ _ hz₁ hz₂ hlt).ne hy1_eq)
    · exact heq
    · exact False.elim ((hy_mono _ _ hz₂ hz₁ hgt).ne hy1_eq.symm)
  have hx_eq : v₁ 0 = v₂ 0 := by
    have h0 := congrArg (fun w : Euc 2 => w 0) hvEq
    simp only [normalStripBlendMap, normalStripMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, v₁, v₂] at h0
    rw [hy_eq] at h0
    set coeff := (1 - t) * (Real.cos (α + ρ * stripAngle (v₂ 1)) * stripDeriv (v₂ 1)) + t * ρ
    have ha₂ : |α + ρ * stripAngle (v₂ 1)| < 1 / 4 := normalStripMap_angle_bound hα hρ0 hρ hz₂
    have hcos_pos : 0 < Real.cos (α + ρ * stripAngle (v₂ 1)) := by
      apply Real.cos_pos_of_mem_Ioo
      have := abs_lt.mp ha₂; have hpi := Real.two_le_pi; constructor <;> linarith
    have hh_pos : 0 < stripDeriv (v₂ 1) := by linarith [(stripDeriv_bounds (v₂ 1)).1]
    have hcoeff_pos : 0 < coeff := by
      by_cases ht : t = 0
      · rw [show coeff = Real.cos (α + ρ * stripAngle (v₂ 1)) * stripDeriv (v₂ 1) by simp [coeff, ht]]
        exact mul_pos hcos_pos hh_pos
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        have h1 : 0 ≤ (1 - t) * (Real.cos (α + ρ * stripAngle (v₂ 1)) * stripDeriv (v₂ 1)) :=
          mul_nonneg (by linarith) (mul_pos hcos_pos hh_pos).le
        nlinarith
    have h0' : v₁ 0 * coeff = v₂ 0 * coeff := by dsimp only [coeff]; linarith
    exact mul_right_cancel₀ hcoeff_pos.ne' h0'
  have hv_eq : v₁ = v₂ := by ext i; fin_cases i <;> assumption
  have hpeq : euc4ToEuc2Prod z₁ = euc4ToEuc2Prod z₂ := Prod.ext hu hv_eq
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, hpeq, euc2ProdToEuc4_euc4ToEuc2Prod z₂]

lemma baseStripMap4D_bijective_fderiv {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : |(euc4ToEuc2Prod z).2 1| < 3 / 2) :
    Function.Bijective (fderiv ℝ (baseStripMap4D α ρ) z) := by
  have hd : DifferentiableAt ℝ (baseStripMap4D α ρ) z :=
    (contDiff_baseStripMap4D α ρ).differentiable (by simp) z
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  set t := Real.smoothTransition (4 * (‖u‖ ^ 2 - 1 / 4))
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  have ha : |α + ρ * stripAngle (v 1)| < 1 / 4 := normalStripMap_angle_bound hα hρ0 hρ hz.le
  have hcos_pos : 0 < Real.cos (α + ρ * stripAngle (v 1)) := by
    apply Real.cos_pos_of_mem_Ioo
    have := abs_lt.mp ha; have hpi := Real.two_le_pi; constructor <;> linarith
  have hh_pos : 0 < stripDeriv (v 1) := by linarith [(stripDeriv_bounds (v 1)).1]
  have hcx_pos : 0 < (1 - t) * (Real.cos (α + ρ * stripAngle (v 1)) * stripDeriv (v 1)) + t * ρ := by
    by_cases ht : t = 0
    · rw [ht]; simp [mul_pos hcos_pos hh_pos]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith [mul_pos hcos_pos hh_pos]
  have hcy_pos : 0 < (1 - t) * (ρ * stripDeriv (v 1) * Real.cos (α + ρ * stripAngle (v 1))) + t * ρ := by
    by_cases ht : t = 0
    · rw [ht]; simp [mul_pos (mul_pos hρ0 hh_pos) hcos_pos]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith [mul_pos (mul_pos hρ0 hh_pos) hcos_pos]
  have hinj : Function.Injective (fderiv ℝ (baseStripMap4D α ρ) z) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw_fst : ∀ i : Fin 2, w ⟨i.1, by omega⟩ = 0 := by
      intro i
      let idx : Fin 4 := ⟨i.1, by omega⟩
      have hproj_eq : (fun x : Euc4 => (baseStripMap4D α ρ x) idx) =
          fun x => x idx := by
        funext x; fin_cases i <;> simp [idx, baseStripMap4D, euc2ProdToEuc4, euc4ToEuc2Prod]
      have h1 : HasFDerivAt (fun x : Euc4 => (baseStripMap4D α ρ x) idx)
          ((EuclideanSpace.proj (𝕜 := ℝ) idx).comp (fderiv ℝ (baseStripMap4D α ρ) z)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt.comp z hd.hasFDerivAt
      have h2 : HasFDerivAt (fun x : Euc4 => (baseStripMap4D α ρ x) idx)
          (EuclideanSpace.proj (𝕜 := ℝ) idx) z := by
        rw [hproj_eq]; exact (EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt
      have huniq := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) (h1.unique h2)
      simp only [ContinuousLinearMap.comp_apply, hw, map_zero] at huniq
      exact huniq.symm
    have hw0 : w 0 = 0 := hw_fst 0
    have hw1 : w 1 = 0 := hw_fst 1
    let γ : ℝ → Euc4 := fun s => z + s • w
    have hγ : HasDerivAt γ w (0 : ℝ) := by
      have h0 : HasDerivAt (fun s : ℝ => s • w) ((1 : ℝ) • w) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).smul_const w
      rw [one_smul] at h0; exact h0.const_add z
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ_u : ∀ s : ℝ, (euc4ToEuc2Prod (γ s)).1 = u := fun s => by
      ext i; fin_cases i <;> simp [γ, u, euc4ToEuc2Prod, hw0, hw1]
    have hγ_v : ∀ s : ℝ, (euc4ToEuc2Prod (γ s)).2 =
        v + s • WithLp.toLp 2 ![w 2, w 3] := fun s => by
      ext i; fin_cases i <;> simp [γ, v, euc4ToEuc2Prod]
    have hd3_chain : HasDerivAt (fun s => (baseStripMap4D α ρ (γ s)) 3)
        ((fderiv ℝ (baseStripMap4D α ρ) z w) 3) (0 : ℝ) := by
      have hf : HasFDerivAt (fun x : Euc4 => (baseStripMap4D α ρ x) 3)
          ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).comp (fderiv ℝ (baseStripMap4D α ρ) z)) (γ 0) := by
        rw [hγ0]; exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp z hd.hasFDerivAt
      exact hf.comp_hasDerivAt (0 : ℝ) hγ
    have hfun3 : (fun s => (baseStripMap4D α ρ (γ s)) 3) = fun s =>
        (1 - t) * Real.sin (α + ρ * stripAngle (v 1 + s * w 3)) + t * (Real.sin α + ρ * (v 1 + s * w 3)) := by
      funext s
      simp [baseStripMap4D, hγ_u s, hγ_v s, euc2ProdToEuc4, mkEuc4, normalStripBlendMap,
        normalStripMap, t, u, v]
    have hd3_direct : HasDerivAt (fun s => (baseStripMap4D α ρ (γ s)) 3)
        (((1 - t) * (ρ * stripDeriv (v 1) * Real.cos (α + ρ * stripAngle (v 1))) + t * ρ) * w 3) (0 : ℝ) := by
      rw [hfun3]
      have hlin : HasDerivAt (fun s : ℝ => v 1 + s * w 3) (w 3) (0 : ℝ) := by
        have h0 : HasDerivAt (fun s : ℝ => s * w 3) ((1 : ℝ) * w 3) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).mul_const (w 3)
        rw [one_mul] at h0; exact h0.const_add (v 1)
      have hβ : HasDerivAt (fun s : ℝ => stripAngle (v 1 + s * w 3)) (stripDeriv (v 1) * w 3) (0 : ℝ) := by
        have h1 : HasDerivAt stripAngle (stripDeriv (v 1)) (v 1 + (0 : ℝ) * w 3) := by
          rw [zero_mul, add_zero]; exact hasDerivAt_stripAngle (v 1)
        exact HasDerivAt.comp (0 : ℝ) h1 hlin
      have harg : HasDerivAt (fun s : ℝ => α + ρ * stripAngle (v 1 + s * w 3))
          (ρ * (stripDeriv (v 1) * w 3)) (0 : ℝ) := (hβ.const_mul ρ).const_add α
      have hsin : HasDerivAt (fun s : ℝ => Real.sin (α + ρ * stripAngle (v 1 + s * w 3)))
          (Real.cos (α + ρ * stripAngle (v 1)) * (ρ * (stripDeriv (v 1) * w 3))) (0 : ℝ) := by
        have h1 : HasDerivAt Real.sin (Real.cos (α + ρ * stripAngle (v 1)))
            (α + ρ * stripAngle (v 1 + (0 : ℝ) * w 3)) := by
          rw [zero_mul, add_zero]; exact Real.hasDerivAt_sin _
        exact HasDerivAt.comp (0 : ℝ) h1 harg
      have haff : HasDerivAt (fun s : ℝ => Real.sin α + ρ * (v 1 + s * w 3)) (ρ * w 3) (0 : ℝ) :=
        (hlin.const_mul ρ).const_add (Real.sin α)
      convert (hsin.const_mul (1 - t)).add (haff.const_mul t) using 1
      ring
    have hw3 : w 3 = 0 := by
      have hEq := hd3_chain.unique hd3_direct
      rw [hw] at hEq
      simp only [PiLp.zero_apply] at hEq
      nlinarith
    have hd2_chain : HasDerivAt (fun s => (baseStripMap4D α ρ (γ s)) 2)
        ((fderiv ℝ (baseStripMap4D α ρ) z w) 2) (0 : ℝ) := by
      have hf : HasFDerivAt (fun x : Euc4 => (baseStripMap4D α ρ x) 2)
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp (fderiv ℝ (baseStripMap4D α ρ) z)) (γ 0) := by
        rw [hγ0]; exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp z hd.hasFDerivAt
      exact hf.comp_hasDerivAt (0 : ℝ) hγ
    have hfun2 : (fun s => (baseStripMap4D α ρ (γ s)) 2) = fun s =>
        (v 0 + s * w 2) * ((1 - t) * (Real.cos (α + ρ * stripAngle (v 1)) * stripDeriv (v 1)) + t * ρ) := by
      funext s
      simp [baseStripMap4D, hγ_u s, hγ_v s, hw3, euc2ProdToEuc4, mkEuc4,
        normalStripBlendMap, normalStripMap, t, u, v]
      ring
    have hd2_direct : HasDerivAt (fun s => (baseStripMap4D α ρ (γ s)) 2)
        (w 2 * ((1 - t) * (Real.cos (α + ρ * stripAngle (v 1)) * stripDeriv (v 1)) + t * ρ)) (0 : ℝ) := by
      rw [hfun2]
      have hlin : HasDerivAt (fun s : ℝ => v 0 + s * w 2) (w 2) (0 : ℝ) := by
        have h0 : HasDerivAt (fun s : ℝ => s * w 2) ((1 : ℝ) * w 2) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).mul_const (w 2)
        rw [one_mul] at h0; exact h0.const_add (v 0)
      exact hlin.mul_const _
    have hw2 : w 2 = 0 := by
      have hEq := hd2_chain.unique hd2_direct
      rw [hw] at hEq
      simp only [PiLp.zero_apply] at hEq
      nlinarith
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-! #### 1.1.2 Smooth Localized Circle Rescaling `circlePinchAngle` & `circlePinchMap` -/

/-- Smooth non-negative bump supported in `[3/8, 3/4] ⊂ (1/4, 1)` used to compensate the integral
of `circlePinchDeriv` so `circlePinchAngle λ s = s` for all `|s| ≥ 1`! -/
def circlePinchBump (s : ℝ) : ℝ :=
  Real.smoothTransition (8 * (s - 3 / 8)) * (1 - Real.smoothTransition (8 * (s - 5 / 8)))

lemma contDiff_circlePinchBump : ContDiff ℝ ∞ circlePinchBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))))

lemma circlePinchBump_nonneg (s : ℝ) : 0 ≤ circlePinchBump s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))

lemma circlePinchBump_zero_of_le {s : ℝ} (hs : s ≤ 3 / 8) : circlePinchBump s = 0 := by
  unfold circlePinchBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma circlePinchBump_zero_of_ge {s : ℝ} (hs : 3 / 4 ≤ s) : circlePinchBump s = 0 := by
  unfold circlePinchBump
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * (s - 5 / 8) by linarith), sub_self, mul_zero]

lemma circlePinchBump_one_of_mem {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ 5 / 8) :
    circlePinchBump s = 1 := by
  unfold circlePinchBump
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * (s - 3 / 8) by linarith),
    Real.smoothTransition.zero_of_nonpos (show 8 * (s - 5 / 8) ≤ 0 by linarith)]
  norm_num

/-- Total mass `I_bump = ∫_0^1 circlePinchBump > 0`. -/
def circlePinchBumpMass : ℝ := ∫ s in (0 : ℝ)..1, circlePinchBump s

lemma circlePinchBumpMass_pos : 0 < circlePinchBumpMass := by
  have hcont : Continuous circlePinchBump := contDiff_circlePinchBump.continuous
  have h1 : ∫ s in (0 : ℝ)..1, circlePinchBump s =
      (∫ s in (0 : ℝ)..(1 / 2 : ℝ), circlePinchBump s) +
      (∫ s in (1 / 2 : ℝ)..(5 / 8 : ℝ), circlePinchBump s) +
      (∫ s in (5 / 8 : ℝ)..1, circlePinchBump s) := by
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2) (5 / 8))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (5 / 8))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (5 / 8) 1)
    linarith
  have hn1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 2 : ℝ), circlePinchBump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => circlePinchBump_nonneg s
  have hn3 : 0 ≤ ∫ s in (5 / 8 : ℝ)..1, circlePinchBump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => circlePinchBump_nonneg s
  have hmid : ∫ s in (1 / 2 : ℝ)..(5 / 8 : ℝ), circlePinchBump s = 1 / 8 := by
    have hcongr : ∫ s in (1 / 2 : ℝ)..(5 / 8 : ℝ), circlePinchBump s =
        ∫ _ in (1 / 2 : ℝ)..(5 / 8 : ℝ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      exact circlePinchBump_one_of_mem hs.1 hs.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  unfold circlePinchBumpMass
  linarith

/-- Smooth cutoff `χ_c(s) = smoothTransition (16 * (s² - 1/16))`: `0` on `|s| ≤ 1/4`, `1` on `|s| ≥ 1/√8`. -/
def circlePinchChi (s : ℝ) : ℝ :=
  Real.smoothTransition (16 * (s ^ 2 - 1 / 16))

lemma contDiff_circlePinchChi : ContDiff ℝ ∞ circlePinchChi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const))

lemma circlePinchChi_zero {s : ℝ} (hs : |s| ≤ 1 / 4) : circlePinchChi s = 0 := by
  unfold circlePinchChi
  have hs2 : s ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma circlePinchChi_one {s : ℝ} (hs : 3 / 8 ≤ |s|) : circlePinchChi s = 1 := by
  unfold circlePinchChi
  have hs2 : 9 / 64 ≤ s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- Integral mass `I_chi = ∫_0^1 (1 - circlePinchChi) > 0`. -/
def circlePinchChiMass : ℝ := ∫ s in (0 : ℝ)..1, (1 - circlePinchChi s)

lemma circlePinchChiMass_nonneg : 0 ≤ circlePinchChiMass :=
  intervalIntegral.integral_nonneg (by norm_num) fun s _ =>
    sub_nonneg.mpr (Real.smoothTransition.le_one _)

/-- Zero-integral perturbation derivative `Δ_pinch(s) = -(1 - χ_c s) + (I_chi / I_bump) * (b(s) + b(-s))`,
linearly scaled by `(1 - λ)` to give `circlePinchDeriv λ s = 1 + (1 - λ) * Δ_pinch s`. -/
def circlePinchDeltaDeriv (s : ℝ) : ℝ :=
  -(1 - circlePinchChi s) + (circlePinchChiMass / circlePinchBumpMass) *
    (circlePinchBump s + circlePinchBump (-s))

lemma contDiff_circlePinchDeltaDeriv : ContDiff ℝ ∞ circlePinchDeltaDeriv :=
  (contDiff_const.sub contDiff_circlePinchChi).neg.add
    (contDiff_const.mul (contDiff_circlePinchBump.add (contDiff_circlePinchBump.comp contDiff_neg)))

lemma circlePinchDeltaDeriv_even (s : ℝ) : circlePinchDeltaDeriv (-s) = circlePinchDeltaDeriv s := by
  unfold circlePinchDeltaDeriv circlePinchChi
  simp [add_comm]

lemma circlePinchDeltaDeriv_eq_neg_one {s : ℝ} (hs : |s| ≤ 1 / 4) :
    circlePinchDeltaDeriv s = -1 := by
  unfold circlePinchDeltaDeriv
  have h1 : circlePinchChi s = 0 := circlePinchChi_zero hs
  have h2 : circlePinchBump s = 0 := circlePinchBump_zero_of_le (by linarith [(abs_le.mp hs).2])
  have h3 : circlePinchBump (-s) = 0 := circlePinchBump_zero_of_le (by linarith [(abs_le.mp hs).1])
  rw [h1, h2, h3]; ring

lemma circlePinchDeltaDeriv_zero_of_ge {s : ℝ} (hs : 3 / 4 ≤ |s|) :
    circlePinchDeltaDeriv s = 0 := by
  unfold circlePinchDeltaDeriv
  have h1 : circlePinchChi s = 1 := circlePinchChi_one (by linarith)
  have h2 : circlePinchBump s + circlePinchBump (-s) = 0 := by
    rcases le_or_gt 0 s with hpos | hneg
    · have hs' : 3 / 4 ≤ s := by rwa [abs_of_nonneg hpos] at hs
      rw [circlePinchBump_zero_of_ge hs', circlePinchBump_zero_of_le (by linarith)]; ring
    · have hs' : 3 / 4 ≤ -s := by rwa [abs_of_neg hneg] at hs
      rw [circlePinchBump_zero_of_le (by linarith), circlePinchBump_zero_of_ge hs']; ring
  rw [h1, h2]; ring

lemma circlePinchDeltaDeriv_ge_neg_one (s : ℝ) : -1 ≤ circlePinchDeltaDeriv s := by
  unfold circlePinchDeltaDeriv
  have h1 : 0 ≤ circlePinchChi s := Real.smoothTransition.nonneg _
  have h2 : 0 ≤ circlePinchChiMass / circlePinchBumpMass :=
    div_nonneg circlePinchChiMass_nonneg circlePinchBumpMass_pos.le
  have h3 : 0 ≤ circlePinchBump s + circlePinchBump (-s) :=
    add_nonneg (circlePinchBump_nonneg s) (circlePinchBump_nonneg (-s))
  nlinarith

/-- Odd `C^∞` angle perturbation `circlePinchDelta s = ∫_0^s circlePinchDeltaDeriv`:
equals `-s` on `|s| ≤ 1/4` and equals `0` on `|s| ≥ 3/4`! -/
def circlePinchDelta (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, circlePinchDeltaDeriv t

lemma hasDerivAt_circlePinchDelta (s : ℝ) :
    HasDerivAt circlePinchDelta (circlePinchDeltaDeriv s) s := by
  have hcont : Continuous circlePinchDeltaDeriv := contDiff_circlePinchDeltaDeriv.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt

lemma contDiff_circlePinchDelta : ContDiff ℝ ∞ circlePinchDelta := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_circlePinchDelta s).continuousAt
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_circlePinchDelta s).differentiableAt, ?_, ?_⟩
    · simp
    · have hEq : deriv circlePinchDelta = circlePinchDeltaDeriv :=
        funext fun s => (hasDerivAt_circlePinchDelta s).deriv
      rw [hEq]
      exact contDiff_circlePinchDeltaDeriv.of_le (WithTop.coe_le_coe.mpr le_top)

lemma circlePinchDelta_eq_neg {s : ℝ} (hs : |s| ≤ 1 / 4) : circlePinchDelta s = -s := by
  unfold circlePinchDelta
  have hcongr : ∫ t in (0 : ℝ)..s, circlePinchDeltaDeriv t = ∫ _ in (0 : ℝ)..s, (-1 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    refine circlePinchDeltaDeriv_eq_neg_one ?_
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [Set.uIcc_of_le hs0] at ht
      rw [abs_of_nonneg ht.1]; exact ht.2.trans (by rwa [abs_of_nonneg hs0] at hs)
    · rw [Set.uIcc_of_ge hs0.le] at ht
      rw [abs_of_nonpos ht.2]; linarith [ht.1, (abs_le.mp hs).1]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring

lemma circlePinchDelta_odd (s : ℝ) : circlePinchDelta (-s) = -circlePinchDelta s := by
  unfold circlePinchDelta
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) circlePinchDeltaDeriv
  simp only [neg_zero] at h1
  have h2 : ∫ x in (0 : ℝ)..s, circlePinchDeltaDeriv (-x) =
      ∫ x in (0 : ℝ)..s, circlePinchDeltaDeriv x :=
    intervalIntegral.integral_congr fun x _ => circlePinchDeltaDeriv_even x
  rw [intervalIntegral.integral_symm (-s) 0, ← h1, h2]

lemma circlePinchDelta_one : circlePinchDelta 1 = 0 := by
  unfold circlePinchDelta circlePinchDeltaDeriv
  have hc1 : Continuous (fun t => -(1 - circlePinchChi t)) :=
    (contDiff_const.sub contDiff_circlePinchChi).neg.continuous
  have hc2 : Continuous (fun t => (circlePinchChiMass / circlePinchBumpMass) *
      (circlePinchBump t + circlePinchBump (-t))) :=
    (contDiff_const.mul (contDiff_circlePinchBump.add
      (contDiff_circlePinchBump.comp contDiff_neg))).continuous
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 1)]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hneg_zero : ∫ t in (0 : ℝ)..1, circlePinchBump (-t) = 0 := by
    have hcongr : ∫ t in (0 : ℝ)..1, circlePinchBump (-t) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact circlePinchBump_zero_of_le (by linarith [ht.1])
    rw [hcongr, intervalIntegral.integral_zero]
  have hcb_neg : Continuous (fun t : ℝ => circlePinchBump (-t)) :=
    contDiff_circlePinchBump.continuous.comp continuous_neg
  rw [intervalIntegral.integral_add (contDiff_circlePinchBump.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (hcb_neg.intervalIntegrable (μ := MeasureTheory.volume) 0 1),
    hneg_zero, add_zero]
  change -circlePinchChiMass + circlePinchChiMass / circlePinchBumpMass * circlePinchBumpMass = 0
  rw [div_mul_cancel₀ _ circlePinchBumpMass_pos.ne']
  ring

lemma circlePinchDelta_zero_of_ge {s : ℝ} (hs : 3 / 4 ≤ |s|) : circlePinchDelta s = 0 := by
  have hpos : ∀ x : ℝ, 3 / 4 ≤ x → circlePinchDelta x = 0 := by
    intro x hx
    have hcont : Continuous circlePinchDeltaDeriv := contDiff_circlePinchDeltaDeriv.continuous
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) x 1)
    have hzero : ∫ t in x..1, circlePinchDeltaDeriv t = 0 := by
      have hcongr : ∫ t in x..1, circlePinchDeltaDeriv t = ∫ _ in x..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        refine circlePinchDeltaDeriv_zero_of_ge ?_
        rcases le_or_gt x 1 with hx1 | hx1
        · rw [Set.uIcc_of_le hx1] at ht; rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
        · rw [Set.uIcc_of_ge hx1.le] at ht; rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
      rw [hcongr, intervalIntegral.integral_zero]
    have h1 : circlePinchDelta 1 = 0 := circlePinchDelta_one
    unfold circlePinchDelta at h1 ⊢
    linarith
  rcases le_or_gt 0 s with h0 | h0
  · exact hpos s (by rwa [abs_of_nonneg h0] at hs)
  · have hneg : circlePinchDelta (-s) = 0 := hpos (-s) (by rwa [abs_of_neg h0] at hs)
    rw [circlePinchDelta_odd] at hneg; linarith

/-- Parametric `C^∞` angle map `circlePinchAngle lam s = s + (1 - lam) * circlePinchDelta s`:
- `circlePinchAngle lam s = lam * s` for `|s| ≤ 1/4`,
- `circlePinchAngle lam s = s` for `|s| ≥ 3/4`,
- `deriv (circlePinchAngle lam) s ≥ lam > 0` everywhere for `lam ∈ (0, 1]`! -/
def circlePinchAngle (lam s : ℝ) : ℝ :=
  s + (1 - lam) * circlePinchDelta s

lemma contDiff_circlePinchAngle : ContDiff ℝ ∞ (fun p : ℝ × ℝ => circlePinchAngle p.1 p.2) :=
  contDiff_snd.add ((contDiff_const.sub contDiff_fst).mul (contDiff_circlePinchDelta.comp contDiff_snd))

lemma hasDerivAt_circlePinchAngle (lam s : ℝ) :
    HasDerivAt (circlePinchAngle lam) (1 + (1 - lam) * circlePinchDeltaDeriv s) s := by
  have h1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
  have h2 : HasDerivAt (fun x : ℝ => (1 - lam) * circlePinchDelta x)
      ((1 - lam) * circlePinchDeltaDeriv s) s := (hasDerivAt_circlePinchDelta s).const_mul (1 - lam)
  exact h1.add h2

lemma circlePinchAngle_deriv_ge {lam : ℝ} (hlam : lam ≤ 1) (s : ℝ) :
    lam ≤ 1 + (1 - lam) * circlePinchDeltaDeriv s := by
  have h1 := circlePinchDeltaDeriv_ge_neg_one s
  nlinarith

lemma circlePinchAngle_strictMono {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    StrictMono (circlePinchAngle lam) :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_circlePinchAngle lam s).deriv]
    exact lt_of_lt_of_le hlam0 (circlePinchAngle_deriv_ge hlam1 s)

lemma circlePinchAngle_eq_mul {lam s : ℝ} (hs : |s| ≤ 1 / 4) :
    circlePinchAngle lam s = lam * s := by
  unfold circlePinchAngle
  rw [circlePinchDelta_eq_neg hs]; ring

lemma circlePinchAngle_eq_self {lam s : ℝ} (hs : 3 / 4 ≤ |s|) :
    circlePinchAngle lam s = s := by
  unfold circlePinchAngle
  rw [circlePinchDelta_zero_of_ge hs]; ring

/-- **Localized `C^∞` Circle Pinching Diffeomorphism `circlePinchMap lam : Euc 2 → Euc 2`**:
On the unit circle `S¹` (and in fact on the open annulus `‖u‖ ∈ (1/2, 3/2)`):
- equals `id` whenever `u 0 ≥ 0` OR `|u 1| ≥ 7/8 * ‖u‖` (hence `= id` on ALL of `torusPuncturedBdry`!),
- equals `rotAngle2D (lam * t) torusAntiE0` on `rotAngle2D t torusAntiE0` for `|t| ≤ 1/4`! -/
def circlePinchMap (lam : ℝ) (u : Euc 2) : Euc 2 :=
  if u 0 < 0 ∧ |u 1| < (7 / 8 : ℝ) * ‖u‖ then
    let s := Real.arcsin (-(u 1 / ‖u‖))
    let s' := circlePinchAngle lam s
    ‖u‖ • WithLp.toLp 2 ![-Real.cos s', -Real.sin s']
  else u

lemma circlePinchMap_eq_id_of_nonneg {lam : ℝ} {u : Euc 2} (hu : 0 ≤ u 0) :
    circlePinchMap lam u = u := by
  unfold circlePinchMap
  exact ite_eq_right fun h => not_lt.mpr hu h.1

lemma circlePinchMap_eq_id_of_abs_ge {lam : ℝ} {u : Euc 2} (hpos : 0 < ‖u‖)
    (hge : (3 / 4 : ℝ) * ‖u‖ ≤ |u 1|) :
    circlePinchMap lam u = u := by
  unfold circlePinchMap
  by_cases hcond : u 0 < 0 ∧ |u 1| < (7 / 8 : ℝ) * ‖u‖
  · rw [ite_eq_left hcond]
    set s := Real.arcsin (-(u 1 / ‖u‖))
    have hdiv_ge : (3 / 4 : ℝ) ≤ |-(u 1 / ‖u‖)| := by
      rw [abs_neg, abs_div, abs_of_pos hpos, le_div_iff₀ hpos]; exact hge
    have hdiv_le : |-(u 1 / ‖u‖)| ≤ 1 := by
      rw [abs_neg, abs_div, abs_of_pos hpos, div_le_one hpos]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
    have hs_ge : 3 / 4 ≤ |s| := by
      have hsin_eq : Real.sin s = -(u 1 / ‖u‖) :=
        Real.sin_arcsin (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2
      have h1 : |Real.sin s| ≤ |s| := Real.abs_sin_le_abs
      rw [hsin_eq] at h1; linarith
    have hs' : circlePinchAngle lam s = s := circlePinchAngle_eq_self hs_ge
    dsimp only
    rw [hs']
    have hsin : Real.sin s = -(u 1 / ‖u‖) :=
      Real.sin_arcsin (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2
    have hcos_nn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = ‖u‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hcos_eq : Real.cos s = -(u 0 / ‖u‖) := by
      have hc2 : (Real.cos s) ^ 2 = (-(u 0 / ‖u‖)) ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq s
        rw [hsin] at hcs
        have hne : ‖u‖ ≠ 0 := hpos.ne'
        field_simp [hne] at hcs ⊢
        nlinarith
      have hnn2 : 0 ≤ -(u 0 / ‖u‖) := by
        have : u 0 / ‖u‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcond.1.le hpos.le
        linarith
      nlinarith
    ext i; fin_cases i
    · simp [hcos_eq]
      field_simp [hpos.ne']
    · simp [hsin]
      field_simp [hpos.ne']
  · exact ite_eq_right hcond

lemma norm_circlePinchMap (lam : ℝ) (u : Euc 2) : ‖circlePinchMap lam u‖ = ‖u‖ := by
  unfold circlePinchMap
  split_ifs with h
  · dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u)]
    have h1 : ‖(WithLp.toLp 2 ![-Real.cos (circlePinchAngle lam (Real.arcsin (-(u 1 / ‖u‖)))),
        -Real.sin (circlePinchAngle lam (Real.arcsin (-(u 1 / ‖u‖))))] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![-Real.cos (circlePinchAngle lam (Real.arcsin (-(u 1 / ‖u‖)))),
          -Real.sin (circlePinchAngle lam (Real.arcsin (-(u 1 / ‖u‖))))] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.cos (circlePinchAngle lam (Real.arcsin (-(u 1 / ‖u‖)))),
          -Real.sin (circlePinchAngle lam (Real.arcsin (-(u 1 / ‖u‖))))] : Euc 2)]
    rw [h1, mul_one]
  · rfl

/-- Exact action of `circlePinchMap lam` on `rotAngle2D t torusAntiE0` for `|t| ≤ 1/4`! -/
lemma circlePinchMap_rotAntiE0 (lam : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    circlePinchMap lam (rotAngle2D t torusAntiE0) = rotAngle2D (lam * t) torusAntiE0 := by
  have hn : ‖rotAngle2D t torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hcos_pos : 0 < Real.cos t := by
    apply Real.cos_pos_of_mem_Ioo
    have := abs_le.mp ht; have hpi := Real.two_le_pi; constructor <;> linarith
  have hsin_lt : |Real.sin t| < 7 / 8 := (Real.abs_sin_le_abs).trans_lt (by linarith)
  have hcond : (rotAngle2D t torusAntiE0) 0 < 0 ∧
      |(rotAngle2D t torusAntiE0) 1| < (7 / 8 : ℝ) * ‖rotAngle2D t torusAntiE0‖ := by
    rw [hn, mul_one, rotAngle2D_torusAntiE0]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
    exact ⟨by linarith, hsin_lt⟩
  unfold circlePinchMap
  rw [ite_eq_left hcond]
  dsimp only
  rw [hn, one_smul, div_one, rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0]
  have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := by simp
  rw [h1, neg_neg]
  have ht_Icc : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have := abs_le.mp ht; have hpi := Real.two_le_pi; constructor <;> linarith
  rw [Real.arcsin_sin ht_Icc.1 ht_Icc.2, circlePinchAngle_eq_mul ht]

/-- `circlePinchMap` is `C^∞` jointly in `(lam, u)` on `ℝ × {u : Euc 2 | 0 < ‖u‖}`! -/
lemma contDiffOn_circlePinchMap :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => circlePinchMap p.1 p.2)
      {p : ℝ × Euc 2 | 0 < ‖p.2‖} := by
  intro ⟨lam₀, u₀⟩ hu₀
  have hpos : 0 < ‖u₀‖ := hu₀
  by_cases h1 : u₀ 0 < 0 ∧ |u₀ 1| < (4 / 5 : ℝ) * ‖u₀‖
  · let U : Set (ℝ × Euc 2) := {p | p.2 0 < 0 ∧ |p.2 1| < (7 / 8 : ℝ) * ‖p.2‖ ∧ 0 < ‖p.2‖}
    have hU_open : IsOpen U :=
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd) continuous_const).inter
      ((isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd).abs)
        (continuous_const.mul continuous_snd.norm)).inter
       (isOpen_lt continuous_const continuous_snd.norm))
    have hmem : (lam₀, u₀) ∈ U := ⟨h1.1, by linarith [h1.2], hpos⟩
    have hcd_formula : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 =>
        ‖p.2‖ • WithLp.toLp 2
          ![-Real.cos (circlePinchAngle p.1 (Real.arcsin (-(p.2 1 / ‖p.2‖)))),
            -Real.sin (circlePinchAngle p.1 (Real.arcsin (-(p.2 1 / ‖p.2‖))))]) (lam₀, u₀) := by
      have hn : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => ‖p.2‖) (lam₀, u₀) :=
        (contDiffAt_norm ℝ (norm_pos_iff.mp hpos)).comp (lam₀, u₀) contDiffAt_snd
      have hu1 : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) (lam₀, u₀) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp (lam₀, u₀) contDiffAt_snd
      have harg : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => -(p.2 1 / ‖p.2‖)) (lam₀, u₀) :=
        (hu1.div hn hpos.ne').neg
      have hval_lt : |-(u₀ 1 / ‖u₀‖)| < 1 := by
        rw [abs_neg, abs_div, abs_of_pos hpos, div_lt_one hpos]; linarith [h1.2]
      have harcsin : ContDiffAt ℝ ∞ Real.arcsin (-(u₀ 1 / ‖u₀‖)) := by
        have hne1 : -(u₀ 1 / ‖u₀‖) ≠ -1 := by linarith [(abs_lt.mp hval_lt).1]
        have hne2 : -(u₀ 1 / ‖u₀‖) ≠ 1 := by linarith [(abs_lt.mp hval_lt).2]
        exact Real.contDiffAt_arcsin hne1 hne2
      have hs : ContDiffAt ℝ ∞ (Real.arcsin ∘ fun p : ℝ × Euc 2 => -(p.2 1 / ‖p.2‖)) (lam₀, u₀) :=
        harcsin.comp (lam₀, u₀) harg
      have hs' : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 =>
          circlePinchAngle p.1 (Real.arcsin (-(p.2 1 / ‖p.2‖)))) (lam₀, u₀) :=
        contDiff_circlePinchAngle.contDiffAt.comp (lam₀, u₀) (contDiffAt_fst.prodMk hs)
      have hpi : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => fun i : Fin 2 =>
          ![-Real.cos (circlePinchAngle p.1 (Real.arcsin (-(p.2 1 / ‖p.2‖)))),
            -Real.sin (circlePinchAngle p.1 (Real.arcsin (-(p.2 1 / ‖p.2‖))))] i) (lam₀, u₀) := by
        refine contDiffAt_pi.mpr fun i => ?_
        fin_cases i
        · exact (Real.contDiff_cos.contDiffAt.comp _ hs').neg
        · exact (Real.contDiff_sin.contDiffAt.comp _ hs').neg
      exact hn.smul ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ hpi)
    refine (hcd_formula.congr_of_eventuallyEq ?_).contDiffWithinAt
    refine Filter.eventually_of_mem (hU_open.mem_nhds hmem) fun p hp => ?_
    unfold circlePinchMap
    exact ite_eq_left ⟨hp.1, hp.2.1⟩
  · have hcase : 0 < u₀ 0 ∨ (3 / 4 : ℝ) * ‖u₀‖ < |u₀ 1| := by
      by_cases hgt : (3 / 4 : ℝ) * ‖u₀‖ < |u₀ 1|
      · exact Or.inr hgt
      · push Not at hgt
        left
        have hge0 : 0 ≤ u₀ 0 := by
          by_contra hlt; push Not at hlt
          exact h1 ⟨hlt, by linarith⟩
        have hsq : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 = ‖u₀‖ ^ 2 := by
          have h := EuclideanSpace.norm_sq_eq u₀; rw [Fin.sum_univ_two] at h
          simpa [Real.norm_eq_abs, sq_abs] using h.symm
        have h1sq : (u₀ 1) ^ 2 ≤ (9 / 16 : ℝ) * ‖u₀‖ ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (u₀ 1)]
        have h0sq : (7 / 16 : ℝ) * ‖u₀‖ ^ 2 ≤ (u₀ 0) ^ 2 := by linarith
        nlinarith [sq_pos_of_pos hpos]
    rcases hcase with h0pos | h1gt
    · let U : Set (ℝ × Euc 2) := {p | 0 < p.2 0}
      have hU_open : IsOpen U :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)
      refine (contDiffAt_snd.congr_of_eventuallyEq ?_).contDiffWithinAt
      exact Filter.eventually_of_mem (hU_open.mem_nhds h0pos) fun p hp =>
        circlePinchMap_eq_id_of_nonneg (le_of_lt hp)
    · let U : Set (ℝ × Euc 2) := {p | 0 < ‖p.2‖ ∧ (3 / 4 : ℝ) * ‖p.2‖ < |p.2 1|}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_lt (continuous_const.mul continuous_snd.norm)
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd).abs))
      refine (contDiffAt_snd.congr_of_eventuallyEq ?_).contDiffWithinAt
      exact Filter.eventually_of_mem (hU_open.mem_nhds ⟨hpos, h1gt⟩) fun p hp =>
        circlePinchMap_eq_id_of_abs_ge hp.1 (le_of_lt hp.2)

lemma circlePinchMap_eq_id_of_torusPuncturedBdry {lam : ℝ} {q : BoundaryS1 × BoundaryS1}
    (hq : q ∈ torusPuncturedBdry) :
    circlePinchMap lam q.1.1 = q.1.1 ∧ circlePinchMap lam q.2.1 = q.2.1 := by
  have hcheck : ∀ θ : BoundaryS1, ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 ≤ 1 / 16 → 0 ≤ (θ : Euc 2) 0 := by
    intro θ hθ
    have hn : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hsq1 : ((θ : Euc 2) 0) ^ 2 + ((θ : Euc 2) 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (θ : Euc 2); rw [Fin.sum_univ_two, hn] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsq2 : ((θ : Euc 2) 0 - 1) ^ 2 + ((θ : Euc 2) 1) ^ 2 ≤ 1 / 16 := by
      have h := EuclideanSpace.norm_sq_eq ((θ : Euc 2) - torusBaseE0); rw [Fin.sum_univ_two] at h
      simp only [PiLp.sub_apply, torusBaseE0, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs] at h
      unfold torusBaseE0 at hθ
      linarith
    linarith
  have hbd : ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 := hq
  exact ⟨circlePinchMap_eq_id_of_nonneg (hcheck q.1 (by nlinarith [sq_nonneg ‖(q.2 : Euc 2) - torusBaseE0‖])),
         circlePinchMap_eq_id_of_nonneg (hcheck q.2 (by nlinarith [sq_nonneg ‖(q.1 : Euc 2) - torusBaseE0‖]))⟩

lemma circlePinchAngle_lt_arcsin_three_quarters {lam s : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    |circlePinchAngle lam s| < Real.arcsin (3 / 4) ↔ |s| < Real.arcsin (3 / 4) := by
  have ha_ge : (3 / 4 : ℝ) ≤ Real.arcsin (3 / 4) := by
    have hsin : Real.sin (3 / 4 : ℝ) ≤ 3 / 4 := by
      have h1 : |Real.sin (3 / 4 : ℝ)| ≤ |(3 / 4 : ℝ)| := Real.abs_sin_le_abs
      rw [abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)] at h1
      exact (le_abs_self _).trans h1
    have hmem : (3 / 4 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have := Real.two_le_pi; constructor <;> linarith
    have h2 := Real.arcsin_le_arcsin hsin
    rwa [Real.arcsin_sin hmem.1 hmem.2] at h2
  have hfix_pos : circlePinchAngle lam (Real.arcsin (3 / 4)) = Real.arcsin (3 / 4) :=
    circlePinchAngle_eq_self (by rwa [abs_of_nonneg (by linarith)])
  have hfix_neg : circlePinchAngle lam (-Real.arcsin (3 / 4)) = -Real.arcsin (3 / 4) :=
    circlePinchAngle_eq_self (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact ha_ge)
  have hsm := circlePinchAngle_strictMono hlam0 hlam1
  rw [abs_lt, abs_lt]
  constructor
  · rintro ⟨hlo, hhi⟩
    rw [← hfix_neg] at hlo; rw [← hfix_pos] at hhi
    exact ⟨hsm.lt_iff_lt.mp hlo, hsm.lt_iff_lt.mp hhi⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by rw [← hfix_neg]; exact hsm hlo, by rw [← hfix_pos]; exact hsm hhi⟩

lemma circlePinchMap_mem_active_iff {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {u : Euc 2} (hu : ‖u‖ = 1) :
    ((circlePinchMap lam u) 0 < 0 ∧ |(circlePinchMap lam u) 1| < 3 / 4) ↔
    (u 0 < 0 ∧ |u 1| < 3 / 4) := by
  by_cases hcond : u 0 < 0 ∧ |u 1| < 3 / 4
  · refine ⟨fun _ => hcond, fun _ => ?_⟩
    have hcond' : u 0 < 0 ∧ |u 1| < (7 / 8 : ℝ) * ‖u‖ := ⟨hcond.1, by rw [hu]; linarith⟩
    have hval : circlePinchMap lam u =
        WithLp.toLp 2 ![-Real.cos (circlePinchAngle lam (Real.arcsin (-u 1))),
          -Real.sin (circlePinchAngle lam (Real.arcsin (-u 1)))] := by
      unfold circlePinchMap; rw [ite_eq_left hcond']; simp [hu]
    set s := Real.arcsin (-u 1)
    have hs_lt : |s| < Real.arcsin (3 / 4) := by
      have h1 : -u 1 < 3 / 4 := by linarith [(abs_lt.mp hcond.2).1]
      have h2 : -(3 / 4 : ℝ) < -u 1 := by linarith [(abs_lt.mp hcond.2).2]
      rw [abs_lt]
      refine ⟨?_, ?_⟩
      · rw [← Real.arcsin_neg]
        exact Real.arcsin_lt_arcsin (by norm_num) h2 (by linarith)
      · exact Real.arcsin_lt_arcsin (by linarith) h1 (by norm_num)
    have hs'_lt : |circlePinchAngle lam s| < Real.arcsin (3 / 4) :=
      (circlePinchAngle_lt_arcsin_three_quarters hlam0 hlam1).mpr hs_lt
    have ha_lt_pi2 : Real.arcsin (3 / 4) < Real.pi / 2 := by
      have h1 := Real.arcsin_lt_arcsin (by norm_num) (show (3 / 4 : ℝ) < 1 by norm_num) le_rfl
      rwa [Real.arcsin_one] at h1
    have hcos_pos : 0 < Real.cos (circlePinchAngle lam s) := by
      apply Real.cos_pos_of_mem_Ioo
      have := abs_lt.mp hs'_lt; constructor <;> linarith
    have hsin_lt : |Real.sin (circlePinchAngle lam s)| < 3 / 4 := by
      rw [abs_lt]
      have hI1 : circlePinchAngle lam s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        have := abs_lt.mp hs'_lt; constructor <;> linarith
      have hI2 : Real.arcsin (3 / 4) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hI3 : -Real.arcsin (3 / 4) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hI2.2], by linarith [hI2.1]⟩
      have hlo := Real.strictMonoOn_sin hI3 hI1 (abs_lt.mp hs'_lt).1
      have hhi := Real.strictMonoOn_sin hI1 hI2 (abs_lt.mp hs'_lt).2
      rw [Real.sin_neg, Real.sin_arcsin (by norm_num) (by norm_num)] at hlo
      rw [Real.sin_arcsin (by norm_num) (by norm_num)] at hhi
      exact ⟨hlo, hhi⟩
    rw [hval]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
    exact ⟨by linarith, hsin_lt⟩
  · have hfix : circlePinchMap lam u = u := by
      by_cases h0 : 0 ≤ u 0
      · exact circlePinchMap_eq_id_of_nonneg h0
      · push Not at h0
        have hge : (3 / 4 : ℝ) ≤ |u 1| := by
          by_contra hlt; push Not at hlt; exact hcond ⟨h0, hlt⟩
        exact circlePinchMap_eq_id_of_abs_ge (by linarith) (by rw [hu, mul_one]; exact hge)
    rw [hfix]

lemma circlePinchMap_injOn_sphere {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    Set.InjOn (circlePinchMap lam) {u : Euc 2 | ‖u‖ = 1} := by
  intro u₁ hu₁ u₂ hu₂ hEq
  change ‖u₁‖ = 1 at hu₁
  change ‖u₂‖ = 1 at hu₂
  by_cases h1 : u₁ 0 < 0 ∧ |u₁ 1| < 3 / 4
  · have h2 : u₂ 0 < 0 ∧ |u₂ 1| < 3 / 4 := by
      rw [← circlePinchMap_mem_active_iff hlam0 hlam1 hu₂, ← hEq,
        circlePinchMap_mem_active_iff hlam0 hlam1 hu₁]
      exact h1
    have hv1 : circlePinchMap lam u₁ =
        WithLp.toLp 2 ![-Real.cos (circlePinchAngle lam (Real.arcsin (-u₁ 1))),
          -Real.sin (circlePinchAngle lam (Real.arcsin (-u₁ 1)))] := by
      unfold circlePinchMap; rw [ite_eq_left ⟨h1.1, by rw [hu₁]; linarith [h1.2]⟩]; simp [hu₁]
    have hv2 : circlePinchMap lam u₂ =
        WithLp.toLp 2 ![-Real.cos (circlePinchAngle lam (Real.arcsin (-u₂ 1))),
          -Real.sin (circlePinchAngle lam (Real.arcsin (-u₂ 1)))] := by
      unfold circlePinchMap; rw [ite_eq_left ⟨h2.1, by rw [hu₂]; linarith [h2.2]⟩]; simp [hu₂]
    have hsin_eq : Real.sin (circlePinchAngle lam (Real.arcsin (-u₁ 1))) =
        Real.sin (circlePinchAngle lam (Real.arcsin (-u₂ 1))) := by
      have hc := congrArg (fun w : Euc 2 => w 1) (hv1.symm.trans (hEq.trans hv2))
      simpa [Real.arcsin_neg] using hc
    have hmemIcc : ∀ u : Euc 2, |u 1| < 3 / 4 →
        circlePinchAngle lam (Real.arcsin (-u 1)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      intro u hu
      have hs_lt : |Real.arcsin (-u 1)| < Real.arcsin (3 / 4) := by
        rw [abs_lt]
        refine ⟨?_, ?_⟩
        · rw [← Real.arcsin_neg]
          exact Real.arcsin_lt_arcsin (by norm_num) (by linarith [(abs_lt.mp hu).2]) (by linarith [(abs_lt.mp hu).1])
        · exact Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hu).2]) (by linarith [(abs_lt.mp hu).1]) (by norm_num)
      have hs'_lt := (circlePinchAngle_lt_arcsin_three_quarters hlam0 hlam1).mpr hs_lt
      have ha_lt : Real.arcsin (3 / 4) < Real.pi / 2 := by
        have := Real.arcsin_lt_arcsin (by norm_num) (show (3 / 4 : ℝ) < 1 by norm_num) le_rfl
        rwa [Real.arcsin_one] at this
      have := abs_lt.mp hs'_lt; constructor <;> linarith
    have hang_eq : circlePinchAngle lam (Real.arcsin (-u₁ 1)) = circlePinchAngle lam (Real.arcsin (-u₂ 1)) :=
      Real.injOn_sin (hmemIcc u₁ h1.2) (hmemIcc u₂ h2.2) hsin_eq
    have harcsin_eq : Real.arcsin (-u₁ 1) = Real.arcsin (-u₂ 1) :=
      (circlePinchAngle_strictMono hlam0 hlam1).injective hang_eq
    have hu1_eq : u₁ 1 = u₂ 1 := by
      have h1le : -1 ≤ -u₁ 1 ∧ -u₁ 1 ≤ 1 := by have := abs_lt.mp h1.2; constructor <;> linarith
      have h2le : -1 ≤ -u₂ 1 ∧ -u₂ 1 ≤ 1 := by have := abs_lt.mp h2.2; constructor <;> linarith
      have := congrArg Real.sin harcsin_eq
      rw [Real.sin_arcsin h1le.1 h1le.2, Real.sin_arcsin h2le.1 h2le.2] at this
      linarith
    have hu0_eq : u₁ 0 = u₂ 0 := by
      have hsq1 : (u₁ 0) ^ 2 + (u₁ 1) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq u₁; rw [Fin.sum_univ_two, hu₁] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hsq2 : (u₂ 0) ^ 2 + (u₂ 1) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq u₂; rw [Fin.sum_univ_two, hu₂] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hsq_eq : (u₁ 0) ^ 2 = (u₂ 0) ^ 2 := by rw [hu1_eq] at hsq1; linarith
      nlinarith [h1.1, h2.1]
    ext i; fin_cases i
    · exact hu0_eq
    · exact hu1_eq
  · have h2 : ¬ (u₂ 0 < 0 ∧ |u₂ 1| < 3 / 4) := by
      intro h2'
      apply h1
      rw [← circlePinchMap_mem_active_iff hlam0 hlam1 hu₁, hEq,
        circlePinchMap_mem_active_iff hlam0 hlam1 hu₂]
      exact h2'
    have hfix : ∀ u : Euc 2, ‖u‖ = 1 → ¬ (u 0 < 0 ∧ |u 1| < 3 / 4) → circlePinchMap lam u = u := by
      intro u hu hnot
      by_cases h0 : 0 ≤ u 0
      · exact circlePinchMap_eq_id_of_nonneg h0
      · push Not at h0
        have hge : (3 / 4 : ℝ) ≤ |u 1| := by
          by_contra hlt; push Not at hlt; exact hnot ⟨h0, hlt⟩
        exact circlePinchMap_eq_id_of_abs_ge (by linarith) (by rw [hu, mul_one]; exact hge)
    rw [hfix u₁ hu₁ h1, hfix u₂ hu₂ h2] at hEq
    exact hEq

/-- `circlePinchMap lam` maps `torusPunctured2D` into `torusPunctured2D` and `torusPuncturedInt2D`
into `torusPuncturedInt2D` (fixing the entire `u 0 ≥ 0` right half-circle pointwise!). -/
lemma circlePinchMap_preserves_punctured_dist {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {u : Euc 2} (hu : ‖u‖ = 1) :
    (u 0 ≥ 0 → ‖circlePinchMap lam u - torusBaseE0‖ ^ 2 = ‖u - torusBaseE0‖ ^ 2) ∧
    (u 0 < 0 → 1 ≤ ‖circlePinchMap lam u - torusBaseE0‖ ^ 2) := by
  constructor
  · intro hge; rw [circlePinchMap_eq_id_of_nonneg hge]
  · intro hlt
    have h0_le : (circlePinchMap lam u) 0 ≤ 0 := by
      by_cases ha : |u 1| < 3 / 4
      · exact ((circlePinchMap_mem_active_iff hlam0 hlam1 hu).mpr ⟨hlt, ha⟩).1.le
      · rw [circlePinchMap_eq_id_of_abs_ge (by linarith) (by rw [hu, mul_one]; exact not_lt.mp ha)]
        exact hlt.le
    have hn : ‖circlePinchMap lam u‖ = 1 := by rw [norm_circlePinchMap, hu]
    have hsq1 : ((circlePinchMap lam u) 0) ^ 2 + ((circlePinchMap lam u) 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (circlePinchMap lam u); rw [Fin.sum_univ_two, hn] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsq2 : ‖circlePinchMap lam u - torusBaseE0‖ ^ 2 =
        ((circlePinchMap lam u) 0 - 1) ^ 2 + ((circlePinchMap lam u) 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [torusBaseE0, Real.norm_eq_abs, sq_abs]
    rw [hsq2]; nlinarith

/-! #### 1.1.3 Full 4D Torus Normal-Strip Embedding `torusStripMap α ρ : Euc4 → Euc4` -/

/-- Smooth `v₀`-gated pinching scale for `φ` (equals `ρ` when `v₀ ≥ 1/2` at `basisA`, `1` when `v₀ ≤ 0` at `basisB`). -/
def phiPinchScale (ρ : ℝ) (v : Euc 2) : ℝ :=
  1 - Real.smoothTransition (2 * v 0) * (1 - ρ)

/-- Smooth `v₀`-gated pinching scale for `θ` (equals `ρ` when `v₀ ≤ -1/2` at `basisB`, `1` when `v₀ ≥ 0` at `basisA`). -/
def thetaPinchScale (ρ : ℝ) (v : Euc 2) : ℝ :=
  1 - Real.smoothTransition (-2 * v 0) * (1 - ρ)

lemma phiPinchScale_bounds {ρ : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (v : Euc 2) :
    ρ ≤ phiPinchScale ρ v ∧ phiPinchScale ρ v ≤ 1 := by
  unfold phiPinchScale
  have h0 := Real.smoothTransition.nonneg (2 * v 0)
  have h1 := Real.smoothTransition.le_one (2 * v 0)
  constructor <;> nlinarith

lemma thetaPinchScale_bounds {ρ : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (v : Euc 2) :
    ρ ≤ thetaPinchScale ρ v ∧ thetaPinchScale ρ v ≤ 1 := by
  unfold thetaPinchScale
  have h0 := Real.smoothTransition.nonneg (-2 * v 0)
  have h1 := Real.smoothTransition.le_one (-2 * v 0)
  constructor <;> nlinarith

lemma phiPinchScale_eq_rho {ρ : ℝ} {v : Euc 2} (hv : 1 / 2 ≤ v 0) : phiPinchScale ρ v = ρ := by
  unfold phiPinchScale
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma phiPinchScale_eq_one {ρ : ℝ} {v : Euc 2} (hv : v 0 ≤ 0) : phiPinchScale ρ v = 1 := by
  unfold phiPinchScale
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma thetaPinchScale_eq_rho {ρ : ℝ} {v : Euc 2} (hv : v 0 ≤ -(1 / 2)) : thetaPinchScale ρ v = ρ := by
  unfold thetaPinchScale
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma thetaPinchScale_eq_one {ρ : ℝ} {v : Euc 2} (hv : 0 ≤ v 0) : thetaPinchScale ρ v = 1 := by
  unfold thetaPinchScale
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

/-- **Full 4D Torus Normal-Strip Embedding (`torusStripMap α ρ : Euc4 → Euc4`)**:
Defined on `torusThickOpenDom` by applying `normalStripMap α ρ` to the normal coordinate `v`
and the `v₀`-gated localized circle pinchers to `θ` (at `basisB`) and `φ` (at `basisA`)! -/
def torusStripMap (α ρ : ℝ) (z : Euc4) : Euc4 :=
  let θ := torusThickInvTheta z
  let φ := torusThickInvPhi z
  let v := torusThickInvV z
  torusThickMap
    (circlePinchMap (thetaPinchScale ρ v) θ)
    (circlePinchMap (phiPinchScale ρ v) φ)
    (normalStripMap α ρ v)

lemma torusStripMap_on_thick {α ρ : ℝ} {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    torusStripMap α ρ (torusThickMap θ φ v) =
      torusThickMap
        (circlePinchMap (thetaPinchScale ρ v) θ)
        (circlePinchMap (phiPinchScale ρ v) φ)
        (normalStripMap α ρ v) := by
  obtain ⟨h1, h2, h3⟩ := torusThickInv_leftInverse hθ hφ hv
  simp only [torusStripMap, h1, h2, h3]

lemma contDiffOn_torusStripMap (α ρ : ℝ) :
    ContDiffOn ℝ ∞ (torusStripMap α ρ) torusThickOpenDom := by
  unfold torusStripMap
  have hinv := contDiffOn_torusThickInv
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom :=
    contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom :=
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hlamθ : ContDiffOn ℝ ∞ (fun z => thetaPinchScale ρ (torusThickInvV z)) torusThickOpenDom := by
    have hcd : ContDiff ℝ ∞ (thetaPinchScale ρ) :=
      contDiff_const.sub ((Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul contDiff_const)
    exact hcd.comp_contDiffOn hv
  have hlamφ : ContDiffOn ℝ ∞ (fun z => phiPinchScale ρ (torusThickInvV z)) torusThickOpenDom := by
    have hcd : ContDiff ℝ ∞ (phiPinchScale ρ) :=
      contDiff_const.sub ((Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul contDiff_const)
    exact hcd.comp_contDiffOn hv
  have hθ_pos : ∀ z ∈ torusThickOpenDom, 0 < ‖torusThickInvTheta z‖ := fun z hz => by
    unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hz.1]),
      inv_mul_cancel₀ (by linarith [hz.1])]
    norm_num
  have hφ_pos : ∀ z ∈ torusThickOpenDom, 0 < ‖torusThickInvPhi z‖ := fun z hz => by
    unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hz.2.2.1]),
      inv_mul_cancel₀ (by linarith [hz.2.2.1])]
    norm_num
  have hθ' : ContDiffOn ℝ ∞ (fun z => circlePinchMap (thetaPinchScale ρ (torusThickInvV z))
      (torusThickInvTheta z)) torusThickOpenDom :=
    contDiffOn_circlePinchMap.comp (hlamθ.prodMk hθ) fun z hz => hθ_pos z hz
  have hφ' : ContDiffOn ℝ ∞ (fun z => circlePinchMap (phiPinchScale ρ (torusThickInvV z))
      (torusThickInvPhi z)) torusThickOpenDom :=
    contDiffOn_circlePinchMap.comp (hlamφ.prodMk hφ) fun z hz => hφ_pos z hz
  have hv' : ContDiffOn ℝ ∞ (fun z => normalStripMap α ρ (torusThickInvV z)) torusThickOpenDom :=
    (contDiff_normalStripMap α ρ).comp_contDiffOn hv
  have hv'0 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (normalStripMap α ρ (torusThickInvV z)) 0)
      torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv'))
  have hv'1 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (normalStripMap α ρ (torusThickInvV z)) 1)
      torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv'))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hv'0.smul hθ').prodMk (hv'1.smul hφ'))

/-- Exact action of `torusStripMap α ρ` on `torusBasisAMap`:
maps `torusBasisAMap (θ, w)` onto `torusBasisAMap (θ, (ρ w₀, 8 α + ρ w₁))`! -/
lemma torusStripMap_basisA {α ρ : ℝ} (_hα : |α| ≤ 1 / 16) (_hρ0 : 0 < ρ) (_hρ : ρ ≤ 1 / 32)
    (p : attachingRegion) :
    torusStripMap α ρ (torusBasisAMap p) =
      torusThickMap
        p.1.1.1
        (rotAngle2D ((1 / 8 : ℝ) * (ρ * (p.1.2 : Euc 2) 0)) torusAntiE0)
        (rotAngle2D ((1 / 8 : ℝ) * (8 * α + ρ * (p.1.2 : Euc 2) 1)) torusBaseE0) := by
  have hθ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ ≤ 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hw1 : |(p.1.2 : Euc 2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have ht0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have ht1 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 1| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hv0_ge : 1 / 2 ≤ (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 0 := by
    rw [rotAngle2D_torusBaseE0]
    simp only [Matrix.cons_val_zero]
    have hcos : 1 - ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) ^ 2 / 2 ≤
        Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) :=
      Real.one_sub_sq_div_two_le_cos
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1)]
    linarith
  unfold torusBasisAMap
  rw [torusStripMap_on_thick hθ hφ hv]
  rw [thetaPinchScale_eq_one (by linarith), phiPinchScale_eq_rho hv0_ge]
  have hθ_id : circlePinchMap 1 (p.1.1 : Euc 2) = p.1.1.1 := by
    unfold circlePinchMap
    split_ifs with hc
    · dsimp only
      have hs' : circlePinchAngle 1 (Real.arcsin (-((p.1.1 : Euc 2) 1 / ‖(p.1.1 : Euc 2)‖))) =
          Real.arcsin (-((p.1.1 : Euc 2) 1 / ‖(p.1.1 : Euc 2)‖)) := by
        unfold circlePinchAngle; ring
      rw [hs', hθ, one_smul, div_one]
      set s := Real.arcsin (-(p.1.1 : Euc 2) 1)
      have h1le : -1 ≤ -(p.1.1 : Euc 2) 1 ∧ -(p.1.1 : Euc 2) 1 ≤ 1 := by
        have ha : |(p.1.1 : Euc 2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.1 : Euc 2) 1).trans hθ.le
        have := abs_le.mp ha; constructor <;> linarith
      have hsin : Real.sin s = -(p.1.1 : Euc 2) 1 := Real.sin_arcsin h1le.1 h1le.2
      have hcos_nn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc
        ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hsq : ((p.1.1 : Euc 2) 0) ^ 2 + ((p.1.1 : Euc 2) 1) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (p.1.1 : Euc 2); rw [Fin.sum_univ_two, hθ] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hcos_eq : Real.cos s = -(p.1.1 : Euc 2) 0 := by
        have hcs := Real.cos_sq_add_sin_sq s
        rw [hsin] at hcs
        nlinarith [hc.1]
      ext i; fin_cases i <;> simp [hcos_eq, hsin]
    · rfl
  rw [hθ_id, circlePinchMap_rotAntiE0 ρ ht0, normalStripMap_rotBaseE0 α ρ ht1]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Exact action of `torusStripMap α ρ` on `torusBasisBMap`:
maps `torusBasisBMap (φ, w)` onto `torusBasisBMap (φ, (ρ w₀, -8 α + ρ w₁))`! -/
lemma torusStripMap_basisB {α ρ : ℝ} (_hα : |α| ≤ 1 / 16) (_hρ0 : 0 < ρ) (_hρ : ρ ≤ 1 / 32)
    (p : attachingRegion) :
    torusStripMap α ρ (torusBasisBMap p) =
      torusThickMap
        (rotAngle2D ((1 / 8 : ℝ) * (ρ * (p.1.2 : Euc 2) 0)) torusAntiE0)
        p.1.1.1
        (rotAngle2D ((1 / 8 : ℝ) * (-(8 * α) + ρ * (p.1.2 : Euc 2) 1)) torusAntiE0) := by
  have hφ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ ≤ 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hw1 : |(p.1.2 : Euc 2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have ht0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have ht1 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 1| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hv0_le : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) 0 ≤ -(1 / 2) := by
    rw [rotAngle2D_torusAntiE0]
    simp only [Matrix.cons_val_zero]
    have hcos : 1 - ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) ^ 2 / 2 ≤
        Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) :=
      Real.one_sub_sq_div_two_le_cos
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1)]
    linarith
  unfold torusBasisBMap
  rw [torusStripMap_on_thick hθ hφ hv]
  rw [thetaPinchScale_eq_rho hv0_le, phiPinchScale_eq_one (by linarith)]
  have hφ_id : circlePinchMap 1 (p.1.1 : Euc 2) = p.1.1.1 := by
    unfold circlePinchMap
    split_ifs with hc
    · dsimp only
      have hs' : circlePinchAngle 1 (Real.arcsin (-((p.1.1 : Euc 2) 1 / ‖(p.1.1 : Euc 2)‖))) =
          Real.arcsin (-((p.1.1 : Euc 2) 1 / ‖(p.1.1 : Euc 2)‖)) := by
        unfold circlePinchAngle; ring
      rw [hs', hφ, one_smul, div_one]
      set s := Real.arcsin (-(p.1.1 : Euc 2) 1)
      have h1le : -1 ≤ -(p.1.1 : Euc 2) 1 ∧ -(p.1.1 : Euc 2) 1 ≤ 1 := by
        have ha : |(p.1.1 : Euc 2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.1 : Euc 2) 1).trans hφ.le
        have := abs_le.mp ha; constructor <;> linarith
      have hsin : Real.sin s = -(p.1.1 : Euc 2) 1 := Real.sin_arcsin h1le.1 h1le.2
      have hcos_nn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc
        ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hsq : ((p.1.1 : Euc 2) 0) ^ 2 + ((p.1.1 : Euc 2) 1) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (p.1.1 : Euc 2); rw [Fin.sum_univ_two, hφ] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hcos_eq : Real.cos s = -(p.1.1 : Euc 2) 0 := by
        have hcs := Real.cos_sq_add_sin_sq s
        rw [hsin] at hcs
        nlinarith [hc.1]
      ext i; fin_cases i <;> simp [hcos_eq, hsin]
    · rfl
  rw [hφ_id, circlePinchMap_rotAntiE0 ρ ht0, normalStripMap_rotAntiE0 α ρ ht1]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- `torusStripMap α ρ` maps `torusThickOpenDom ∩ {|v 0| ≤ 5/4 ∧ |v 1| ≤ 5/4}` into `torusThickOpenDom`! -/
lemma torusStripMap_mem_openDom {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ torusThickOpenDom) (hv : |(torusThickInvV z) 1| ≤ 5 / 4)
    (hv0 : |(torusThickInvV z) 0| ≤ 5 / 4) :
    torusStripMap α ρ z ∈ torusThickOpenDom := by
  have hθn : ‖torusThickInvTheta z‖ = 1 := by
    unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hz.1]),
      inv_mul_cancel₀ (by linarith [hz.1])]
  have hφn : ‖torusThickInvPhi z‖ = 1 := by
    unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hz.2.2.1]),
      inv_mul_cancel₀ (by linarith [hz.2.2.1])]
  have hv'_b : ‖normalStripMap α ρ (torusThickInvV z)‖ < 2 := by
    set v := torusThickInvV z
    have hang := normalStripMap_angle_bound hα hρ0 hρ (y := v 1) (by linarith)
    have hh := stripDeriv_bounds (v 1)
    have h0 : |(normalStripMap α ρ v) 0| ≤ (5 / 4 : ℝ) * Real.sqrt 2 := by
      simp only [normalStripMap, WithLp.ofLp_toLp, Matrix.cons_val_zero, abs_mul]
      have h1 : |Real.cos (α + ρ * stripAngle (v 1))| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |stripDeriv (v 1)| ≤ Real.sqrt 2 := by
        rw [abs_of_pos (by linarith [hh.1])]; exact hh.2
      have hm : |v 0| * |Real.cos (α + ρ * stripAngle (v 1))| ≤ 5 / 4 := by
        nlinarith [abs_nonneg (v 0), abs_nonneg (Real.cos (α + ρ * stripAngle (v 1)))]
      nlinarith [abs_nonneg (v 0 * Real.cos (α + ρ * stripAngle (v 1))), abs_nonneg (stripDeriv (v 1))]
    have h1 : |(normalStripMap α ρ v) 1| < 1 / 4 := by
      simp only [normalStripMap, WithLp.ofLp_toLp, Matrix.cons_val_one]
      exact (Real.abs_sin_le_abs).trans_lt hang
    have hsq : ‖normalStripMap α ρ v‖ ^ 2 < 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have ha : (normalStripMap α ρ v 0) ^ 2 ≤ 50 / 16 := by
        rw [← sq_abs]
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [abs_nonneg (normalStripMap α ρ v 0), Real.sqrt_nonneg 2]
      have hb : (normalStripMap α ρ v 1) ^ 2 < 1 / 16 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (normalStripMap α ρ v 1)]
      linarith
    nlinarith [norm_nonneg (normalStripMap α ρ v)]
  have hv0' : |(normalStripMap α ρ (torusThickInvV z)) 0| < 2 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (normalStripMap α ρ (torusThickInvV z)) 0).trans_lt hv'_b
  have hv1' : |(normalStripMap α ρ (torusThickInvV z)) 1| < 2 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (normalStripMap α ρ (torusThickInvV z)) 1).trans_lt hv'_b
  have hθ'n : ‖circlePinchMap (thetaPinchScale ρ (torusThickInvV z)) (torusThickInvTheta z)‖ = 1 := by
    rw [norm_circlePinchMap, hθn]
  have hφ'n : ‖circlePinchMap (phiPinchScale ρ (torusThickInvV z)) (torusThickInvPhi z)‖ = 1 := by
    rw [norm_circlePinchMap, hφn]
  unfold torusThickOpenDom torusStripMap torusThickMap
  simp only [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ'n, hφ'n,
    mul_one]
  have h1 := abs_lt.mp hv0'
  have h2 := abs_lt.mp hv1'
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma torusStripMap_maps_modelPuncturedTorus4D {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    torusStripMap α ρ '' modelPuncturedTorus4D ⊆ modelPuncturedTorus4D := by
  rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩, rfl⟩
  have hθ : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hφ : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
  have hv : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  rw [torusStripMap_on_thick hθ hφ hv]
  have hlamθ := thetaPinchScale_bounds hρ0 (by linarith) v.1
  have hlamφ := phiPinchScale_bounds hρ0 (by linarith) v.1
  let θ' : BoundaryS1 := ⟨circlePinchMap (thetaPinchScale ρ v.1) θ.1,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_circlePinchMap, hθ])⟩
  let φ' : BoundaryS1 := ⟨circlePinchMap (phiPinchScale ρ v.1) φ.1,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_circlePinchMap, hφ])⟩
  let v' : ClosedD2 := ⟨normalStripMap α ρ v.1,
    mem_closedBall_zero_iff.mpr (normalStripMap_maps_closedD2 hα hρ0 hρ hv)⟩
  refine ⟨((θ', φ'), v'), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖(θ' : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ' : Euc 2) - torusBaseE0‖ ^ 2
  have hp1 := circlePinchMap_preserves_punctured_dist (lt_of_lt_of_le hρ0 hlamθ.1) hlamθ.2 hθ
  have hp2 := circlePinchMap_preserves_punctured_dist (lt_of_lt_of_le hρ0 hlamφ.1) hlamφ.2 hφ
  have hq' : (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 := hq
  by_cases h1 : 0 ≤ (θ : Euc 2) 0
  · by_cases h2 : 0 ≤ (φ : Euc 2) 0
    · rw [hp1.1 h1, hp2.1 h2]; exact hq'
    · push Not at h2; nlinarith [hp2.2 h2, sq_nonneg ‖(θ' : Euc 2) - torusBaseE0‖]
  · push Not at h1; nlinarith [hp1.2 h1, sq_nonneg ‖(φ' : Euc 2) - torusBaseE0‖]

lemma torusStripMap_maps_modelPuncturedTorus4DInt {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    torusStripMap α ρ '' modelPuncturedTorus4DInt ⊆ modelPuncturedTorus4DInt := by
  rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hvint⟩, rfl⟩, rfl⟩
  have hθ : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hφ : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
  have hvlt : ‖(v : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hvint
  rw [torusStripMap_on_thick hθ hφ hvlt.le]
  have hlamθ := thetaPinchScale_bounds hρ0 (by linarith) v.1
  have hlamφ := phiPinchScale_bounds hρ0 (by linarith) v.1
  let θ' : BoundaryS1 := ⟨circlePinchMap (thetaPinchScale ρ v.1) θ.1,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_circlePinchMap, hθ])⟩
  let φ' : BoundaryS1 := ⟨circlePinchMap (phiPinchScale ρ v.1) φ.1,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_circlePinchMap, hφ])⟩
  let v' : ClosedD2 := ⟨normalStripMap α ρ v.1,
    mem_closedBall_zero_iff.mpr (normalStripMap_maps_closedD2 hα hρ0 hρ hvlt.le)⟩
  refine ⟨((θ', φ'), v'), ⟨?_, mem_ball_zero_iff.mpr (normalStripMap_maps_openD2 hα hρ0 hρ hvlt)⟩, rfl⟩
  change (1 / 16 : ℝ) < ‖(θ' : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ' : Euc 2) - torusBaseE0‖ ^ 2
  have hp1 := circlePinchMap_preserves_punctured_dist (lt_of_lt_of_le hρ0 hlamθ.1) hlamθ.2 hθ
  have hp2 := circlePinchMap_preserves_punctured_dist (lt_of_lt_of_le hρ0 hlamφ.1) hlamφ.2 hφ
  have hq' : (1 / 16 : ℝ) < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 := hq
  by_cases h1 : 0 ≤ (θ : Euc 2) 0
  · by_cases h2 : 0 ≤ (φ : Euc 2) 0
    · rw [hp1.1 h1, hp2.1 h2]; exact hq'
    · push Not at h2; nlinarith [hp2.2 h2, sq_nonneg ‖(θ' : Euc 2) - torusBaseE0‖]
  · push Not at h1; nlinarith [hp1.2 h1, sq_nonneg ‖(φ' : Euc 2) - torusBaseE0‖]

/-- Exact seam gluing: on `torusPuncturedBdry`, `torusStripMap α ρ` acts as `normalStripMap α ρ`
strictly on the normal fiber `v` while fixing `(q.1, q.2)` pointwise! -/
lemma torusStripMap_seam {α ρ : ℝ} {q : BoundaryS1 × BoundaryS1} (hq : q ∈ torusPuncturedBdry)
    {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    torusStripMap α ρ (torusThickMap q.1.1 q.2.1 v) =
      torusThickMap q.1.1 q.2.1 (normalStripMap α ρ v) := by
  have hθ : ‖(q.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
  have hφ : ‖(q.2 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.2
  rw [torusStripMap_on_thick hθ hφ hv,
    (circlePinchMap_eq_id_of_torusPuncturedBdry hq).1,
    (circlePinchMap_eq_id_of_torusPuncturedBdry hq).2]

/-- Injectivity of `torusStripMap α ρ` on `modelPuncturedTorus4D`! -/
lemma torusStripMap_injOn {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Set.InjOn (torusStripMap α ρ) modelPuncturedTorus4D := by
  rintro _ ⟨⟨⟨θ₁, φ₁⟩, v₁⟩, -, rfl⟩ _ ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, -, rfl⟩ hEq
  have hθ₁ : ‖(θ₁ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₁.2
  have hφ₁ : ‖(φ₁ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ₁.2
  have hv₁ : ‖(v₁ : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v₁.2
  have hθ₂ : ‖(θ₂ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₂.2
  have hφ₂ : ‖(φ₂ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ₂.2
  have hv₂ : ‖(v₂ : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
  rw [torusStripMap_on_thick hθ₁ hφ₁ hv₁, torusStripMap_on_thick hθ₂ hφ₂ hv₂] at hEq
  have hinv1 := torusThickInv_leftInverse
    (by rw [norm_circlePinchMap, hθ₁] : ‖circlePinchMap (thetaPinchScale ρ v₁.1) θ₁.1‖ = 1)
    (by rw [norm_circlePinchMap, hφ₁] : ‖circlePinchMap (phiPinchScale ρ v₁.1) φ₁.1‖ = 1)
    (normalStripMap_maps_closedD2 hα hρ0 hρ hv₁)
  have hinv2 := torusThickInv_leftInverse
    (by rw [norm_circlePinchMap, hθ₂] : ‖circlePinchMap (thetaPinchScale ρ v₂.1) θ₂.1‖ = 1)
    (by rw [norm_circlePinchMap, hφ₂] : ‖circlePinchMap (phiPinchScale ρ v₂.1) φ₂.1‖ = 1)
    (normalStripMap_maps_closedD2 hα hρ0 hρ hv₂)
  have hv'eq : normalStripMap α ρ v₁.1 = normalStripMap α ρ v₂.1 := by
    have := congrArg torusThickInvV hEq; rwa [hinv1.2.2, hinv2.2.2] at this
  have hv1_le : |(v₁ : Euc 2) 1| ≤ 3 / 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁.1 1).trans hv₁).trans (by norm_num)
  have hv2_le : |(v₂ : Euc 2) 1| ≤ 3 / 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂.1 1).trans hv₂).trans (by norm_num)
  have hveq : v₁.1 = v₂.1 := normalStripMap_injOn hα hρ0 hρ hv1_le hv2_le hv'eq
  have hθ'eq : circlePinchMap (thetaPinchScale ρ v₁.1) θ₁.1 =
      circlePinchMap (thetaPinchScale ρ v₁.1) θ₂.1 := by
    have := congrArg torusThickInvTheta hEq; rw [hinv1.1, hinv2.1, ← hveq] at this; exact this
  have hφ'eq : circlePinchMap (phiPinchScale ρ v₁.1) φ₁.1 =
      circlePinchMap (phiPinchScale ρ v₁.1) φ₂.1 := by
    have := congrArg torusThickInvPhi hEq; rw [hinv1.2.1, hinv2.2.1, ← hveq] at this; exact this
  have hlamθ := thetaPinchScale_bounds hρ0 (by linarith) v₁.1
  have hlamφ := phiPinchScale_bounds hρ0 (by linarith) v₁.1
  have hθeq : θ₁.1 = θ₂.1 :=
    circlePinchMap_injOn_sphere (lt_of_lt_of_le hρ0 hlamθ.1) hlamθ.2 hθ₁ hθ₂ hθ'eq
  have hφeq : φ₁.1 = φ₂.1 :=
    circlePinchMap_injOn_sphere (lt_of_lt_of_le hρ0 hlamφ.1) hlamφ.2 hφ₁ hφ₂ hφ'eq
  dsimp only
  rw [hθeq, hφeq, hveq]

/-- Nonzero angular derivative of `a ↦ circlePinchMap lam (rotAngle2D a u)` at `a = 0` for any
`‖u‖ = 1` and `lam ∈ (0, 1]`! -/
lemma hasDerivAt_circlePinchMap_rot_ne_zero {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {u : Euc 2} (hu : ‖u‖ = 1) :
    ∃ D : Euc 2, D ≠ 0 ∧ HasDerivAt (fun a : ℝ => circlePinchMap lam (rotAngle2D a u)) D (0 : ℝ) := by
  have hrot_d : HasDerivAt (fun a : ℝ => rotAngle2D a u) (WithLp.toLp 2 ![-u 1, u 0]) (0 : ℝ) := by
    have h0 : HasDerivAt (fun a : ℝ => Real.cos a * u 0 - Real.sin a * u 1) (-u 1) (0 : ℝ) := by
      have ha := ((Real.hasDerivAt_cos (0 : ℝ)).mul_const (u 0)).sub
        ((Real.hasDerivAt_sin (0 : ℝ)).mul_const (u 1))
      convert ha using 1; simp
    have h1 : HasDerivAt (fun a : ℝ => Real.sin a * u 0 + Real.cos a * u 1) (u 0) (0 : ℝ) := by
      have ha := ((Real.hasDerivAt_sin (0 : ℝ)).mul_const (u 0)).add
        ((Real.hasDerivAt_cos (0 : ℝ)).mul_const (u 1))
      convert ha using 1; simp
    have hpi : HasDerivAt (fun a : ℝ => fun i : Fin 2 =>
        ![Real.cos a * u 0 - Real.sin a * u 1, Real.sin a * u 0 + Real.cos a * u 1] i)
        (fun i : Fin 2 => ![-u 1, u 0] i) (0 : ℝ) := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact h0
      · exact h1
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hpi)
  have hrot_cont : Continuous (fun a : ℝ => rotAngle2D a u) := by
    have hpi : Continuous (fun a : ℝ => fun i : Fin 2 =>
        ![Real.cos a * u 0 - Real.sin a * u 1, Real.sin a * u 0 + Real.cos a * u 1] i) := by
      refine continuous_pi fun i => ?_; fin_cases i <;> fun_prop
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
  by_cases h1 : u 0 < 0 ∧ |u 1| < 4 / 5
  · let U : Set ℝ := {a | (rotAngle2D a u) 0 < 0 ∧ |(rotAngle2D a u) 1| < 7 / 8}
    have hU_open : IsOpen U :=
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hrot_cont) continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hrot_cont).abs) continuous_const)
    have h0U : (0 : ℝ) ∈ U := by
      show (rotAngle2D 0 u) 0 < 0 ∧ |(rotAngle2D 0 u) 1| < 7 / 8
      rw [rotAngle2D_zero]; exact ⟨h1.1, by linarith [h1.2]⟩
    have hev : (fun a : ℝ => circlePinchMap lam (rotAngle2D a u)) =ᶠ[𝓝 (0 : ℝ)]
        (fun a : ℝ => WithLp.toLp 2
          ![-Real.cos (circlePinchAngle lam (Real.arcsin (-(rotAngle2D a u) 1))),
            -Real.sin (circlePinchAngle lam (Real.arcsin (-(rotAngle2D a u) 1)))]) := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds h0U) fun a ha => ?_
      have hna : ‖rotAngle2D a u‖ = 1 := by rw [norm_rotAngle2D, hu]
      dsimp only
      unfold circlePinchMap
      rw [ite_eq_left ⟨ha.1, by rw [hna, mul_one]; exact ha.2⟩]
      simp [hna]
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsqrt : Real.sqrt (1 - (-u 1) ^ 2) = -u 0 := by
      have hsub : 1 - (-u 1) ^ 2 = (-u 0) ^ 2 := by linarith
      rw [hsub, Real.sqrt_sq (by linarith [h1.1])]
    have hneg1_d : HasDerivAt (fun a : ℝ => -(rotAngle2D a u) 1) (-u 0) (0 : ℝ) := by
      have h1' : HasDerivAt (fun a : ℝ => (rotAngle2D a u) 1) (u 0) (0 : ℝ) := by
        have hd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrot_d
        have hval : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (WithLp.toLp 2 ![-u 1, u 0]) = u 0 := by simp
        rw [hval] at hd; exact hd
      exact h1'.neg
    have harcsin_d : HasDerivAt (fun a : ℝ => Real.arcsin (-(rotAngle2D a u) 1)) 1 (0 : ℝ) := by
      have hne1 : -u 1 ≠ -1 := by linarith [(abs_lt.mp h1.2).2]
      have hne2 : -u 1 ≠ 1 := by linarith [(abs_lt.mp h1.2).1]
      have harc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (-u 1) ^ 2)) (-(rotAngle2D 0 u) 1) := by
        rw [rotAngle2D_zero]; exact Real.hasDerivAt_arcsin hne1 hne2
      have hc := HasDerivAt.comp (0 : ℝ) harc hneg1_d
      rw [hsqrt, one_div, inv_mul_cancel₀ (by linarith [h1.1])] at hc
      exact hc
    set s0 := Real.arcsin (-u 1)
    set c := 1 + (1 - lam) * circlePinchDeltaDeriv s0
    have hc_pos : 0 < c := lt_of_lt_of_le hlam0 (circlePinchAngle_deriv_ge hlam1 s0)
    have hs'_d : HasDerivAt (fun a : ℝ => circlePinchAngle lam (Real.arcsin (-(rotAngle2D a u) 1))) c (0 : ℝ) := by
      have hpa : HasDerivAt (circlePinchAngle lam) c (Real.arcsin (-(rotAngle2D 0 u) 1)) := by
        rw [rotAngle2D_zero]; exact hasDerivAt_circlePinchAngle lam s0
      have hc := HasDerivAt.comp (0 : ℝ) hpa harcsin_d
      rwa [mul_one] at hc
    set θ0 := circlePinchAngle lam s0
    have h0_d : HasDerivAt (fun a : ℝ => -Real.cos (circlePinchAngle lam (Real.arcsin (-(rotAngle2D a u) 1))))
        (Real.sin θ0 * c) (0 : ℝ) := by
      have hcos : HasDerivAt Real.cos (-Real.sin θ0) (circlePinchAngle lam (Real.arcsin (-(rotAngle2D 0 u) 1))) := by
        rw [rotAngle2D_zero]; exact Real.hasDerivAt_cos θ0
      have hneg := (HasDerivAt.comp (0 : ℝ) hcos hs'_d).neg
      exact hneg.congr_deriv (by ring)
    have h1_d : HasDerivAt (fun a : ℝ => -Real.sin (circlePinchAngle lam (Real.arcsin (-(rotAngle2D a u) 1))))
        (-Real.cos θ0 * c) (0 : ℝ) := by
      have hsin : HasDerivAt Real.sin (Real.cos θ0) (circlePinchAngle lam (Real.arcsin (-(rotAngle2D 0 u) 1))) := by
        rw [rotAngle2D_zero]; exact Real.hasDerivAt_sin θ0
      have hneg := (HasDerivAt.comp (0 : ℝ) hsin hs'_d).neg
      exact hneg.congr_deriv (by ring)
    have hpi : HasDerivAt (fun a : ℝ => fun i : Fin 2 =>
        ![-Real.cos (circlePinchAngle lam (Real.arcsin (-(rotAngle2D a u) 1))),
          -Real.sin (circlePinchAngle lam (Real.arcsin (-(rotAngle2D a u) 1)))] i)
        (fun i : Fin 2 => ![Real.sin θ0 * c, -Real.cos θ0 * c] i) (0 : ℝ) := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact h0_d
      · exact h1_d
    have hvec := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hpi)
    refine ⟨WithLp.toLp 2 ![Real.sin θ0 * c, -Real.cos θ0 * c], ?_, hvec.congr_of_eventuallyEq hev⟩
    intro hzero
    have hz0 : Real.sin θ0 * c = 0 := by
      have := congrArg (fun w : Euc 2 => w 0) hzero; simpa using this
    have hz1 : -Real.cos θ0 * c = 0 := by
      have := congrArg (fun w : Euc 2 => w 1) hzero; simpa using this
    have hsin0 : Real.sin θ0 = 0 := mul_right_cancel₀ hc_pos.ne' (by linarith)
    have hcos0 : Real.cos θ0 = 0 := mul_right_cancel₀ hc_pos.ne' (by linarith)
    have hcs := Real.cos_sq_add_sin_sq θ0
    rw [hsin0, hcos0] at hcs; norm_num at hcs
  · have hcase : 0 < u 0 ∨ 3 / 4 < |u 1| := by
      by_cases hgt : (3 / 4 : ℝ) < |u 1|
      · exact Or.inr hgt
      · push Not at hgt
        left
        have hge0 : 0 ≤ u 0 := by
          by_contra hlt; push Not at hlt; exact h1 ⟨hlt, by linarith⟩
        have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at h
          simpa [Real.norm_eq_abs, sq_abs] using h.symm
        have h1sq : (u 1) ^ 2 ≤ 9 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1)]
        nlinarith
    have hev : (fun a : ℝ => circlePinchMap lam (rotAngle2D a u)) =ᶠ[𝓝 (0 : ℝ)]
        (fun a : ℝ => rotAngle2D a u) := by
      rcases hcase with h0pos | h1gt
      · let U : Set ℝ := {a | 0 < (rotAngle2D a u) 0}
        have hU_open : IsOpen U :=
          isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hrot_cont)
        have h0U : (0 : ℝ) ∈ U := by show 0 < (rotAngle2D 0 u) 0; rw [rotAngle2D_zero]; exact h0pos
        exact Filter.eventually_of_mem (hU_open.mem_nhds h0U) fun a ha =>
          circlePinchMap_eq_id_of_nonneg (le_of_lt ha)
      · let U : Set ℝ := {a | 3 / 4 < |(rotAngle2D a u) 1|}
        have hU_open : IsOpen U :=
          isOpen_lt continuous_const (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hrot_cont).abs)
        have h0U : (0 : ℝ) ∈ U := by show 3 / 4 < |(rotAngle2D 0 u) 1|; rw [rotAngle2D_zero]; exact h1gt
        exact Filter.eventually_of_mem (hU_open.mem_nhds h0U) fun a ha => by
          have hna : ‖rotAngle2D a u‖ = 1 := by rw [norm_rotAngle2D, hu]
          exact circlePinchMap_eq_id_of_abs_ge (by linarith) (by rw [hna, mul_one]; exact le_of_lt ha)
    refine ⟨WithLp.toLp 2 ![-u 1, u 0], ?_, hrot_d.congr_of_eventuallyEq hev⟩
    intro hzero
    have hz0 : -u 1 = 0 := by have := congrArg (fun w : Euc 2 => w 0) hzero; simpa using this
    have hz1 : u 0 = 0 := by have := congrArg (fun w : Euc 2 => w 1) hzero; simpa using this
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    nlinarith

/-- Bijective differential of `torusStripMap α ρ` on `{z ∈ torusThickOpenDom | |v 0| < 5/4 ∧ |v 1| < 5/4}`
(which is an open neighborhood of ALL of `modelPuncturedTorus4D`)! -/
lemma torusStripMap_bijective_fderiv {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hv0 : |(torusThickInvV z) 0| < 5 / 4) (hv1 : |(torusThickInvV z) 1| < 5 / 4) :
    Function.Bijective (fderiv ℝ (torusStripMap α ρ) z) := by
  set θ₀ := torusThickInvTheta z
  set φ₀ := torusThickInvPhi z
  set v₀ := torusThickInvV z
  have hθ₀ : ‖θ₀‖ = 1 := by
    unfold θ₀ torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hz.1]),
      inv_mul_cancel₀ (by linarith [hz.1])]
  have hφ₀ : ‖φ₀‖ = 1 := by
    unfold φ₀ torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hz.2.2.1]),
      inv_mul_cancel₀ (by linarith [hz.2.2.1])]
  let P : Euc4 → Euc4 := fun q =>
    torusThickMap (rotAngle2D (q 0) θ₀) (rotAngle2D (q 1) φ₀) (WithLp.toLp 2 ![q 2, q 3])
  let q₀ : Euc4 := mkEuc4 0 0 (v₀ 0) (v₀ 1)
  have hPq₀ : P q₀ = z := by
    have hv_eq : WithLp.toLp 2 ![q₀ 2, q₀ 3] = v₀ := by ext i; fin_cases i <;> simp [q₀]
    change torusThickMap (rotAngle2D (q₀ 0) θ₀) (rotAngle2D (q₀ 1) φ₀) (WithLp.toLp 2 ![q₀ 2, q₀ 3]) = z
    rw [hv_eq]
    have hq0 : q₀ 0 = 0 := by simp [q₀]
    have hq1 : q₀ 1 = 0 := by simp [q₀]
    rw [hq0, hq1, rotAngle2D_zero, rotAngle2D_zero]
    exact torusThickMap_rightInverse hz
  have hP_cd : ContDiff ℝ ∞ P := by
    unfold P torusThickMap
    have hq : ∀ i : Fin 4, ContDiff ℝ ∞ (fun q : Euc4 => q i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hrot : ∀ (idx : Fin 4) (u : Euc 2), ContDiff ℝ ∞ (fun q : Euc4 => rotAngle2D (q idx) u) := by
      intro idx u
      have hpi : ContDiff ℝ ∞ (fun q : Euc4 => fun i : Fin 2 =>
          ![Real.cos (q idx) * u 0 - Real.sin (q idx) * u 1,
            Real.sin (q idx) * u 0 + Real.cos (q idx) * u 1] i) := by
        refine contDiff_pi.mpr fun i => ?_; fin_cases i
        · exact ((Real.contDiff_cos.comp (hq idx)).mul contDiff_const).sub
            ((Real.contDiff_sin.comp (hq idx)).mul contDiff_const)
        · exact ((Real.contDiff_sin.comp (hq idx)).mul contDiff_const).add
            ((Real.contDiff_cos.comp (hq idx)).mul contDiff_const)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
    have hc1 : ContDiff ℝ ∞ (fun q : Euc4 => 1 + (1 / 4 : ℝ) * q 2) :=
      contDiff_const.add (contDiff_const.mul (hq 2))
    have hc2 : ContDiff ℝ ∞ (fun q : Euc4 => 1 + (1 / 4 : ℝ) * q 3) :=
      contDiff_const.add (contDiff_const.mul (hq 3))
    have hEq : (fun q : Euc4 =>
        euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * (WithLp.toLp 2 ![q 2, q 3] : Euc 2) 0) • rotAngle2D (q 0) θ₀,
          (1 + (1 / 4 : ℝ) * (WithLp.toLp 2 ![q 2, q 3] : Euc 2) 1) • rotAngle2D (q 1) φ₀)) =
        fun q => euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * q 2) • rotAngle2D (q 0) θ₀,
          (1 + (1 / 4 : ℝ) * q 3) • rotAngle2D (q 1) φ₀) := by funext q; simp
    rw [hEq]
    exact contDiff_euc2ProdToEuc4.comp ((hc1.smul (hrot 0 θ₀)).prodMk (hc2.smul (hrot 1 φ₀)))
  have hP_diff : DifferentiableAt ℝ P q₀ := hP_cd.differentiable (by simp) q₀
  have hS_diff : DifferentiableAt ℝ (torusStripMap α ρ) z :=
    ((contDiffOn_torusStripMap α ρ).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have hP_bij : Function.Bijective (fderiv ℝ P q₀) := by
    have hinj : Function.Injective (fderiv ℝ P q₀) := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      let γ : ℝ → Euc4 := fun s => q₀ + s • w
      have hγ : HasDerivAt γ w (0 : ℝ) := by
        have h0 : HasDerivAt (fun s : ℝ => s • w) ((1 : ℝ) • w) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).smul_const w
        rw [one_smul] at h0; exact h0.const_add q₀
      have hγ0 : γ 0 = q₀ := by simp [γ]
      have hchain : HasDerivAt (fun s => P (γ s)) 0 (0 : ℝ) := by
        have hf : HasFDerivAt P (fderiv ℝ P q₀) (γ 0) := by rw [hγ0]; exact hP_diff.hasFDerivAt
        have hc := hf.comp_hasDerivAt (0 : ℝ) hγ
        rwa [hw] at hc
      have hfst_d : HasDerivAt (fun s => (euc4ToEuc2Prod (P (γ s))).1) 0 (0 : ℝ) := by
        have hd := ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).differentiable (by simp)
          (P (γ 0))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hchain
        rw [map_zero] at hd; exact hd
      have hsnd_d : HasDerivAt (fun s => (euc4ToEuc2Prod (P (γ s))).2) 0 (0 : ℝ) := by
        have hd := ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).differentiable (by simp)
          (P (γ 0))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hchain
        rw [map_zero] at hd; exact hd
      -- Compute derivative of `(1 + (1/4)*(v₀ 0 + s*w 2)) • rotAngle2D (s*w 0) θ₀` at `s = 0`
      have hpart : ∀ (a0 c0 da dc : ℝ) (u : Euc 2), ‖u‖ = 1 → |c0| < 2 →
          HasDerivAt (fun s : ℝ => (1 + (1 / 4 : ℝ) * (c0 + s * dc)) • rotAngle2D (a0 + s * da) u) 0 (0 : ℝ) →
          a0 = 0 → da = 0 ∧ dc = 0 := by
        intro a0 c0 da dc u hu hc0 hderiv ha0
        subst ha0
        have hlin_c : HasDerivAt (fun s : ℝ => 1 + (1 / 4 : ℝ) * (c0 + s * dc)) ((1 / 4 : ℝ) * dc) (0 : ℝ) := by
          have h1 : HasDerivAt (fun s : ℝ => s * dc) ((1 : ℝ) * dc) (0 : ℝ) :=
            (hasDerivAt_id (0 : ℝ)).mul_const dc
          rw [one_mul] at h1
          exact ((h1.const_add c0).const_mul (1 / 4 : ℝ)).const_add 1
        have hrot_s : HasDerivAt (fun s : ℝ => rotAngle2D (0 + s * da) u) (da • WithLp.toLp 2 ![-u 1, u 0]) (0 : ℝ) := by
          have hl : HasDerivAt (fun s : ℝ => 0 + s * da) da (0 : ℝ) := by
            have := (hasDerivAt_id (0 : ℝ)).mul_const da; rw [one_mul] at this; exact this.const_add 0
          have h0 : HasDerivAt (fun s : ℝ => Real.cos (0 + s * da) * u 0 - Real.sin (0 + s * da) * u 1)
              (da * (-u 1)) (0 : ℝ) := by
            have hcos := HasDerivAt.comp (0 : ℝ) (by rw [zero_mul, add_zero]; exact Real.hasDerivAt_cos 0) hl
            have hsin := HasDerivAt.comp (0 : ℝ) (by rw [zero_mul, add_zero]; exact Real.hasDerivAt_sin 0) hl
            exact ((hcos.mul_const (u 0)).sub (hsin.mul_const (u 1))).congr_deriv (by simp)
          have h1 : HasDerivAt (fun s : ℝ => Real.sin (0 + s * da) * u 0 + Real.cos (0 + s * da) * u 1)
              (da * u 0) (0 : ℝ) := by
            have hcos := HasDerivAt.comp (0 : ℝ) (by rw [zero_mul, add_zero]; exact Real.hasDerivAt_cos 0) hl
            have hsin := HasDerivAt.comp (0 : ℝ) (by rw [zero_mul, add_zero]; exact Real.hasDerivAt_sin 0) hl
            exact ((hsin.mul_const (u 0)).add (hcos.mul_const (u 1))).congr_deriv (by simp)
          have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 2 =>
              ![Real.cos (0 + s * da) * u 0 - Real.sin (0 + s * da) * u 1,
                Real.sin (0 + s * da) * u 0 + Real.cos (0 + s * da) * u 1] i)
              (fun i : Fin 2 => ![da * (-u 1), da * u 0] i) (0 : ℝ) := by
            rw [hasDerivAt_pi]; intro i; fin_cases i
            · exact h0
            · exact h1
          have hv := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
            (0 : ℝ) hpi)
          refine hv.congr_deriv ?_
          ext i; fin_cases i <;> simp
        have hsmul := hlin_c.smul hrot_s
        have huniq := hderiv.unique hsmul
        simp only [zero_mul, add_zero, rotAngle2D_zero] at huniq
        have heq0 : ((1 / 4 : ℝ) * dc) * u 0 + (1 + (1 / 4 : ℝ) * c0) * (da * (-u 1)) = 0 := by
          have := congrArg (fun x : Euc 2 => x 0) huniq.symm; simp at this; linarith
        have heq1 : ((1 / 4 : ℝ) * dc) * u 1 + (1 + (1 / 4 : ℝ) * c0) * (da * u 0) = 0 := by
          have := congrArg (fun x : Euc 2 => x 1) huniq.symm; simp at this; linarith
        have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at h
          simpa [Real.norm_eq_abs, sq_abs] using h.symm
        have hpos : 0 < 1 + (1 / 4 : ℝ) * c0 := by linarith [(abs_lt.mp hc0).1]
        have hdc : dc = 0 := by
          have : ((1 / 4 : ℝ) * dc) * ((u 0) ^ 2 + (u 1) ^ 2) = 0 := by
            linear_combination u 0 * heq0 + u 1 * heq1
          rw [hsq, mul_one] at this; linarith
        have hda : da = 0 := by
          have : (1 + (1 / 4 : ℝ) * c0) * da * ((u 0) ^ 2 + (u 1) ^ 2) = 0 := by
            linear_combination -u 1 * heq0 + u 0 * heq1
          rw [hsq, mul_one] at this; nlinarith
        exact ⟨hda, hdc⟩
      have h1_eq : (fun s => (euc4ToEuc2Prod (P (γ s))).1) =
          fun s => (1 + (1 / 4 : ℝ) * (v₀ 0 + s * w 2)) • rotAngle2D (0 + s * w 0) θ₀ := by
        funext s; simp [P, γ, q₀, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2_eq : (fun s => (euc4ToEuc2Prod (P (γ s))).2) =
          fun s => (1 + (1 / 4 : ℝ) * (v₀ 1 + s * w 3)) • rotAngle2D (0 + s * w 1) φ₀ := by
        funext s; simp [P, γ, q₀, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1_eq] at hfst_d; rw [h2_eq] at hsnd_d
      obtain ⟨hw0, hw2⟩ := hpart 0 (v₀ 0) (w 0) (w 2) θ₀ hθ₀ (by linarith) hfst_d rfl
      obtain ⟨hw1, hw3⟩ := hpart 0 (v₀ 1) (w 1) (w 3) φ₀ hφ₀ (by linarith) hsnd_d rfl
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Now show `fderiv (torusStripMap α ρ ∘ P) q₀` is injective!
  have hcomp_inj : Function.Injective (fderiv ℝ (torusStripMap α ρ ∘ P) q₀) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let U : Set Euc4 := {q | |q 2| < 2 ∧ |q 3| < 2}
    have hU_open : IsOpen U :=
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs) continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs) continuous_const)
    have hq₀U : q₀ ∈ U := by
      show |q₀ 2| < 2 ∧ |q₀ 3| < 2
      simp only [q₀, mkEuc4_apply_2, mkEuc4_apply_3]
      exact ⟨by linarith, by linarith⟩
    have hU_sub_dom : ∀ q ∈ U, P q ∈ torusThickOpenDom := fun q hq => by
      have h1 := abs_lt.mp hq.1; have h2 := abs_lt.mp hq.2
      unfold torusThickOpenDom P torusThickMap
      simp only [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        norm_rotAngle2D, hθ₀, hφ₀, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hPinv : ∀ q ∈ U,
        torusThickInvTheta (P q) = rotAngle2D (q 0) θ₀ ∧
        torusThickInvPhi (P q) = rotAngle2D (q 1) φ₀ ∧
        torusThickInvV (P q) = WithLp.toLp 2 ![q 2, q 3] := fun q hq => by
      have h1 := abs_lt.mp hq.1; have h2 := abs_lt.mp hq.2
      have hrad0 : 0 < 1 + (1 / 4 : ℝ) * q 2 := by linarith
      have hrad1 : 0 < 1 + (1 / 4 : ℝ) * q 3 := by linarith
      have hn1 : ‖(euc4ToEuc2Prod (P q)).1‖ = 1 + (1 / 4 : ℝ) * q 2 := by
        simp only [P, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero]
        rw [norm_smul, Real.norm_eq_abs, norm_rotAngle2D, hθ₀, mul_one, abs_of_pos hrad0]
      have hn2 : ‖(euc4ToEuc2Prod (P q)).2‖ = 1 + (1 / 4 : ℝ) * q 3 := by
        simp only [P, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [norm_smul, Real.norm_eq_abs, norm_rotAngle2D, hφ₀, mul_one, abs_of_pos hrad1]
      refine ⟨?_, ?_, ?_⟩
      · unfold torusThickInvTheta; rw [hn1]
        simp only [P, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero]
        rw [smul_smul, inv_mul_cancel₀ hrad0.ne', one_smul]
      · unfold torusThickInvPhi; rw [hn2]
        simp only [P, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [smul_smul, inv_mul_cancel₀ hrad1.ne', one_smul]
      · unfold torusThickInvV; rw [hn1, hn2]; ext i; fin_cases i <;> simp
    have hcomp_diff : DifferentiableAt ℝ (torusStripMap α ρ ∘ P) q₀ :=
      (hPq₀ ▸ hS_diff).comp q₀ hP_diff
    let U' : Set Euc4 := {q | |q 2| < 5 / 4 ∧ |q 3| < 5 / 4}
    have hU'_open : IsOpen U' :=
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs) continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs) continuous_const)
    have hq₀U' : q₀ ∈ U' := by
      show |q₀ 2| < 5 / 4 ∧ |q₀ 3| < 5 / 4
      simp only [q₀, mkEuc4_apply_2, mkEuc4_apply_3]; exact ⟨hv0, hv1⟩
    have hU'_sub_U : U' ⊆ U := fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hSinv : ∀ q ∈ U',
        torusThickInvTheta (torusStripMap α ρ (P q)) =
          circlePinchMap (thetaPinchScale ρ (WithLp.toLp 2 ![q 2, q 3])) (rotAngle2D (q 0) θ₀) ∧
        torusThickInvPhi (torusStripMap α ρ (P q)) =
          circlePinchMap (phiPinchScale ρ (WithLp.toLp 2 ![q 2, q 3])) (rotAngle2D (q 1) φ₀) ∧
        torusThickInvV (torusStripMap α ρ (P q)) =
          normalStripMap α ρ (WithLp.toLp 2 ![q 2, q 3]) := fun q hq => by
      have hqU := hU'_sub_U hq
      obtain ⟨hp1, hp2, hp3⟩ := hPinv q hqU
      have hSeq : torusStripMap α ρ (P q) =
          torusThickMap
            (circlePinchMap (thetaPinchScale ρ (WithLp.toLp 2 ![q 2, q 3])) (rotAngle2D (q 0) θ₀))
            (circlePinchMap (phiPinchScale ρ (WithLp.toLp 2 ![q 2, q 3])) (rotAngle2D (q 1) φ₀))
            (normalStripMap α ρ (WithLp.toLp 2 ![q 2, q 3])) := by
        unfold torusStripMap; rw [hp1, hp2, hp3]
      have hθ'n : ‖circlePinchMap (thetaPinchScale ρ (WithLp.toLp 2 ![q 2, q 3])) (rotAngle2D (q 0) θ₀)‖ = 1 := by
        rw [norm_circlePinchMap, norm_rotAngle2D, hθ₀]
      have hφ'n : ‖circlePinchMap (phiPinchScale ρ (WithLp.toLp 2 ![q 2, q 3])) (rotAngle2D (q 1) φ₀)‖ = 1 := by
        rw [norm_circlePinchMap, norm_rotAngle2D, hφ₀]
      have hv'0 : 0 < 1 + (1 / 4 : ℝ) * (normalStripMap α ρ (WithLp.toLp 2 ![q 2, q 3])) 0 := by
        have hang := normalStripMap_angle_bound hα hρ0 hρ (y := q 3) (by linarith [hq.2])
        have hh := stripDeriv_bounds (q 3)
        have hv'_lt : |(normalStripMap α ρ (WithLp.toLp 2 ![q 2, q 3])) 0| < 2 := by
          simp only [normalStripMap, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul]
          have hcos : |Real.cos (α + ρ * stripAngle (q 3))| ≤ 1 := Real.abs_cos_le_one _
          have hhh : |stripDeriv (q 3)| ≤ Real.sqrt 2 := by rw [abs_of_pos (by linarith [hh.1])]; exact hh.2
          have hsq2 : Real.sqrt 2 < 3 / 2 := by
            have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
          have hmul : |q 2| * |Real.cos (α + ρ * stripAngle (q 3))| ≤ 5 / 4 := by
            nlinarith [hq.1, abs_nonneg (q 2), abs_nonneg (Real.cos (α + ρ * stripAngle (q 3)))]
          nlinarith [abs_nonneg (q 2 * Real.cos (α + ρ * stripAngle (q 3))), abs_nonneg (stripDeriv (q 3))]
        linarith [(abs_lt.mp hv'_lt).1]
      have hv'1 : 0 < 1 + (1 / 4 : ℝ) * (normalStripMap α ρ (WithLp.toLp 2 ![q 2, q 3])) 1 := by
        have hang := normalStripMap_angle_bound hα hρ0 hρ (y := q 3) (by linarith [hq.2])
        have hsin : |(normalStripMap α ρ (WithLp.toLp 2 ![q 2, q 3])) 1| < 1 / 4 := by
          simp only [normalStripMap, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact (Real.abs_sin_le_abs).trans_lt hang
        linarith [(abs_lt.mp hsin).1]
      rw [hSeq]
      have hn1 : ‖(euc4ToEuc2Prod (torusThickMap
          (circlePinchMap (thetaPinchScale ρ (WithLp.toLp 2 ![q 2, q 3])) (rotAngle2D (q 0) θ₀))
          (circlePinchMap (phiPinchScale ρ (WithLp.toLp 2 ![q 2, q 3])) (rotAngle2D (q 1) φ₀))
          (normalStripMap α ρ (WithLp.toLp 2 ![q 2, q 3])))).1‖ =
          1 + (1 / 4 : ℝ) * (normalStripMap α ρ (WithLp.toLp 2 ![q 2, q 3])) 0 := by
        simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [norm_smul, Real.norm_eq_abs, hθ'n, mul_one, abs_of_pos hv'0]
      have hn2 : ‖(euc4ToEuc2Prod (torusThickMap
          (circlePinchMap (thetaPinchScale ρ (WithLp.toLp 2 ![q 2, q 3])) (rotAngle2D (q 0) θ₀))
          (circlePinchMap (phiPinchScale ρ (WithLp.toLp 2 ![q 2, q 3])) (rotAngle2D (q 1) φ₀))
          (normalStripMap α ρ (WithLp.toLp 2 ![q 2, q 3])))).2‖ =
          1 + (1 / 4 : ℝ) * (normalStripMap α ρ (WithLp.toLp 2 ![q 2, q 3])) 1 := by
        simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [norm_smul, Real.norm_eq_abs, hφ'n, mul_one, abs_of_pos hv'1]
      refine ⟨?_, ?_, ?_⟩
      · unfold torusThickInvTheta; rw [hn1]
        simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [smul_smul, inv_mul_cancel₀ hv'0.ne', one_smul]
      · unfold torusThickInvPhi; rw [hn2]
        simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [smul_smul, inv_mul_cancel₀ hv'1.ne', one_smul]
      · unfold torusThickInvV; rw [hn1, hn2]; ext i; fin_cases i <;> simp
    have hSz_dom : torusStripMap α ρ z ∈ torusThickOpenDom :=
      torusStripMap_mem_openDom hα hρ0 hρ hz hv1.le hv0.le
    have hdiff_V : DifferentiableAt ℝ torusThickInvV (torusStripMap α ρ (P q₀)) := by
      rw [hPq₀]
      exact (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hSz_dom)).differentiableAt (by simp)
    have hdiff_Th : DifferentiableAt ℝ torusThickInvTheta (torusStripMap α ρ (P q₀)) := by
      rw [hPq₀]
      exact ((contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hSz_dom)).differentiableAt (by simp)
    have hdiff_Ph : DifferentiableAt ℝ torusThickInvPhi (torusStripMap α ρ (P q₀)) := by
      rw [hPq₀]
      exact (((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hSz_dom)).differentiableAt (by simp)
    -- Step 1: `w 2 = 0` and `w 3 = 0` from `torusThickInvV`
    have hw23 : w 2 = 0 ∧ w 3 = 0 := by
      have hv_ev : (fun q => torusThickInvV ((torusStripMap α ρ ∘ P) q)) =ᶠ[𝓝 q₀]
          (fun q => normalStripMap α ρ (euc4ToEuc2Prod q).2) := by
        refine Filter.eventually_of_mem (hU'_open.mem_nhds hq₀U') fun q hq => ?_
        have h1 := (hSinv q hq).2.2
        have h2 : WithLp.toLp 2 ![q 2, q 3] = (euc4ToEuc2Prod q).2 := by
          ext i; fin_cases i <;> simp [euc4ToEuc2Prod]
        rwa [h2] at h1
      have hL1 := HasFDerivAt.comp q₀ hdiff_V.hasFDerivAt hcomp_diff.hasFDerivAt
      have hL2 : HasFDerivAt (fun q => normalStripMap α ρ (euc4ToEuc2Prod q).2)
          ((fderiv ℝ (normalStripMap α ρ) v₀).comp (fderiv ℝ (fun q : Euc4 => (euc4ToEuc2Prod q).2) q₀)) q₀ := by
        have hv_eq : (euc4ToEuc2Prod q₀).2 = v₀ := by ext i; fin_cases i <;> simp [q₀, euc4ToEuc2Prod]
        have hd_n : DifferentiableAt ℝ (normalStripMap α ρ) (euc4ToEuc2Prod q₀).2 :=
          (contDiff_normalStripMap α ρ).differentiable (by simp) _
        have hd_p : DifferentiableAt ℝ (fun q : Euc4 => (euc4ToEuc2Prod q).2) q₀ :=
          (contDiff_snd.comp contDiff_euc4ToEuc2Prod).differentiable (by simp) q₀
        have hc := hd_n.hasFDerivAt.comp q₀ hd_p.hasFDerivAt
        rwa [hv_eq] at hc
      have huniq := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L w) ((hL1.congr_of_eventuallyEq hv_ev.symm).unique hL2)
      simp only [ContinuousLinearMap.comp_apply, hw, map_zero] at huniq
      have hproj_w : fderiv ℝ (fun q : Euc4 => (euc4ToEuc2Prod q).2) q₀ w = (euc4ToEuc2Prod w).2 := by
        have hlin : (fun q : Euc4 => (euc4ToEuc2Prod q).2) =
            (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
              (LinearMap.toContinuousLinearMap
                { toFun := euc4ToEuc2Prod
                  map_add' := fun x y => by ext i <;> fin_cases i <;> simp [euc4ToEuc2Prod]
                  map_smul' := fun r x => by ext i <;> fin_cases i <;> simp [euc4ToEuc2Prod] }) := rfl
        rw [hlin, ContinuousLinearMap.fderiv]; rfl
      rw [hproj_w] at huniq
      have hzero : (euc4ToEuc2Prod w).2 = 0 :=
        (normalStripMap_bijective_fderiv hα hρ0 hρ (v := v₀) (by linarith)).1 (by rw [huniq.symm, map_zero])
      exact ⟨by have := congrArg (fun x : Euc 2 => x 0) hzero; simpa [euc4ToEuc2Prod] using this,
             by have := congrArg (fun x : Euc 2 => x 1) hzero; simpa [euc4ToEuc2Prod] using this⟩
    -- Step 2: with `w 2 = w 3 = 0`, `w 0 = 0` from `torusThickInvTheta` and `w 1 = 0` from `torusThickInvPhi`
    let γ : ℝ → Euc4 := fun s => q₀ + s • w
    have hγ : HasDerivAt γ w (0 : ℝ) := by
      have h0 : HasDerivAt (fun s : ℝ => s • w) ((1 : ℝ) • w) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).smul_const w
      rw [one_smul] at h0; exact h0.const_add q₀
    have hγ0 : γ 0 = q₀ := by simp [γ]
    have hγ_U' : ∀ s : ℝ, γ s ∈ U' := fun s => by
      show |(γ s) 2| < 5 / 4 ∧ |(γ s) 3| < 5 / 4
      simp [γ, q₀, hw23.1, hw23.2]; exact ⟨hv0, hv1⟩
    have hγ_v : ∀ s : ℝ, WithLp.toLp 2 ![(γ s) 2, (γ s) 3] = v₀ := fun s => by
      ext i; fin_cases i <;> simp [γ, q₀, hw23.1, hw23.2]
    have hchain0 : HasDerivAt (fun s => (torusStripMap α ρ ∘ P) (γ s)) 0 (0 : ℝ) := by
      have hf : HasFDerivAt (torusStripMap α ρ ∘ P) (fderiv ℝ (torusStripMap α ρ ∘ P) q₀) (γ 0) := by
        rw [hγ0]; exact hcomp_diff.hasFDerivAt
      have hc := hf.comp_hasDerivAt (0 : ℝ) hγ
      rwa [hw] at hc
    have hw0 : w 0 = 0 := by
      have hdθ : DifferentiableAt ℝ torusThickInvTheta ((torusStripMap α ρ ∘ P) (γ 0)) := by
        rw [hγ0]; exact hdiff_Th
      have h0 : HasDerivAt (fun s => torusThickInvTheta ((torusStripMap α ρ ∘ P) (γ s))) 0 (0 : ℝ) := by
        have hc := hdθ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hchain0
        rw [map_zero] at hc; exact hc
      have hfun : (fun s => torusThickInvTheta ((torusStripMap α ρ ∘ P) (γ s))) =
          fun s => circlePinchMap (thetaPinchScale ρ v₀) (rotAngle2D (s * w 0) θ₀) := by
        funext s; dsimp only [Function.comp_apply]
        rw [(hSinv (γ s) (hγ_U' s)).1, hγ_v s]; simp [γ, q₀]
      rw [hfun] at h0
      have hlamθ := thetaPinchScale_bounds hρ0 (by linarith) v₀
      obtain ⟨D, hDne, hDd⟩ := hasDerivAt_circlePinchMap_rot_ne_zero (lt_of_lt_of_le hρ0 hlamθ.1) hlamθ.2 hθ₀
      have hlin : HasDerivAt (fun s : ℝ => s * w 0) (w 0) (0 : ℝ) := by
        have := (hasDerivAt_id (0 : ℝ)).mul_const (w 0); rwa [one_mul] at this
      have h1 : HasDerivAt (fun s : ℝ => circlePinchMap (thetaPinchScale ρ v₀) (rotAngle2D (s * w 0) θ₀))
          (w 0 • D) (0 : ℝ) := by
        have hDd' : HasDerivAt (fun a => circlePinchMap (thetaPinchScale ρ v₀) (rotAngle2D a θ₀)) D ((0 : ℝ) * w 0) := by
          rwa [zero_mul]
        exact hDd'.scomp (0 : ℝ) hlin
      have huniq := h0.unique h1
      rcases smul_eq_zero.mp huniq.symm with hw0 | hD0
      · exact hw0
      · exact False.elim (hDne hD0)
    have hw1 : w 1 = 0 := by
      have hdφ : DifferentiableAt ℝ torusThickInvPhi ((torusStripMap α ρ ∘ P) (γ 0)) := by
        rw [hγ0]; exact hdiff_Ph
      have h0 : HasDerivAt (fun s => torusThickInvPhi ((torusStripMap α ρ ∘ P) (γ s))) 0 (0 : ℝ) := by
        have hc := hdφ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hchain0
        rw [map_zero] at hc; exact hc
      have hfun : (fun s => torusThickInvPhi ((torusStripMap α ρ ∘ P) (γ s))) =
          fun s => circlePinchMap (phiPinchScale ρ v₀) (rotAngle2D (s * w 1) φ₀) := by
        funext s; dsimp only [Function.comp_apply]
        rw [(hSinv (γ s) (hγ_U' s)).2.1, hγ_v s]; simp [γ, q₀]
      rw [hfun] at h0
      have hlamφ := phiPinchScale_bounds hρ0 (by linarith) v₀
      obtain ⟨D, hDne, hDd⟩ := hasDerivAt_circlePinchMap_rot_ne_zero (lt_of_lt_of_le hρ0 hlamφ.1) hlamφ.2 hφ₀
      have hlin : HasDerivAt (fun s : ℝ => s * w 1) (w 1) (0 : ℝ) := by
        have := (hasDerivAt_id (0 : ℝ)).mul_const (w 1); rwa [one_mul] at this
      have h1 : HasDerivAt (fun s : ℝ => circlePinchMap (phiPinchScale ρ v₀) (rotAngle2D (s * w 1) φ₀))
          (w 1 • D) (0 : ℝ) := by
        have hDd' : HasDerivAt (fun a => circlePinchMap (phiPinchScale ρ v₀) (rotAngle2D a φ₀)) D ((0 : ℝ) * w 1) := by
          rwa [zero_mul]
        exact hDd'.scomp (0 : ℝ) hlin
      have huniq := h0.unique h1
      rcases smul_eq_zero.mp huniq.symm with hw1 | hD0
      · exact hw1
      · exact False.elim (hDne hD0)
    ext i; fin_cases i
    · exact hw0
    · exact hw1
    · exact hw23.1
    · exact hw23.2
  -- Deduce bijectivity of `fderiv ℝ (torusStripMap α ρ) z` from chain rule + `hP_bij` + `hcomp_inj`!
  have hchain : fderiv ℝ (torusStripMap α ρ ∘ P) q₀ =
      (fderiv ℝ (torusStripMap α ρ) z).comp (fderiv ℝ P q₀) := by
    rw [← hPq₀]; exact fderiv_comp q₀ (hPq₀ ▸ hS_diff) hP_diff
  have hinj : Function.Injective (fderiv ℝ (torusStripMap α ρ) z) := by
    intro y₁ y₂ hEq
    obtain ⟨w₁, rfl⟩ := hP_bij.2 y₁
    obtain ⟨w₂, rfl⟩ := hP_bij.2 y₂
    have hcomp_eq : fderiv ℝ (torusStripMap α ρ ∘ P) q₀ w₁ = fderiv ℝ (torusStripMap α ρ ∘ P) q₀ w₂ := by
      rw [hchain]; exact hEq
    rw [hcomp_inj hcomp_eq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Disjoint horizontal bands when `|α₁ - α₂| ≥ 5 ρ` (`|α_i| ≤ 1/16`, `0 < ρ ≤ 1/32`). -/
lemma sin_band_disjoint {α₁ α₂ ρ : ℝ} (hα₁ : |α₁| ≤ 1 / 16) (hα₂ : |α₂| ≤ 1 / 16)
    (hρ0 : 0 < ρ) (hsep : 5 * ρ ≤ |α₁ - α₂|) {y : ℝ}
    (hy₁ : |y - Real.sin α₁| ≤ 2 * ρ) (hy₂ : |y - Real.sin α₂| ≤ 2 * ρ) : False := by
  -- Mean value theorem on `sin` between `α₁` and `α₂`: `cos ξ ≥ 1 - (1/16)^2/2 > 9/10`.
  have hcos_ge : ∀ ξ ∈ Set.Icc (-(1 / 16 : ℝ)) (1 / 16), (9 / 10 : ℝ) ≤ Real.cos ξ := fun ξ hξ => by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ξ)
    have hsq : ξ ^ 2 ≤ (1 / 16) ^ 2 := by nlinarith [hξ.1, hξ.2]
    linarith
  have hsin_lb : (9 / 10 : ℝ) * |α₁ - α₂| ≤ |Real.sin α₁ - Real.sin α₂| := by
    have hmono : ∀ a b : ℝ, -(1 / 16 : ℝ) ≤ a → b ≤ 1 / 16 → a ≤ b →
        (9 / 10 : ℝ) * (b - a) ≤ Real.sin b - Real.sin a := by
      intro a b ha hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_slope Real.sin hlt
          Real.continuous_sin.continuousOn (fun x _ => Real.differentiableAt_sin.differentiableWithinAt)
        rw [Real.deriv_sin] at hEq
        have hc_ge : (9 / 10 : ℝ) ≤ Real.cos c := hcos_ge c ⟨by linarith [hc.1], by linarith [hc.2]⟩
        have hmul := (eq_div_iff (by linarith : b - a ≠ 0)).mp hEq
        nlinarith
    rcases le_total α₁ α₂ with hle | hle
    · have h1 := hmono α₁ α₂ (abs_le.mp hα₁).1 (abs_le.mp hα₂).2 hle
      rw [abs_of_nonpos (by linarith : α₁ - α₂ ≤ 0), abs_of_nonpos (by linarith : Real.sin α₁ - Real.sin α₂ ≤ 0)]
      linarith
    · have h1 := hmono α₂ α₁ (abs_le.mp hα₂).1 (abs_le.mp hα₁).2 hle
      rw [abs_of_nonneg (by linarith : 0 ≤ α₁ - α₂), abs_of_nonneg (by linarith : 0 ≤ Real.sin α₁ - Real.sin α₂)]
      linarith
  have htri : |Real.sin α₁ - Real.sin α₂| ≤ |y - Real.sin α₁| + |y - Real.sin α₂| := by
    have h1 := abs_sub_le (Real.sin α₁) y (Real.sin α₂)
    rw [abs_sub_comm (Real.sin α₁) y] at h1; exact h1
  nlinarith

lemma baseStripMap4D_y_disjoint {α₁ α₂ ρ : ℝ} (hα₁ : |α₁| ≤ 1 / 16) (hα₂ : |α₂| ≤ 1 / 16)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hsep : 5 * ρ ≤ |α₁ - α₂|) :
    Disjoint
      (baseStripMap4D α₁ ρ '' (handleToEuc4 '' Set.univ))
      (baseStripMap4D α₂ ρ '' (handleToEuc4 '' Set.univ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p₁, -, rfl⟩, rfl⟩ ⟨_, ⟨p₂, -, rfl⟩, hEq⟩
  have h1 := normalStripBlendMap_y_in_band hα₁ hρ0 hρ (u := p₁.1.1) (mem_closedBall_zero_iff.mp p₁.2.2)
  have h2 := normalStripBlendMap_y_in_band hα₂ hρ0 hρ (u := p₂.1.1) (mem_closedBall_zero_iff.mp p₂.2.2)
  have hyEq : (normalStripBlendMap α₁ ρ p₁.1.1 p₁.2.1) 1 = (normalStripBlendMap α₂ ρ p₂.1.1 p₂.2.1) 1 := by
    have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) hEq
    simpa [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this.symm
  exact sin_band_disjoint hα₁ hα₂ hρ0 hsep h1 (hyEq ▸ h2)

lemma torusStripMap_y_disjoint {α₁ α₂ ρ : ℝ} (hα₁ : |α₁| ≤ 1 / 16) (hα₂ : |α₂| ≤ 1 / 16)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hsep : 5 * ρ ≤ |α₁ - α₂|) :
    Disjoint
      (torusStripMap α₁ ρ '' modelPuncturedTorus4D)
      (torusStripMap α₂ ρ '' modelPuncturedTorus4D) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨⟨⟨θ₁, φ₁⟩, v₁⟩, -, rfl⟩, rfl⟩ ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, -, rfl⟩, hEq⟩
  have hθ₁ : ‖(θ₁ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₁.2
  have hφ₁ : ‖(φ₁ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ₁.2
  have hv₁ : ‖(v₁ : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v₁.2
  have hθ₂ : ‖(θ₂ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₂.2
  have hφ₂ : ‖(φ₂ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ₂.2
  have hv₂ : ‖(v₂ : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
  rw [torusStripMap_on_thick hθ₁ hφ₁ hv₁, torusStripMap_on_thick hθ₂ hφ₂ hv₂] at hEq
  have hinv1 := torusThickInv_leftInverse
    (by rw [norm_circlePinchMap, hθ₁] : ‖circlePinchMap (thetaPinchScale ρ v₁.1) θ₁.1‖ = 1)
    (by rw [norm_circlePinchMap, hφ₁] : ‖circlePinchMap (phiPinchScale ρ v₁.1) φ₁.1‖ = 1)
    (normalStripMap_maps_closedD2 hα₁ hρ0 hρ hv₁)
  have hinv2 := torusThickInv_leftInverse
    (by rw [norm_circlePinchMap, hθ₂] : ‖circlePinchMap (thetaPinchScale ρ v₂.1) θ₂.1‖ = 1)
    (by rw [norm_circlePinchMap, hφ₂] : ‖circlePinchMap (phiPinchScale ρ v₂.1) φ₂.1‖ = 1)
    (normalStripMap_maps_closedD2 hα₂ hρ0 hρ hv₂)
  have hvEq : (normalStripMap α₁ ρ v₁.1) 1 = (normalStripMap α₂ ρ v₂.1) 1 := by
    have := congrArg (fun z => (torusThickInvV z) 1) hEq
    rw [hinv1.2.2, hinv2.2.2] at this; exact this.symm
  have h1 : |(normalStripMap α₁ ρ v₁.1) 1 - Real.sin α₁| ≤ 2 * ρ := by
    have := normalStripBlendMap_y_in_band hα₁ hρ0 hρ (u := (0 : Euc 2)) hv₁
    rwa [normalStripBlendMap_eq_strip (by simp)] at this
  have h2 : |(normalStripMap α₂ ρ v₂.1) 1 - Real.sin α₂| ≤ 2 * ρ := by
    have := normalStripBlendMap_y_in_band hα₂ hρ0 hρ (u := (0 : Euc 2)) hv₂
    rwa [normalStripBlendMap_eq_strip (by simp)] at this
  exact sin_band_disjoint hα₁ hα₂ hρ0 hsep h1 (hvEq ▸ h2)

/-! #### 1.1.4 Outer-Collar 90°-Rotation Diffeomorphism (`collarRotMap θ₀ : Euc4 → Euc4`) -/

/-- Global `C^∞` orientation-preserving diffeomorphism of `Euc4` that equals `id` on `{‖u‖ ≤ 3/4}`
and rotates the normal fiber `v` by angle `θ₀` on `{‖u‖ ≥ 7/8}` (used with `θ₀ = -π/2` to turn
`v₁`-separated strips into `w₀`-separated parallel copies for BKKPR Fig. 17.2!). -/
def collarRotMap (θ₀ : ℝ) (z : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod z
  let t := Real.smoothTransition (16 * (‖p.1‖ ^ 2 - 9 / 16))
  euc2ProdToEuc4 (p.1, rotAngle2D (θ₀ * t) p.2)

lemma collarRotMap_comp_neg (θ₀ : ℝ) (z : Euc4) :
    collarRotMap (-θ₀) (collarRotMap θ₀ z) = z := by
  unfold collarRotMap
  dsimp only
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hrot : ∀ (a b : ℝ) (u : Euc 2), rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
    intro a b u; ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
  rw [hrot]
  have h0 : -θ₀ * Real.smoothTransition (16 * (‖(euc4ToEuc2Prod z).1‖ ^ 2 - 9 / 16)) +
      θ₀ * Real.smoothTransition (16 * (‖(euc4ToEuc2Prod z).1‖ ^ 2 - 9 / 16)) = 0 := by ring
  rw [h0, rotAngle2D_zero]
  dsimp only
  rw [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma contDiff_collarRotMap (θ₀ : ℝ) : ContDiff ℝ ∞ (collarRotMap θ₀) := by
  unfold collarRotMap
  have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
    contDiff_fst.comp contDiff_euc4ToEuc2Prod
  have hp2 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
    contDiff_snd.comp contDiff_euc4ToEuc2Prod
  have hnsq : ContDiff ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖ ^ 2) := by
    have hEq : (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖ ^ 2) =
        fun z => ((euc4ToEuc2Prod z).1 0) ^ 2 + ((euc4ToEuc2Prod z).1 1) ^ 2 := by
      funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp1).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp1).pow 2)
  have hang : ContDiff ℝ ∞ (fun z : Euc4 => θ₀ * Real.smoothTransition (16 * (‖(euc4ToEuc2Prod z).1‖ ^ 2 - 9 / 16))) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul (hnsq.sub contDiff_const)))
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 =>
      ![Real.cos (θ₀ * Real.smoothTransition (16 * (‖(euc4ToEuc2Prod z).1‖ ^ 2 - 9 / 16))) * (euc4ToEuc2Prod z).2 0 -
        Real.sin (θ₀ * Real.smoothTransition (16 * (‖(euc4ToEuc2Prod z).1‖ ^ 2 - 9 / 16))) * (euc4ToEuc2Prod z).2 1,
        Real.sin (θ₀ * Real.smoothTransition (16 * (‖(euc4ToEuc2Prod z).1‖ ^ 2 - 9 / 16))) * (euc4ToEuc2Prod z).2 0 +
        Real.cos (θ₀ * Real.smoothTransition (16 * (‖(euc4ToEuc2Prod z).1‖ ^ 2 - 9 / 16))) * (euc4ToEuc2Prod z).2 1] i) := by
    refine contDiff_pi.mpr fun i => ?_; fin_cases i
    · exact ((Real.contDiff_cos.comp hang).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp2)).sub
        ((Real.contDiff_sin.comp hang).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp2))
    · exact ((Real.contDiff_sin.comp hang).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp2)).add
        ((Real.contDiff_cos.comp hang).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp2))
  exact contDiff_euc2ProdToEuc4.comp (hp1.prodMk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi))

lemma collarRotMap_bijective_fderiv (θ₀ : ℝ) (z : Euc4) :
    Function.Bijective (fderiv ℝ (collarRotMap θ₀) z) := by
  have hd1 := (contDiff_collarRotMap θ₀).differentiable (by simp) z
  have hd2 := (contDiff_collarRotMap (-θ₀)).differentiable (by simp) (collarRotMap θ₀ z)
  have hcomp : collarRotMap (-θ₀) ∘ collarRotMap θ₀ = id := funext (collarRotMap_comp_neg θ₀)
  have hfd : (fderiv ℝ (collarRotMap (-θ₀)) (collarRotMap θ₀ z)).comp (fderiv ℝ (collarRotMap θ₀) z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hd2 hd1, hcomp, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (collarRotMap θ₀) z) := by
    intro x y h
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
    calc x = (fderiv ℝ (collarRotMap (-θ₀)) (collarRotMap θ₀ z)) ((fderiv ℝ (collarRotMap θ₀) z) x) := by
          simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd).symm
      _ = (fderiv ℝ (collarRotMap (-θ₀)) (collarRotMap θ₀ z)) ((fderiv ℝ (collarRotMap θ₀) z) y) := by rw [h]
      _ = y := by simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma collarRotMap_eq_id_of_norm_le {θ₀ : ℝ} {z : Euc4} (hz : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 4) :
    collarRotMap θ₀ z = z := by
  unfold collarRotMap
  dsimp only
  have h1 : 16 * (‖(euc4ToEuc2Prod z).1‖ ^ 2 - 9 / 16) ≤ 0 := by nlinarith [norm_nonneg (euc4ToEuc2Prod z).1]
  rw [Real.smoothTransition.zero_of_nonpos h1, mul_zero, rotAngle2D_zero, Prod.mk.eta,
    euc2ProdToEuc4_euc4ToEuc2Prod]

lemma collarRotMap_eq_rot_of_norm_ge {θ₀ : ℝ} {z : Euc4} (hz : 7 / 8 ≤ ‖(euc4ToEuc2Prod z).1‖) :
    collarRotMap θ₀ z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, rotAngle2D θ₀ (euc4ToEuc2Prod z).2) := by
  unfold collarRotMap
  dsimp only
  have h1 : 1 ≤ 16 * (‖(euc4ToEuc2Prod z).1‖ ^ 2 - 9 / 16) := by nlinarith
  rw [Real.smoothTransition.one_of_one_le h1, mul_one]

lemma collarRotMap_neg_pi_div_two_on_bdry {z : Euc4} (hz : 7 / 8 ≤ ‖(euc4ToEuc2Prod z).1‖) :
    collarRotMap (-(Real.pi / 2)) z =
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![(euc4ToEuc2Prod z).2 1, -((euc4ToEuc2Prod z).2 0)]) := by
  rw [collarRotMap_eq_rot_of_norm_ge hz]
  congr 1; congr 1
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]

end AnalyticTorusAndStripMaps

/-! ## Section 1.2 — Inductive Smooth Model Gropes & Intrinsic Zero-Flow `m`-Fold Parallel Copies -/

section SmoothModelGropesAndParallelCopies

/-- General `C^∞` IFT local diffeomorphism helper on `Euc4 → M`: around any `z₀ ∈ U ⊆ Ω`, there is
an open neighborhood `V ⊆ U` of `z₀` on which `f` is injective and `f '' V` is open in `M`. -/
lemma exists_open_injOn_of_contMDiffOn_bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc4 → M} {Ω U : Set Euc4}
    (hΩ : IsOpen Ω) (hf : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f Ω)
    (hbij : ∀ z ∈ Ω, Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z))
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) {z₀ : Euc4} (hz₀ : z₀ ∈ U) :
    ∃ V : Set Euc4, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧ Set.InjOn f V ∧ IsOpen (f '' V) := by
  let e := chartAt Euc4 (f z₀)
  let Ω₁ : Set Euc4 := Ω ∩ f ⁻¹' e.source
  have hΩ₁_open : IsOpen Ω₁ := hf.continuousOn.isOpen_inter_preimage hΩ e.open_source
  have hz₀_Ω₁ : z₀ ∈ Ω₁ := ⟨hUΩ hz₀, mem_chart_source Euc4 (f z₀)⟩
  have hcomp_cd : ContDiffOn ℝ ∞ (e ∘ f) Ω₁ :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f z₀))).comp
        (hf.mono inter_subset_left) fun _ hz => hz.2)
  have hcomp_at : ContDiffAt ℝ ∞ (e ∘ f) z₀ := hcomp_cd.contDiffAt (hΩ₁_open.mem_nhds hz₀_Ω₁)
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ f) z₀).toLinearMap (hbij z₀ (hUΩ hz₀))).toContinuousLinearEquiv
  have hfd : HasFDerivAt (e ∘ f) (L : Euc4 →L[ℝ] Euc4) z₀ := by
    have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ f) z₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [hLeq]; exact (hcomp_at.differentiableAt (by simp)).hasFDerivAt
  let ph := hcomp_at.toOpenPartialHomeomorph (e ∘ f) hfd (by simp)
  let V : Set Euc4 := (ph.source ∩ Ω₁) ∩ U
  have hV_open : IsOpen V := (ph.open_source.inter hΩ₁_open).inter hU
  have hz₀_V : z₀ ∈ V := ⟨⟨hcomp_at.mem_toOpenPartialHomeomorph_source hfd (by simp), hz₀_Ω₁⟩, hz₀⟩
  have hV_sub_src : V ⊆ ph.source := fun _ hz => hz.1.1
  have hV_inj : Set.InjOn f V := fun z₁ hz₁ z₂ hz₂ hEq =>
    ph.injOn (hV_sub_src hz₁) (hV_sub_src hz₂) (by change e (f z₁) = e (f z₂); rw [hEq])
  have hphV_open : IsOpen (ph '' V) := ph.isOpen_image_of_subset_source hV_open hV_sub_src
  have hfV_eq : f '' V = e.source ∩ e ⁻¹' (ph '' V) := by
    ext y; constructor
    · rintro ⟨z, hzV, rfl⟩
      exact ⟨hzV.1.2.2, ⟨z, hzV, rfl⟩⟩
    · rintro ⟨hy_src, ⟨z, hzV, hzeq⟩⟩
      have hphz : ph z = e (f z) := rfl
      rw [hphz] at hzeq
      exact ⟨z, hzV, (e.injOn hy_src hzV.1.2.2 hzeq.symm).symm⟩
  exact ⟨V, hV_open, hz₀_V, inter_subset_right, hV_inj,
    hfV_eq ▸ e.continuousOn.isOpen_inter_preimage e.open_source hphV_open⟩

lemma isOpen_image_of_contMDiffOn_bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc4 → M} {Ω U : Set Euc4}
    (hΩ : IsOpen Ω) (hf : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f Ω)
    (hbij : ∀ z ∈ Ω, Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z))
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z₀, hz₀, rfl⟩
  obtain ⟨V, _, hz₀V, hVU, _, hopen⟩ :=
    exists_open_injOn_of_contMDiffOn_bijective_fderiv hΩ hf hbij hU hUΩ hz₀
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨z₀, hz₀V, rfl⟩) (Set.image_mono hVU)

/-- `normalStripMap α ρ '' OpenD2` is open in `Euc 2`! -/
lemma isOpen_normalStripMap_openD2 {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    IsOpen (normalStripMap α ρ '' OpenD2) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v₀, hv₀, rfl⟩
  have hv₀_lt : |v₀ 1| < 3 / 2 := by
    have h1 : |v₀ 1| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans_lt (mem_ball_zero_iff.mp hv₀)
    linarith
  let L : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ (normalStripMap α ρ) v₀).toLinearMap
      (normalStripMap_bijective_fderiv hα hρ0 hρ hv₀_lt)).toContinuousLinearEquiv
  have hcd : ContDiffAt ℝ ∞ (normalStripMap α ρ) v₀ := (contDiff_normalStripMap α ρ).contDiffAt
  have hfd : HasFDerivAt (normalStripMap α ρ) (L : Euc 2 →L[ℝ] Euc 2) v₀ := by
    have hLeq : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ (normalStripMap α ρ) v₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [hLeq]; exact (hcd.differentiableAt (by simp)).hasFDerivAt
  let ph := hcd.toOpenPartialHomeomorph (normalStripMap α ρ) hfd (by simp)
  let V : Set (Euc 2) := ph.source ∩ OpenD2
  have hV_open : IsOpen V := ph.open_source.inter Metric.isOpen_ball
  have hv₀V : v₀ ∈ V := ⟨hcd.mem_toOpenPartialHomeomorph_source hfd (by simp), hv₀⟩
  have hopen : IsOpen (ph '' V) := ph.isOpen_image_of_subset_source hV_open inter_subset_left
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨v₀, hv₀V, rfl⟩) ?_
  rintro _ ⟨v, hvV, rfl⟩; exact ⟨v, hvV.2, rfl⟩

/-- Elementary bound `|Real.arcsin x| ≤ (5/4) * |x|` for `|x| ≤ 1/20`, ensuring `|Real.arcsin (8 * α)| ≤ 1/16`
whenever `|α| ≤ 1/200`! -/
lemma abs_arcsin_le_five_fourths {x : ℝ} (hx : |x| ≤ 1 / 20) :
    |Real.arcsin x| ≤ (5 / 4 : ℝ) * |x| := by
  have hcos_ge : ∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (1 / 16), (4 / 5 : ℝ) ≤ Real.cos t := fun t ht => by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    have hsq : t ^ 2 ≤ (1 / 16) ^ 2 := by nlinarith [ht.1, ht.2]
    linarith
  have hsin_ge : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 16 → (4 / 5 : ℝ) * u ≤ Real.sin u := fun u hu0 hu1 => by
    rcases eq_or_lt_of_le hu0 with rfl | hpos
    · simp
    · obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_slope Real.sin hpos
        Real.continuous_sin.continuousOn (fun t _ => Real.differentiableAt_sin.differentiableWithinAt)
      rw [Real.deriv_sin, Real.sin_zero, sub_zero, sub_zero] at hEq
      have hmul := (eq_div_iff hpos.ne').mp hEq
      have hc45 := hcos_ge c ⟨by linarith [hc.1], by linarith [hc.2]⟩
      nlinarith
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 20 → Real.arcsin y ≤ (5 / 4 : ℝ) * y := fun y hy0 hy1 => by
    have hu1 : (5 / 4 : ℝ) * y ≤ 1 / 16 := by linarith
    have hle : y ≤ Real.sin ((5 / 4 : ℝ) * y) := by
      have := hsin_ge ((5 / 4 : ℝ) * y) (by linarith) hu1; linarith
    have hmem : (5 / 4 : ℝ) * y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have := Real.two_le_pi; constructor <;> linarith
    have h2 := Real.arcsin_le_arcsin hle
    rwa [Real.arcsin_sin hmem.1 hmem.2] at h2
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    rw [abs_of_nonneg (Real.arcsin_nonneg.mpr hx0)]
    exact hnonneg x hx0 hx
  · have hnx : 0 ≤ -x ∧ -x ≤ 1 / 20 := ⟨by linarith, by rwa [abs_of_nonpos hx0] at hx⟩
    rw [abs_of_nonpos hx0]
    have h1 := hnonneg (-x) hnx.1 hnx.2
    rw [Real.arcsin_neg] at h1
    have hneg : Real.arcsin x ≤ 0 := by
      have h0 : 0 ≤ Real.arcsin (-x) := Real.arcsin_nonneg.mpr hnx.1
      rw [Real.arcsin_neg] at h0; linarith
    rw [abs_of_nonpos hneg]
    linarith

lemma abs_arcsin_eight_mul_le {α : ℝ} (hα : |α| ≤ 1 / 200) :
    |Real.arcsin (8 * α)| ≤ 1 / 16 ∧ |Real.arcsin (-(8 * α))| ≤ 1 / 16 := by
  have h8 : |8 * α| ≤ 1 / 20 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have h1 := abs_arcsin_le_five_fourths h8
  have h2 : |Real.arcsin (8 * α)| ≤ 1 / 16 := by linarith
  exact ⟨h2, by rw [Real.arcsin_neg, abs_neg]; exact h2⟩

/-- Coordinate sub-disc map on `attachingRegion`: `(u, v) ↦ (u, (ρ v₀, sin α + ρ v₁))`. -/
def subDiscAttachingCoord {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (p : attachingRegion) : attachingRegion :=
  ⟨(p.1.1, ⟨WithLp.toLp 2 ![ρ * (p.1.2 : Euc 2) 0, Real.sin α + ρ * (p.1.2 : Euc 2) 1], by
    rw [mem_closedBall_zero_iff]
    have hv : ‖(p.1.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have h1 := normalStripBlendMap_maps_closedD2 hα hρ0 hρ (u := p.1.1.1) hv
    rwa [normalStripBlendMap_eq_affine (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)] at h1⟩), p.2⟩

/-- Rotated coordinate sub-disc map on `attachingRegion`: `(u, v) ↦ (u, (sin α + ρ v₁, -(ρ v₀)))`. -/
def subDiscRotAttachingCoord {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (p : attachingRegion) : attachingRegion :=
  ⟨(p.1.1, ⟨WithLp.toLp 2 ![Real.sin α + ρ * (p.1.2 : Euc 2) 1, -(ρ * (p.1.2 : Euc 2) 0)], by
    rw [mem_closedBall_zero_iff]
    have hv : ‖(p.1.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have h1 := normalStripBlendMap_maps_closedD2 hα hρ0 hρ (u := p.1.1.1) hv
    rw [normalStripBlendMap_eq_affine (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)] at h1
    have hrot : ‖(WithLp.toLp 2 ![Real.sin α + ρ * (p.1.2 : Euc 2) 1, -(ρ * (p.1.2 : Euc 2) 0)] : Euc 2)‖ =
        ‖(WithLp.toLp 2 ![ρ * (p.1.2 : Euc 2) 0, Real.sin α + ρ * (p.1.2 : Euc 2) 1] : Euc 2)‖ := by
      have hsq : ‖(WithLp.toLp 2 ![Real.sin α + ρ * (p.1.2 : Euc 2) 1, -(ρ * (p.1.2 : Euc 2) 0)] : Euc 2)‖ ^ 2 =
          ‖(WithLp.toLp 2 ![ρ * (p.1.2 : Euc 2) 0, Real.sin α + ρ * (p.1.2 : Euc 2) 1] : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sin α + ρ * (p.1.2 : Euc 2) 1, -(ρ * (p.1.2 : Euc 2) 0)] : Euc 2),
        norm_nonneg (WithLp.toLp 2 ![ρ * (p.1.2 : Euc 2) 0, Real.sin α + ρ * (p.1.2 : Euc 2) 1] : Euc 2)]
    linarith⟩), p.2⟩

lemma isEmbedding_subDiscAttachingCoord {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Topology.IsEmbedding (subDiscAttachingCoord hα hρ0 hρ) := by
  have hcpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed attachingRegion :=
      (isCompact_sphere (0 : Euc 2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hcont : Continuous (subDiscAttachingCoord hα hρ0 hρ) := by
    refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk ?_ _)) _
    have hv : Continuous (fun p : attachingRegion => (p.1.2 : Euc 2)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hpi : Continuous (fun p : attachingRegion => fun i : Fin 2 =>
        ![ρ * (p.1.2 : Euc 2) 0, Real.sin α + ρ * (p.1.2 : Euc 2) 1] i) := by
      refine continuous_pi fun i => ?_; fin_cases i
      · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv)
      · exact continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
  have hinj : Function.Injective (subDiscAttachingCoord hα hρ0 hρ) := by
    intro p₁ p₂ h
    have hu : p₁.1.1 = p₂.1.1 := by simpa [subDiscAttachingCoord] using congrArg (fun q : attachingRegion => q.1.1) h
    have hv0 : ρ * (p₁.1.2 : Euc 2) 0 = ρ * (p₂.1.2 : Euc 2) 0 := by
      simpa [subDiscAttachingCoord] using congrArg (fun q : attachingRegion => (q.1.2 : Euc 2) 0) h
    have hv1 : Real.sin α + ρ * (p₁.1.2 : Euc 2) 1 = Real.sin α + ρ * (p₂.1.2 : Euc 2) 1 := by
      simpa [subDiscAttachingCoord] using congrArg (fun q : attachingRegion => (q.1.2 : Euc 2) 1) h
    refine Subtype.ext (Prod.ext hu (Subtype.ext ?_))
    ext i; fin_cases i
    · exact mul_left_cancel₀ hρ0.ne' hv0
    · exact mul_left_cancel₀ hρ0.ne' (by simp only [Fin.mk_one]; linarith)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

lemma isEmbedding_subDiscRotAttachingCoord {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Topology.IsEmbedding (subDiscRotAttachingCoord hα hρ0 hρ) := by
  have hcpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed attachingRegion :=
      (isCompact_sphere (0 : Euc 2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hcont : Continuous (subDiscRotAttachingCoord hα hρ0 hρ) := by
    refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk ?_ _)) _
    have hv : Continuous (fun p : attachingRegion => (p.1.2 : Euc 2)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hpi : Continuous (fun p : attachingRegion => fun i : Fin 2 =>
        ![Real.sin α + ρ * (p.1.2 : Euc 2) 1, -(ρ * (p.1.2 : Euc 2) 0)] i) := by
      refine continuous_pi fun i => ?_; fin_cases i
      · exact continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))
      · exact (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv)).neg
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
  have hinj : Function.Injective (subDiscRotAttachingCoord hα hρ0 hρ) := by
    intro p₁ p₂ h
    have hu : p₁.1.1 = p₂.1.1 := by simpa [subDiscRotAttachingCoord] using congrArg (fun q : attachingRegion => q.1.1) h
    have hv1 : Real.sin α + ρ * (p₁.1.2 : Euc 2) 1 = Real.sin α + ρ * (p₂.1.2 : Euc 2) 1 := by
      simpa [subDiscRotAttachingCoord] using congrArg (fun q : attachingRegion => (q.1.2 : Euc 2) 0) h
    have hv0 : -(ρ * (p₁.1.2 : Euc 2) 0) = -(ρ * (p₂.1.2 : Euc 2) 0) := by
      simpa [subDiscRotAttachingCoord] using congrArg (fun q : attachingRegion => (q.1.2 : Euc 2) 1) h
    refine Subtype.ext (Prod.ext hu (Subtype.ext ?_))
    ext i; fin_cases i
    · exact mul_left_cancel₀ hρ0.ne' (by simp only [Fin.zero_eta]; linarith)
    · exact mul_left_cancel₀ hρ0.ne' (by simp only [Fin.mk_one]; linarith)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- Parallel sub-disc `FramedDiskBoundary` inside `b` shifted along `v₁` by `sin α` with scale `ρ`. -/
def FramedDiskBoundary.subDisc {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    FramedDiskBoundary M K where
  map := b.map ∘ subDiscAttachingCoord hα hρ0 hρ
  isEmbedding := b.isEmbedding.comp (isEmbedding_subDiscAttachingCoord hα hρ0 hρ)
  disjoint_obstacle := b.disjoint_obstacle.mono_left (Set.range_comp_subset_range _ _)

/-- Rotated parallel sub-disc `FramedDiskBoundary` inside `b` shifted along `v₀` by `sin α` with scale `ρ`
(matching `collarRotMap (-(π / 2)) ∘ baseStripMap4D α ρ` on `attachingRegion`!). -/
def FramedDiskBoundary.subDiscRot {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    FramedDiskBoundary M K where
  map := b.map ∘ subDiscRotAttachingCoord hα hρ0 hρ
  isEmbedding := b.isEmbedding.comp (isEmbedding_subDiscRotAttachingCoord hα hρ0 hρ)
  disjoint_obstacle := b.disjoint_obstacle.mono_left (Set.range_comp_subset_range _ _)

/-- **Smooth Immersion-Regular Grope Cap (`SmoothCap4D b`)**:
A `CInfFramedDisc b` equipped with smooth immersion regularity (`bijective fderiv`) whose open
framed interior `{p | p.1 ∈ OpenD2}` is disjoint from `Set.range b.map` (matching BKKPR Def. 12.1). -/
structure SmoothCap4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) where
  disc : CInfFramedDisc b
  bij_fderiv : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (disc.extMap (handleToEuc4 p)) ∘ disc.extMap) (handleToEuc4 p))
  open_disj_bdy : Disjoint (disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
    (Set.range b.map)

/-- Helper: affine normal-fiber restriction of a `SmoothCap4D b` to `b.subDisc α ρ` (zero ambient flow!). -/
def SmoothCap4D.subCap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    SmoothCap4D (b.subDisc hα hρ0 hρ) := by
  let A : Euc4 → Euc4 := fun z =>
    let p := euc4ToEuc2Prod z
    euc2ProdToEuc4 (p.1, WithLp.toLp 2 ![ρ * p.2 0, Real.sin α + ρ * p.2 1])
  have hA_cd : ContDiff ℝ ∞ A := by
    unfold A
    have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
      contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have hp2 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
      contDiff_snd.comp contDiff_euc4ToEuc2Prod
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 =>
        ![ρ * (euc4ToEuc2Prod z).2 0, Real.sin α + ρ * (euc4ToEuc2Prod z).2 1] i) := by
      refine contDiff_pi.mpr fun i => ?_; fin_cases i
      · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp2)
      · exact contDiff_const.add (contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp2))
    exact contDiff_euc2ProdToEuc4.comp (hp1.prodMk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi))
  let Ainv : Euc4 → Euc4 := fun z =>
    let p := euc4ToEuc2Prod z
    euc2ProdToEuc4 (p.1, WithLp.toLp 2 ![ρ⁻¹ * p.2 0, ρ⁻¹ * (p.2 1 - Real.sin α)])
  have hAinv_cd : ContDiff ℝ ∞ Ainv := by
    unfold Ainv
    have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
      contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have hp2 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
      contDiff_snd.comp contDiff_euc4ToEuc2Prod
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 =>
        ![ρ⁻¹ * (euc4ToEuc2Prod z).2 0, ρ⁻¹ * ((euc4ToEuc2Prod z).2 1 - Real.sin α)] i) := by
      refine contDiff_pi.mpr fun i => ?_; fin_cases i
      · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp2)
      · exact contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp2).sub contDiff_const)
    exact contDiff_euc2ProdToEuc4.comp (hp1.prodMk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi))
  have hA_left : ∀ z : Euc4, Ainv (A z) = z := fun z => by
    unfold Ainv A; dsimp only
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hv : WithLp.toLp 2 ![ρ⁻¹ * (WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z).2 0,
        Real.sin α + ρ * (euc4ToEuc2Prod z).2 1] : Euc 2) 0,
        ρ⁻¹ * ((WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z).2 0,
        Real.sin α + ρ * (euc4ToEuc2Prod z).2 1] : Euc 2) 1 - Real.sin α)] = (euc4ToEuc2Prod z).2 := by
      ext i; fin_cases i <;> simp [hρ0.ne']
    rw [hv]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hA_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ A z) := fun z => by
    have hcomp : Ainv ∘ A = id := funext hA_left
    have hfd : (fderiv ℝ Ainv (A z)).comp (fderiv ℝ A z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hAinv_cd.differentiable (by simp) _) (hA_cd.differentiable (by simp) _),
        hcomp, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ A z) := fun x y h => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
      calc x = (fderiv ℝ Ainv (A z)) ((fderiv ℝ A z) x) := by simpa using hx.symm
        _ = (fderiv ℝ Ainv (A z)) ((fderiv ℝ A z) y) := by rw [h]
        _ = y := by simpa using hy
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let mapH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨WithLp.toLp 2 ![ρ * (p.2 : Euc 2) 0, Real.sin α + ρ * (p.2 : Euc 2) 1], by
      rw [mem_closedBall_zero_iff]
      have h1 := normalStripBlendMap_maps_closedD2 hα hρ0 hρ (u := torusBaseE0)
        (mem_closedBall_zero_iff.mp p.2.2)
      rwa [normalStripBlendMap_eq_affine (by rw [norm_torusBaseE0]; norm_num)] at h1⟩)
  have hmapH_eq : ∀ p : StandardHandle, A (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    unfold A mapH handleToEuc4; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_cont : Continuous mapH := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    have hv : Continuous (fun p : StandardHandle => (p.2 : Euc 2)) :=
      continuous_subtype_val.comp continuous_snd
    have hpi : Continuous (fun p : StandardHandle => fun i : Fin 2 =>
        ![ρ * (p.2 : Euc 2) 0, Real.sin α + ρ * (p.2 : Euc 2) 1] i) := by
      refine continuous_pi fun i => ?_; fin_cases i
      · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv)
      · exact continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
  have hmapH_inj : Function.Injective mapH := fun p₁ p₂ h => by
    have h1 := congrArg handleToEuc4 h
    rw [← hmapH_eq, ← hmapH_eq] at h1
    have h2 := congrArg Ainv h1
    rw [hA_left, hA_left] at h2
    exact isEmbedding_handleToEuc4.injective h2
  let D : CInfFramedDisc (b.subDisc hα hρ0 hρ) :=
    { framing := ⟨fun p => C.disc.framing (mapH p), C.disc.framing.continuous.comp hmapH_cont⟩
      agrees_boundary := fun p => by
        change C.disc.framing (mapH p.1) = b.map (subDiscAttachingCoord hα hρ0 hρ p)
        exact C.disc.agrees_boundary (subDiscAttachingCoord hα hρ0 hρ p)
      disjoint_K := C.disc.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (mapH p)
        exact ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU,
          fun x hx y hy h => hmapH_inj (hinj hx hy h)⟩
      extMap := C.disc.extMap ∘ A
      contMDiff_extMap := C.disc.contMDiff_extMap.comp hA_cd.contMDiff
      extMap_eq := fun p => by
        change C.disc.extMap (A (handleToEuc4 p)) = C.disc.framing (mapH p)
        rw [hmapH_eq p, C.disc.extMap_eq] }
  have hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)) := by
    intro p
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (A (handleToEuc4 p))) ∘ C.disc.extMap) ∘ A)
      (handleToEuc4 p))
    have h1_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (C.disc.extMap (A (handleToEuc4 p))) ∘ C.disc.extMap)
        (A (handleToEuc4 p)) := by
      let e := chartAt Euc4 (C.disc.extMap (A (handleToEuc4 p)))
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ C.disc.extMap) (A (handleToEuc4 p)) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (A (handleToEuc4 p)) C.disc.contMDiff_extMap.contMDiffAt
      exact contMDiffAt_iff_contDiffAt.mp hmd
    rw [fderiv_comp _ (h1_cd.differentiableAt (by simp)) (hA_cd.differentiable (by simp) _), hmapH_eq p]
    exact (C.bij_fderiv (mapH p)).comp (hA_bij (handleToEuc4 p))
  exact
    { disc := D
      bij_fderiv := hD_bij
      open_disj_bdy := C.open_disj_bdy.mono
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨mapH p, hp, rfl⟩)
        (Set.range_comp_subset_range (subDiscAttachingCoord hα hρ0 hρ) b.map) }

lemma SmoothCap4D.subCap_range_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Set.range (C.subCap hα hρ0 hρ).disc.framing ⊆ Set.range C.disc.framing := by
  rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩

lemma SmoothCap4D.subCap_open_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (C.subCap hα hρ0 hρ).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  unfold SmoothCap4D.subCap; dsimp only
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(p.1, ⟨WithLp.toLp 2 ![ρ * (p.2 : Euc 2) 0, Real.sin α + ρ * (p.2 : Euc 2) 1], ?_⟩), hp, rfl⟩
  rw [mem_closedBall_zero_iff]
  have h1 := normalStripBlendMap_maps_closedD2 hα hρ0 hρ (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
  rwa [normalStripBlendMap_eq_affine (by rw [norm_torusBaseE0]; norm_num)] at h1

/-- Local `ContMDiffOn` version of `isSmooth2DTrace_of_contMDiff_euc2`. -/
lemma isSmooth2DTrace_of_contMDiffOn_euc2 {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold (𝓘(ℝ, Euc 4)) ∞ M]
    {V A : Set (Euc 2)} (hV : IsOpen V) (hAV : A ⊆ V)
    {F : Euc 2 → M} (hF : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ F V) :
    IsSmooth2DTrace (F '' A) := by
  intro e he _ _ hKe
  let u : Set (Euc 2) := A ∩ F ⁻¹' e.source
  refine ⟨1, fun _ => u, fun _ => e ∘ F, ?_, ?_⟩
  · intro _ z hz
    have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ (e ∘ F) z :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
        (e.open_source.mem_nhds hz.2)).comp z (hF.contMDiffAt (hV.mem_nhds (hAV hz.1)))
    exact ((contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)).differentiableWithinAt
  · rintro _ ⟨_, ⟨⟨z, hzA, rfl⟩, hzK⟩, rfl⟩
    exact mem_iUnion.mpr ⟨0, z, ⟨hzA, hKe hzK⟩, rfl⟩

lemma punctureCenter_sep {g : ℕ} (hg : 1 ≤ g) {j₁ j₂ : Fin g} (hne : j₁ ≠ j₂) :
    4 * punctureRadius g ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : |(punctureCenter g j₁ - punctureCenter g j₂) 0| ≤
      ‖punctureCenter g j₁ - punctureCenter g j₂‖ :=
    Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
  have hdiff : (punctureCenter g j₁ - punctureCenter g j₂) 0 =
      (2 * ((j₁.1 : ℝ) - (j₂.1 : ℝ))) / (8 * (g : ℝ)) := by
    simp only [PiLp.sub_apply, punctureCenter, Fin.isValue, Matrix.cons_val_zero]
    ring
  have hnat : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
    have hne' : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  have hcalc : 4 * punctureRadius g ≤ |(punctureCenter g j₁ - punctureCenter g j₂) 0| := by
    rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < 8 * (g : ℝ))]
    unfold punctureRadius
    have hle : 2 * 1 / (8 * (g : ℝ)) ≤ 2 * |(j₁.1 : ℝ) - (j₂.1 : ℝ)| / (8 * (g : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have heq : 4 * (1 / (16 * (g : ℝ))) = 2 * 1 / (8 * (g : ℝ)) := by field_simp [hg'.ne']; ring
    linarith
  exact hcalc.trans h1

lemma punctureSeam_subset_puncturedDiscBase {g : ℕ} (hg : 1 ≤ g) (j : Fin g) {p : StandardHandle}
    (hp : p ∈ punctureSeam g j) : p ∈ puncturedDiscBase g hg := by
  intro j'
  by_cases hj : j' = j
  · subst hj; exact le_of_eq hp.symm
  · have hdist := punctureCenter_sep hg hj
    rw [norm_sub_rev] at hdist
    have h1 : ‖(p.1 : Euc 2) - punctureCenter g j‖ = punctureRadius g := hp
    have htri : ‖punctureCenter g j - punctureCenter g j'‖ ≤
        ‖(p.1 : Euc 2) - punctureCenter g j‖ + ‖(p.1 : Euc 2) - punctureCenter g j'‖ := by
      have := norm_sub_le (punctureCenter g j - (p.1 : Euc 2)) (punctureCenter g j' - (p.1 : Euc 2))
      simpa [sub_sub_sub_cancel_right, norm_sub_rev] using this
    linarith [punctureRadius_pos hg]

lemma torusPuncturedInt2D_subset {q : BoundaryS1 × BoundaryS1}
    (hq : q ∈ torusPuncturedInt2D) : q ∈ torusPunctured2D :=
  le_of_lt (show (1 / 16 : ℝ) < ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2 from hq)

/-- **Intrinsic Zero-Flow Parallel Sub-Stage (`SmoothModelSurfaceStage4D.subStage`)**:
For ANY `S : SmoothModelSurfaceStage4D b`, `|α| ≤ 1/200`, `0 < ρ ≤ 1/32`, restricts `S` smoothly
to a thin parallel copy `SmoothModelSurfaceStage4D (b.subDisc α ρ)` inside `S.toThickened.thickening`! -/
def SmoothModelSurfaceStage4D.subStage
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    SmoothModelSurfaceStage4D (b.subDisc (by linarith : |α| ≤ 1 / 16) hρ0 hρ) := by
  have hα16 : |α| ≤ 1 / 16 := by linarith
  have hαAB := abs_arcsin_eight_mul_le hα
  let baseM : Euc4 → M := S.baseMap ∘ baseStripMap4D α ρ
  let baseDom : Set Euc4 := (baseStripMap4D α ρ) ⁻¹' S.baseOpenDom ∩ {z | |(euc4ToEuc2Prod z).2 1| < 3 / 2}
  have hbaseDom_open : IsOpen baseDom :=
    (S.isOpen_baseOpenDom.preimage (contDiff_baseStripMap4D α ρ).continuous).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous)).abs) continuous_const)
  have hbaseM_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseM baseDom :=
    S.contMDiffOn_baseMap.comp (contDiff_baseStripMap4D α ρ).contMDiff.contMDiffOn (fun _ hz => hz.1)
  have hbaseM_bij : ∀ z ∈ baseDom,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (baseM z) ∘ baseM) z) := by
    intro z hz
    let e := chartAt Euc4 (baseM z)
    have h1_cd : ContDiffAt ℝ ∞ (e ∘ S.baseMap) (baseStripMap4D α ρ z) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ S.baseMap) (baseStripMap4D α ρ z) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (baseStripMap4D α ρ z)
          (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hz.1))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have h2_diff : DifferentiableAt ℝ (baseStripMap4D α ρ) z :=
      (contDiff_baseStripMap4D α ρ).differentiable (by simp) z
    change Function.Bijective (fderiv ℝ ((e ∘ S.baseMap) ∘ baseStripMap4D α ρ) z)
    rw [fderiv_comp z (h1_cd.differentiableAt (by simp)) h2_diff]
    exact (S.bij_fderiv_baseMap _ hz.1).comp (baseStripMap4D_bijective_fderiv hα16 hρ0 hρ hz.2)
  have hbase_maps_punc : baseStripMap4D α ρ '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ⊆
      handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    let v' : ClosedD2 := ⟨normalStripBlendMap α ρ p.1.1 p.2.1,
      mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρ0 hρ
        (mem_closedBall_zero_iff.mp p.2.2))⟩
    refine ⟨(p.1, v'), hp, ?_⟩
    simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
  have hbase_sub_dom : handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos ⊆ baseDom := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨S.base_subset_dom (hbase_maps_punc ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩), ?_⟩
    change |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| < 3 / 2
    rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hv1 : |(p.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    linarith
  have hbase_inj : Set.InjOn baseM (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 := S.injOn_base (hbase_maps_punc ⟨z₁, hz₁, rfl⟩) (hbase_maps_punc ⟨z₂, hz₂, rfl⟩) hEq
    rcases hz₁ with ⟨p₁, _, rfl⟩; rcases hz₂ with ⟨p₂, _, rfl⟩
    refine baseStripMap4D_injOn hα16 hρ0 hρ ?_ ?_ h1
    · change |(euc4ToEuc2Prod (handleToEuc4 p₁)).2 1| ≤ 3 / 2
      rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 1).trans
        (mem_closedBall_zero_iff.mp p₁.2.2)).trans (by norm_num)
    · change |(euc4ToEuc2Prod (handleToEuc4 p₂)).2 1| ≤ 3 / 2
      rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.2.1 1).trans
        (mem_closedBall_zero_iff.mp p₂.2.2)).trans (by norm_num)
  have hagrees_b : ∀ p : attachingRegion, baseM (handleToEuc4 p.1) = (b.subDisc hα16 hρ0 hρ).map p := by
    intro p
    change S.baseMap (baseStripMap4D α ρ (handleToEuc4 p.1)) = b.map (subDiscAttachingCoord hα16 hρ0 hρ p)
    have hEq : baseStripMap4D α ρ (handleToEuc4 p.1) = handleToEuc4 (subDiscAttachingCoord hα16 hρ0 hρ p).1 := by
      unfold baseStripMap4D handleToEuc4 subDiscAttachingCoord
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [normalStripBlendMap_eq_affine (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)]
    rw [hEq, S.agrees_b]
  -- Torus maps
  let torusM : Fin S.toThickened.genus → Euc4 → M := fun j => S.torusMap j ∘ torusStripMap α ρ
  let torusDom : Fin S.toThickened.genus → Set Euc4 := fun j =>
    (torusThickOpenDom ∩ (torusStripMap α ρ) ⁻¹' S.torusOpenDom j) ∩
      {z | |(torusThickInvV z) 0| < 5 / 4 ∧ |(torusThickInvV z) 1| < 5 / 4}
  have htorusDom_open : ∀ j, IsOpen (torusDom j) := fun j => by
    have h1 : IsOpen (torusThickOpenDom ∩ (torusStripMap α ρ) ⁻¹' S.torusOpenDom j) :=
      (contDiffOn_torusStripMap α ρ).continuousOn.isOpen_inter_preimage isOpen_torusThickOpenDom
        (S.isOpen_torusOpenDom j)
    have hV_cont : ContinuousOn torusThickInvV torusThickOpenDom :=
      ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have h2 : IsOpen (torusThickOpenDom ∩ {z | |(torusThickInvV z) 0| < 5 / 4 ∧ |(torusThickInvV z) 1| < 5 / 4}) :=
      hV_cont.isOpen_inter_preimage isOpen_torusThickOpenDom
        ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs) continuous_const).inter
         (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))
    have hEq : torusDom j = (torusThickOpenDom ∩ (torusStripMap α ρ) ⁻¹' S.torusOpenDom j) ∩
        (torusThickOpenDom ∩ {z | |(torusThickInvV z) 0| < 5 / 4 ∧ |(torusThickInvV z) 1| < 5 / 4}) := by
      ext z; simp only [torusDom, Set.mem_inter_iff]; tauto
    rw [hEq]; exact h1.inter h2
  have htorusM_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusM j) (torusDom j) := fun j =>
    (S.contMDiffOn_torusMap j).comp
      ((contDiffOn_torusStripMap α ρ).contMDiffOn.mono fun _ hz => hz.1.1)
      (fun _ hz => hz.1.2)
  have htorusM_bij : ∀ j, ∀ z ∈ torusDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusM j z) ∘ torusM j) z) := fun j z hz => by
    let e := chartAt Euc4 (torusM j z)
    have h1_cd : ContDiffAt ℝ ∞ (e ∘ S.torusMap j) (torusStripMap α ρ z) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ S.torusMap j) (torusStripMap α ρ z) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (torusStripMap α ρ z)
          ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.1.2))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have h2_diff : DifferentiableAt ℝ (torusStripMap α ρ) z :=
      ((contDiffOn_torusStripMap α ρ).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((e ∘ S.torusMap j) ∘ torusStripMap α ρ) z)
    rw [fderiv_comp z (h1_cd.differentiableAt (by simp)) h2_diff]
    exact (S.bij_fderiv_torusMap j _ hz.1.2).comp
      (torusStripMap_bijective_fderiv hα16 hρ0 hρ hz.1.1 hz.2.1 hz.2.2)
  have htorus_sub_dom : ∀ j, modelPuncturedTorus4D ⊆ torusDom j := fun j => by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    have hθ : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hinv := torusThickInv_leftInverse hθ hφ hv
    have hdom : torusThickMap θ.1 φ.1 v.1 ∈ torusThickOpenDom := by
      unfold torusThickOpenDom torusThickMap
      have hv0 : |(v : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv
      have hv1 : |(v : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv
      simp only [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, hφ, mul_one]
      rw [abs_of_pos (by linarith [(abs_le.mp hv0).1]), abs_of_pos (by linarith [(abs_le.mp hv1).1])]
      exact ⟨by linarith [(abs_le.mp hv0).1], by linarith [(abs_le.mp hv0).2],
             by linarith [(abs_le.mp hv1).1], by linarith [(abs_le.mp hv1).2]⟩
    refine ⟨⟨hdom, S.torus_subset_dom j (torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ
      ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩, rfl⟩)⟩, ?_⟩
    show |(torusThickInvV (torusThickMap θ.1 φ.1 v.1)) 0| < 5 / 4 ∧
      |(torusThickInvV (torusThickMap θ.1 φ.1 v.1)) 1| < 5 / 4
    rw [hinv.2.2]
    have hv0 : |(v : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv
    have hv1 : |(v : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv
    exact ⟨by linarith, by linarith⟩
  have htorus_inj : ∀ j, Set.InjOn (torusM j) modelPuncturedTorus4D := fun j z₁ hz₁ z₂ hz₂ hEq =>
    torusStripMap_injOn hα16 hρ0 hρ hz₁ hz₂
      (S.injOn_torus j (torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ ⟨z₁, hz₁, rfl⟩)
        (torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ ⟨z₂, hz₂, rfl⟩) hEq)
  have htorus_pw : Pairwise fun j₁ j₂ : Fin S.toThickened.genus =>
      Disjoint (torusM j₁ '' modelPuncturedTorus4D) (torusM j₂ '' modelPuncturedTorus4D) := fun j₁ j₂ hne => by
    refine (S.torus_pw_disjoint hne).mono ?_ ?_
    · rw [Set.image_comp]; exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ)
    · rw [Set.image_comp]; exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ)
  have hseam_glue : ∀ (j : Fin S.toThickened.genus) (p : attachingRegion),
      baseM (handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p)) =
        torusM j (torusThickMap
          (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
          (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
          p.1.2.1) := by
    intro j p
    let v' : ClosedD2 := ⟨normalStripMap α ρ p.1.2.1,
      mem_closedBall_zero_iff.mpr (normalStripMap_maps_closedD2 hα16 hρ0 hρ
        (mem_closedBall_zero_iff.mp p.1.2.2))⟩
    let p' : attachingRegion := ⟨(p.1.1, v'), p.2⟩
    have hu_lt : ‖(punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1‖ ≤ 1 / 2 := by
      have hnorm : ‖(punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1 -
          punctureCenter S.toThickened.genus j‖ ≤ punctureRadius S.toThickened.genus := by
        simp only [punctureSeamMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (punctureRadius_pos S.genus_pos), mem_sphere_zero_iff_norm.mp p.2, mul_one, le_refl]
      linarith [punctureBall_norm_lt_quarter S.genus_pos j hnorm]
    have hL : baseStripMap4D α ρ (handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p)) =
        handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p') := by
      unfold baseStripMap4D handleToEuc4
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [normalStripBlendMap_eq_strip hu_lt]
      rfl
    have hR : torusStripMap α ρ (torusThickMap (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) =
        torusThickMap (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
          (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 v'.1 :=
      torusStripMap_seam (S.seamParam j ⟨p.1.1.1, p.2⟩).2 (mem_closedBall_zero_iff.mp p.1.2.2)
    change S.baseMap (baseStripMap4D α ρ _) = S.torusMap j (torusStripMap α ρ _)
    rw [hL, hR]
    exact S.seam_glue j p'
  have hbase_inter_torus : ∀ j : Fin S.toThickened.genus,
      (baseM '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (torusM j '' modelPuncturedTorus4D) =
        baseM '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) := by
    intro j; ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩, hEq⟩⟩
      have hmem : baseM (handleToEuc4 p) ∈
          (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
            (S.torusMap j '' modelPuncturedTorus4D) := by
        refine ⟨⟨_, hbase_maps_punc ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [← hEq]
        exact ⟨_, torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ ⟨_, ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩, rfl⟩, rfl⟩
      rw [S.base_inter_torus j] at hmem
      rcases hmem with ⟨_, ⟨q, hq_seam, rfl⟩, hbase_eq⟩
      have hq_punc : q ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
        punctureSeam_subset_puncturedDiscBase S.genus_pos j hq_seam
      have hzEq : handleToEuc4 q = baseStripMap4D α ρ (handleToEuc4 p) :=
        S.injOn_base ⟨q, hq_punc, rfl⟩ (hbase_maps_punc ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩) hbase_eq
      have huEq : (q.1 : Euc 2) = (p.1 : Euc 2) := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) hzEq
        simpa [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hp_seam : p ∈ punctureSeam S.toThickened.genus j := by
        change ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus
        rw [← huEq]; exact hq_seam
      exact ⟨handleToEuc4 p, ⟨p, hp_seam, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp_seam, rfl⟩, rfl⟩
      have hp_punc : p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
        punctureSeam_subset_puncturedDiscBase S.genus_pos j hp_seam
      refine ⟨⟨handleToEuc4 p, ⟨p, hp_punc, rfl⟩, rfl⟩, ?_⟩
      let uDir : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ •
          ((p.1 : Euc 2) - punctureCenter S.toThickened.genus j), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (punctureRadius_pos S.genus_pos), hp_seam, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne']⟩
      let qAtt : attachingRegion := ⟨(boundaryS1ToD2 uDir, p.2), uDir.2⟩
      have hp_eq : punctureSeamMap S.toThickened.genus S.genus_pos j qAtt = p := by
        apply Prod.ext
        · apply Subtype.ext
          change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus •
            ((punctureRadius S.toThickened.genus)⁻¹ • ((p.1 : Euc 2) - punctureCenter S.toThickened.genus j)) = p.1.1
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hp_eq, hseam_glue j qAtt]
      let qT := S.seamParam j uDir
      have hqT_mem : qT.1 ∈ torusPunctured2D := le_of_eq qT.2.symm
      exact ⟨torusThickMap qT.1.1.1 qT.1.2.1 p.2.1, ⟨(qT.1, p.2), ⟨hqT_mem, trivial⟩, rfl⟩, rfl⟩
  -- Thickening, intSet, coreSurface
  let thickSet : Set M :=
    baseM '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ∪
      ⋃ j : Fin S.toThickened.genus, torusM j '' modelPuncturedTorus4D
  have hthick_sub : thickSet ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]
    refine union_subset (subset_union_of_subset_left (by rw [Set.image_comp]; exact Set.image_mono hbase_maps_punc) _)
      (subset_union_of_subset_right (iUnion_mono fun j => by
        rw [Set.image_comp]; exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ)) _)
  have hthick_cpt : IsCompact thickSet := by
    have hcpt_punc : IsCompact (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) :=
      (isCompact_puncturedDiscBase S.toThickened.genus S.genus_pos).image isEmbedding_handleToEuc4.continuous
    have hcpt_tor : IsCompact modelPuncturedTorus4D := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      have hcl : IsClosed torusPunctured2D :=
        isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
           (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
          torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
        unfold torusThickMap
        have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.1.1 : Euc 2)) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have h2 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.1.2 : Euc 2)) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
        have hv : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc 2)) :=
          continuous_subtype_val.comp continuous_snd
        exact contDiff_euc2ProdToEuc4.continuous.comp
          (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv))).smul h1).prodMk
           ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))).smul h2))
      exact (hcl.isCompact.prod isCompact_univ).image hcont
    exact (hcpt_punc.image_of_continuousOn (hbaseM_cd.continuousOn.mono hbase_sub_dom)).union
      (isCompact_iUnion fun j => hcpt_tor.image_of_continuousOn ((htorusM_cd j).continuousOn.mono (htorus_sub_dom j)))
  let intSet' : Set M :=
    baseM '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j‖})) ∪
    (⋃ j : Fin S.toThickened.genus, torusM j '' modelPuncturedTorus4DInt) ∪
    (⋃ j : Fin S.toThickened.genus, baseM '' (handleToEuc4 ''
      (punctureSeam S.toThickened.genus j ∩ {p : StandardHandle | (p.2 : Euc 2) ∈ OpenD2})))
  have hint_sub_thick : intSet' ⊆ thickSet := by
    refine union_subset (union_subset ?_ ?_) ?_
    · refine subset_union_of_subset_left (Set.image_mono (Set.image_mono ?_)) _
      intro p hp j; exact le_of_lt (hp.2 j)
    · refine subset_union_of_subset_right (iUnion_mono fun j => Set.image_mono ?_) _
      rintro _ ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩; exact ⟨(q, v), ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩
    · refine subset_union_of_subset_left (iUnion_subset fun j => Set.image_mono (Set.image_mono ?_)) _
      intro p ⟨hp_seam, _⟩; exact punctureSeam_subset_puncturedDiscBase S.genus_pos j hp_seam
  -- Openness of `intSet'` (on base interior, torus interior, AND across every puncture seam!)
  have hint_open : IsOpen intSet' := by
    have hU_base_open : IsOpen (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
          punctureRadius S.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j‖})) := by
      have hEq : handleToEuc4 '' (handleInterior ∩
          {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
            punctureRadius S.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j‖}) =
          {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1} ∩ ({z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1} ∩
            ⋂ j : Fin S.toThickened.genus,
              {z : Euc4 | punctureRadius S.toThickened.genus < ‖(euc4ToEuc2Prod z).1 - punctureCenter S.toThickened.genus j‖}) := by
        ext z; constructor
        · rintro ⟨p, ⟨⟨h1, h2⟩, hp⟩, rfl⟩
          simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact ⟨mem_ball_zero_iff.mp h1, mem_ball_zero_iff.mp h2, hp⟩
        · rintro ⟨h1, h2, hp⟩
          simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hp
          let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (le_of_lt h1)⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (le_of_lt h2)⟩)
          exact ⟨p, ⟨⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩, hp⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      rw [hEq]
      exact (isOpen_lt (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
        ((isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
         (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
           (((continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).sub continuous_const).norm)))
    have h1_open : IsOpen (baseM '' (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
          punctureRadius S.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j‖}))) :=
      isOpen_image_of_contMDiffOn_bijective_fderiv hbaseDom_open hbaseM_cd hbaseM_bij hU_base_open
        ((Set.image_mono (show handleInterior ∩ {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
            punctureRadius S.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j‖} ⊆
            puncturedDiscBase S.toThickened.genus S.genus_pos from fun p hp j => le_of_lt (hp.2 j))).trans hbase_sub_dom)
    have hU_tor_open : IsOpen modelPuncturedTorus4DInt := by
      have hEq : modelPuncturedTorus4DInt =
          torusThickOpenDom ∩ {z : Euc4 |
            (1 / 16 : ℝ) < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 ∧
            ‖torusThickInvV z‖ < 1} := by
        ext z; constructor
        · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
          have hθ : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
          have hφ : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
          have hvlt : ‖(v : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hv
          have hinv := torusThickInv_leftInverse hθ hφ hvlt.le
          have hdom : torusThickMap θ.1 φ.1 v.1 ∈ torusThickOpenDom := by
            unfold torusThickOpenDom torusThickMap
            have hv0 : |(v : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hvlt.le
            have hv1 : |(v : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hvlt.le
            simp only [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, hφ, mul_one]
            rw [abs_of_pos (by linarith [(abs_le.mp hv0).1]), abs_of_pos (by linarith [(abs_le.mp hv1).1])]
            exact ⟨by linarith [(abs_le.mp hv0).1], by linarith [(abs_le.mp hv0).2],
                   by linarith [(abs_le.mp hv1).1], by linarith [(abs_le.mp hv1).2]⟩
          exact ⟨hdom, by rw [hinv.1, hinv.2.1]; exact hq, by rw [hinv.2.2]; exact hvlt⟩
        · rintro ⟨hdom, hq, hv⟩
          have hθn : ‖torusThickInvTheta z‖ = 1 := by
            unfold torusThickInvTheta
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hdom.1]),
              inv_mul_cancel₀ (by linarith [hdom.1])]
          have hφn : ‖torusThickInvPhi z‖ = 1 := by
            unfold torusThickInvPhi
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hdom.2.2.1]),
              inv_mul_cancel₀ (by linarith [hdom.2.2.1])]
          let θ : BoundaryS1 := ⟨torusThickInvTheta z, mem_sphere_zero_iff_norm.mpr hθn⟩
          let φ : BoundaryS1 := ⟨torusThickInvPhi z, mem_sphere_zero_iff_norm.mpr hφn⟩
          let v : ClosedD2 := ⟨torusThickInvV z, mem_closedBall_zero_iff.mpr hv.le⟩
          exact ⟨((θ, φ), v), ⟨hq, mem_ball_zero_iff.mpr hv⟩, torusThickMap_rightInverse hdom⟩
      rw [hEq]
      have hcont := contDiffOn_torusThickInv.continuousOn
      exact hcont.isOpen_inter_preimage isOpen_torusThickOpenDom
        ((isOpen_lt continuous_const
          ((((continuous_fst.sub continuous_const).norm.pow 2).add
            (((continuous_fst.comp continuous_snd).sub continuous_const).norm.pow 2)))).inter
         (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
    have h2_open : IsOpen (⋃ j : Fin S.toThickened.genus, torusM j '' modelPuncturedTorus4DInt) :=
      isOpen_iUnion fun j =>
        isOpen_image_of_contMDiffOn_bijective_fderiv (htorusDom_open j) (htorusM_cd j) (htorusM_bij j)
          hU_tor_open ((show modelPuncturedTorus4DInt ⊆ modelPuncturedTorus4D from by
            rintro _ ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩; exact ⟨(q, v), ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩).trans (htorus_sub_dom j))
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rcases hy with (hy1 | hy2) | hy3
    · exact Filter.mem_of_superset (h1_open.mem_nhds hy1) (subset_union_of_subset_left subset_union_left _)
    · exact Filter.mem_of_superset (h2_open.mem_nhds hy2) (subset_union_of_subset_left subset_union_right _)
    · -- Seam point: `y = baseM (handleToEuc4 p)` with `p ∈ punctureSeam j ∩ {v ∈ OpenD2}`!
      rcases mem_iUnion.mp hy3 with ⟨j, _, ⟨p, ⟨hp_seam, hp_v⟩, rfl⟩, rfl⟩
      have hp_punc : p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
        punctureSeam_subset_puncturedDiscBase S.genus_pos j hp_seam
      let v' : ClosedD2 := ⟨normalStripMap α ρ p.2.1,
        mem_closedBall_zero_iff.mpr (normalStripMap_maps_closedD2 hα16 hρ0 hρ
          (mem_closedBall_zero_iff.mp p.2.2))⟩
      have hv'_open : (v' : Euc 2) ∈ OpenD2 :=
        mem_ball_zero_iff.mpr (normalStripMap_maps_openD2 hα16 hρ0 hρ (mem_ball_zero_iff.mp hp_v))
      have hp_u_lt : ‖(p.1 : Euc 2)‖ < 1 / 4 :=
        punctureBall_norm_lt_quarter S.genus_pos j (le_of_eq hp_seam)
      have hbase_eq : baseM (handleToEuc4 p) = S.baseMap (handleToEuc4 (p.1, v')) := by
        change S.baseMap (baseStripMap4D α ρ (handleToEuc4 p)) = _
        congr 1; unfold baseStripMap4D handleToEuc4; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [normalStripBlendMap_eq_strip (by linarith)]
      have hy_Sint : baseM (handleToEuc4 p) ∈ S.toThickened.intSet := by
        rw [hbase_eq, S.intSet_eq]
        exact Or.inr (mem_iUnion.mpr ⟨j, handleToEuc4 (p.1, v'), ⟨(p.1, v'), ⟨hp_seam, hv'_open⟩, rfl⟩, rfl⟩)
      -- Compact closed-complement open neighborhood around the seam point `y`!
      let V_strip : Set (Euc 2) := normalStripMap α ρ '' OpenD2
      have hVstrip_open : IsOpen V_strip := isOpen_normalStripMap_openD2 hα16 hρ0 hρ
      have htorMap_cont : Continuous (fun qv : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
          torusThickMap qv.1.1.1 qv.1.2.1 qv.2.1) := by
        unfold torusThickMap
        have h1 : Continuous (fun qv : (BoundaryS1 × BoundaryS1) × ClosedD2 => (qv.1.1 : Euc 2)) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have h2 : Continuous (fun qv : (BoundaryS1 × BoundaryS1) × ClosedD2 => (qv.1.2 : Euc 2)) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
        have hv : Continuous (fun qv : (BoundaryS1 × BoundaryS1) × ClosedD2 => (qv.2 : Euc 2)) :=
          continuous_subtype_val.comp continuous_snd
        exact contDiff_euc2ProdToEuc4.continuous.comp
          (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv))).smul h1).prodMk
           ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))).smul h2))
      have htorPunc_cl : IsClosed torusPunctured2D :=
        isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
           (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      have hcpt_S1 : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
      have hcpt_D2 : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      have hcpt_tor : IsCompact modelPuncturedTorus4D :=
        (htorPunc_cl.isCompact.prod isCompact_univ).image htorMap_cont
      -- Torus coordinates of `y` at seam `j`:
      let uDir : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ •
          ((p.1 : Euc 2) - punctureCenter S.toThickened.genus j), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (punctureRadius_pos S.genus_pos), hp_seam, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne']⟩
      let qT := S.seamParam j uDir
      have hqT_pos : 0 < (qT.1.1 : Euc 2) 0 ∧ 0 < (qT.1.2 : Euc 2) 0 := by
        have hcheck : ∀ θ : BoundaryS1, ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 ≤ 1 / 16 → 0 < (θ : Euc 2) 0 := by
          intro θ hθ
          have hn : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
          have hsq1 : ((θ : Euc 2) 0) ^ 2 + ((θ : Euc 2) 1) ^ 2 = 1 := by
            have h := EuclideanSpace.norm_sq_eq (θ : Euc 2); rw [Fin.sum_univ_two, hn] at h
            simpa [Real.norm_eq_abs, sq_abs] using h.symm
          have hsq2 : ((θ : Euc 2) 0 - 1) ^ 2 + ((θ : Euc 2) 1) ^ 2 ≤ 1 / 16 := by
            have h := EuclideanSpace.norm_sq_eq ((θ : Euc 2) - torusBaseE0); rw [Fin.sum_univ_two] at h
            simp only [PiLp.sub_apply, torusBaseE0, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs] at h
            unfold torusBaseE0 at hθ; linarith
          linarith
        have hbd : ‖(qT.1.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(qT.1.2 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 := qT.2
        exact ⟨hcheck qT.1.1 (by nlinarith [sq_nonneg ‖(qT.1.2 : Euc 2) - torusBaseE0‖]),
               hcheck qT.1.2 (by nlinarith [sq_nonneg ‖(qT.1.1 : Euc 2) - torusBaseE0‖])⟩
      let zt := torusThickMap qT.1.1.1 qT.1.2.1 v'.1
      have hzt_eq : S.torusMap j zt = baseM (handleToEuc4 p) := by
        let qAtt : attachingRegion := ⟨(boundaryS1ToD2 uDir, p.2), uDir.2⟩
        have hp_eq : punctureSeamMap S.toThickened.genus S.genus_pos j qAtt = p := by
          apply Prod.ext
          · apply Subtype.ext
            change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus •
              ((punctureRadius S.toThickened.genus)⁻¹ • ((p.1 : Euc 2) - punctureCenter S.toThickened.genus j)) = p.1.1
            rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
          · rfl
        have h1 := hseam_glue j qAtt
        rw [hp_eq] at h1
        change S.torusMap j zt = baseM (handleToEuc4 p)
        rw [h1]
        change S.torusMap j zt = S.torusMap j (torusStripMap α ρ (torusThickMap qT.1.1.1 qT.1.2.1 p.2.1))
        rw [torusStripMap_seam qT.2 (mem_closedBall_zero_iff.mp p.2.2)]
      -- Compact closed set `K_badBase`: base points with `‖u‖ ≥ 1/2` or `v ∉ V_strip`!
      let badBaseDom : Set StandardHandle :=
        puncturedDiscBase S.toThickened.genus S.genus_pos ∩
          {q : StandardHandle | 1 / 2 ≤ ‖(q.1 : Euc 2)‖ ∨ (q.2 : Euc 2) ∉ V_strip}
      let K_badBase : Set M := S.baseMap '' (handleToEuc4 '' badBaseDom)
      have hK_badBase_closed : IsClosed K_badBase := by
        have hcl : IsClosed {q : StandardHandle | 1 / 2 ≤ ‖(q.1 : Euc 2)‖ ∨ (q.2 : Euc 2) ∉ V_strip} :=
          (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).union
            (hVstrip_open.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
        have hcpt : IsCompact (handleToEuc4 '' badBaseDom) :=
          ((isCompact_puncturedDiscBase S.toThickened.genus S.genus_pos).inter_right hcl).image
            isEmbedding_handleToEuc4.continuous
        exact (hcpt.image_of_continuousOn (S.contMDiffOn_baseMap.continuousOn.mono
          ((Set.image_mono inter_subset_left).trans S.base_subset_dom))).isClosed
      have hy_not_badBase : baseM (handleToEuc4 p) ∉ K_badBase := by
        rintro ⟨_, ⟨q, ⟨hq_punc, hq_bad⟩, rfl⟩, hEq⟩
        rw [hbase_eq] at hEq
        have hEqH := S.injOn_base ⟨q, hq_punc, rfl⟩ ⟨(p.1, v'), hp_punc, rfl⟩ hEq
        have hqEq : q = (p.1, v') := isEmbedding_handleToEuc4.injective hEqH
        subst hqEq
        rcases hq_bad with h1 | h2
        · linarith
        · exact h2 ⟨p.2.1, hp_v, rfl⟩
      -- Compact closed set `K_badTor`: torus-`j` points with `θ₀ ≤ 0` or `φ₀ ≤ 0` or `v ∉ V_strip`!
      let badTorSet : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
        (torusPunctured2D ×ˢ Set.univ) ∩
          {qv | (qv.1.1 : Euc 2) 0 ≤ 0 ∨ (qv.1.2 : Euc 2) 0 ≤ 0 ∨ (qv.2 : Euc 2) ∉ V_strip}
      let badTorDom : Set Euc4 :=
        (fun qv : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap qv.1.1.1 qv.1.2.1 qv.2.1) '' badTorSet
      let K_badTor : Set M := S.torusMap j '' badTorDom
      have hK_badTor_closed : IsClosed K_badTor := by
        have hcl : IsClosed {qv : (BoundaryS1 × BoundaryS1) × ClosedD2 |
            (qv.1.1 : Euc 2) 0 ≤ 0 ∨ (qv.1.2 : Euc 2) 0 ≤ 0 ∨ (qv.2 : Euc 2) ∉ V_strip} :=
          (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))) continuous_const).union
            ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
                (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))) continuous_const).union
             (hVstrip_open.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)))
        have hcpt : IsCompact badTorDom :=
          ((htorPunc_cl.isCompact.prod isCompact_univ).inter_right hcl).image htorMap_cont
        exact (hcpt.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono
          ((Set.image_mono inter_subset_left).trans (S.torus_subset_dom j)))).isClosed
      have hy_not_badTor : baseM (handleToEuc4 p) ∉ K_badTor := by
        rintro ⟨_, ⟨⟨⟨θ', φ'⟩, v0⟩, ⟨⟨hq', -⟩, hbad⟩, rfl⟩, hEq⟩
        rw [← hzt_eq] at hEq
        have hEqT : torusThickMap θ'.1 φ'.1 v0.1 = zt :=
          S.injOn_torus j ⟨((θ', φ'), v0), ⟨hq', trivial⟩, rfl⟩ ⟨(qT.1, v'), ⟨le_of_eq qT.2.symm, trivial⟩, rfl⟩ hEq
        have hinv1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2)
          (mem_sphere_zero_iff_norm.mp φ'.2) (mem_closedBall_zero_iff.mp v0.2)
        have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp qT.1.1.2)
          (mem_sphere_zero_iff_norm.mp qT.1.2.2) (mem_closedBall_zero_iff.mp v'.2)
        have hθEq : (θ' : Euc 2) = qT.1.1.1 := by rw [← hinv1.1, hEqT, hinv2.1]
        have hφEq : (φ' : Euc 2) = qT.1.2.1 := by rw [← hinv1.2.1, hEqT, hinv2.2.1]
        have hvEq : (v0 : Euc 2) = v'.1 := by rw [← hinv1.2.2, hEqT, hinv2.2.2]
        rcases hbad with h1 | h2 | h3
        · linarith [hθEq ▸ h1, hqT_pos.1]
        · linarith [hφEq ▸ h2, hqT_pos.2]
        · exact h3 (by rw [hvEq]; exact ⟨p.2.1, hp_v, rfl⟩)
      -- Avoid other tori `j' ≠ j` (compact ⇒ closed)!
      let otherTori : Set M := ⋃ j' ∈ (Finset.univ.erase j), S.torusMap j' '' modelPuncturedTorus4D
      have hother_closed : IsClosed otherTori :=
        isClosed_biUnion_finset fun j' _ =>
          (hcpt_tor.image_of_continuousOn ((S.contMDiffOn_torusMap j').continuousOn.mono (S.torus_subset_dom j'))).isClosed
      have hy_not_other : baseM (handleToEuc4 p) ∉ otherTori := by
        intro hmem
        rcases mem_iUnion₂.mp hmem with ⟨j', hj', hyj'⟩
        have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
        have hyj : baseM (handleToEuc4 p) ∈ S.torusMap j '' modelPuncturedTorus4D := by
          rw [← hzt_eq]; exact ⟨zt, ⟨(qT.1, v'), ⟨le_of_eq qT.2.symm, trivial⟩, rfl⟩, rfl⟩
        exact Set.disjoint_left.mp (S.torus_pw_disjoint hne) hyj' hyj
      -- Final open neighborhood `W` of `y` in `M` contained in `intSet'`!
      let W : Set M := (S.toThickened.intSet ∩ K_badBaseᶜ) ∩ (K_badTorᶜ ∩ otherToriᶜ)
      have hW_open : IsOpen W :=
        (S.toThickened.isOpen_intSet.inter hK_badBase_closed.isOpen_compl).inter
          (hK_badTor_closed.isOpen_compl.inter hother_closed.isOpen_compl)
      have hyW : baseM (handleToEuc4 p) ∈ W :=
        ⟨⟨hy_Sint, hy_not_badBase⟩, ⟨hy_not_badTor, hy_not_other⟩⟩
      refine Filter.mem_of_superset (hW_open.mem_nhds hyW) fun x hxW => ?_
      have hx_Sint : x ∈ S.toThickened.intSet := hxW.1.1
      rw [S.intSet_eq] at hx_Sint
      rcases hx_Sint with (hxB | hxT) | hxS
      · rcases hxB with ⟨_, ⟨q, ⟨⟨hq1, hq2⟩, hqpunc⟩, rfl⟩, rfl⟩
        have hq_punc : q ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j' => le_of_lt (hqpunc j')
        have hnotbad : ¬(1 / 2 ≤ ‖(q.1 : Euc 2)‖ ∨ (q.2 : Euc 2) ∉ V_strip) := fun hbad =>
          hxW.1.2 ⟨handleToEuc4 q, ⟨q, ⟨hq_punc, hbad⟩, rfl⟩, rfl⟩
        push Not at hnotbad
        rcases hnotbad with ⟨hu_lt, v0, hv0_open, hv0_eq⟩
        let q0 : StandardHandle := (q.1, ⟨v0, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hv0_open).le⟩)
        have hEq : baseM (handleToEuc4 q0) = S.baseMap (handleToEuc4 q) := by
          change S.baseMap (baseStripMap4D α ρ (handleToEuc4 q0)) = S.baseMap (handleToEuc4 q)
          congr 1; unfold baseStripMap4D handleToEuc4; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [normalStripBlendMap_eq_strip hu_lt.le]; exact congrArg euc2ProdToEuc4 (Prod.ext rfl hv0_eq)
        exact Or.inl (Or.inl ⟨handleToEuc4 q0, ⟨q0, ⟨⟨hq1, hv0_open⟩, hqpunc⟩, rfl⟩, hEq⟩)
      · rcases mem_iUnion.mp hxT with ⟨j', _, ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', hv'⟩, rfl⟩, rfl⟩
        have hjEq : j' = j := by
          by_contra hne
          exact hxW.2.2 (mem_iUnion₂.mpr ⟨j', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
            ⟨torusThickMap θ'.1 φ'.1 v'.1, ⟨((θ', φ'), v'), ⟨torusPuncturedInt2D_subset hq', trivial⟩, rfl⟩, rfl⟩⟩)
        subst j'
        have hnotbad : ¬((θ' : Euc 2) 0 ≤ 0 ∨ (φ' : Euc 2) 0 ≤ 0 ∨ (v' : Euc 2) ∉ V_strip) := fun hbad =>
          hxW.2.1 ⟨torusThickMap θ'.1 φ'.1 v'.1, ⟨((θ', φ'), v'), ⟨⟨torusPuncturedInt2D_subset hq', trivial⟩, hbad⟩, rfl⟩, rfl⟩
        push Not at hnotbad
        rcases hnotbad with ⟨hθ_pos, hφ_pos, v0, hv0_open, hv0_eq⟩
        let v0D : ClosedD2 := ⟨v0, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hv0_open).le⟩
        have hEq : torusM j (torusThickMap θ'.1 φ'.1 v0D.1) = S.torusMap j (torusThickMap θ'.1 φ'.1 v'.1) := by
          change S.torusMap j (torusStripMap α ρ (torusThickMap θ'.1 φ'.1 v0D.1)) = _
          rw [torusStripMap_on_thick (mem_sphere_zero_iff_norm.mp θ'.2)
            (mem_sphere_zero_iff_norm.mp φ'.2) (mem_closedBall_zero_iff.mp v0D.2),
            circlePinchMap_eq_id_of_nonneg hθ_pos.le,
            circlePinchMap_eq_id_of_nonneg hφ_pos.le, hv0_eq]
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, torusThickMap θ'.1 φ'.1 v0D.1,
          ⟨((θ', φ'), v0D), ⟨hq', hv0_open⟩, rfl⟩, hEq⟩))
      · rcases mem_iUnion.mp hxS with ⟨j', _, ⟨q, ⟨hq_seam, hq_v⟩, rfl⟩, rfl⟩
        have hq_punc : q ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
          punctureSeam_subset_puncturedDiscBase S.genus_pos j' hq_seam
        have hnotbad : ¬(1 / 2 ≤ ‖(q.1 : Euc 2)‖ ∨ (q.2 : Euc 2) ∉ V_strip) := fun hbad =>
          hxW.1.2 ⟨handleToEuc4 q, ⟨q, ⟨hq_punc, hbad⟩, rfl⟩, rfl⟩
        push Not at hnotbad
        rcases hnotbad with ⟨hu_lt, v0, hv0_open, hv0_eq⟩
        let q0 : StandardHandle := (q.1, ⟨v0, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hv0_open).le⟩)
        have hEq : baseM (handleToEuc4 q0) = S.baseMap (handleToEuc4 q) := by
          change S.baseMap (baseStripMap4D α ρ (handleToEuc4 q0)) = S.baseMap (handleToEuc4 q)
          congr 1; unfold baseStripMap4D handleToEuc4; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [normalStripBlendMap_eq_strip hu_lt.le]; exact congrArg euc2ProdToEuc4 (Prod.ext rfl hv0_eq)
        exact Or.inr (mem_iUnion.mpr ⟨j', handleToEuc4 q0, ⟨q0, ⟨hq_seam, hv0_open⟩, rfl⟩, hEq⟩)
  -- Core surface `coreSurface'` (compact, `⊆ thickSet`, `IsSmooth2DTrace`, contains core boundary)
  let coreSet : Set M :=
    baseM '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
      {q : StandardHandle | (q.2 : Euc 2) = 0})) ∪
    ⋃ j : Fin S.toThickened.genus, torusM j '' modelPuncturedTorusCore
  have hcore_sub_thick : coreSet ⊆ thickSet :=
    union_subset (subset_union_of_subset_left (Set.image_mono (Set.image_mono inter_subset_left)) _)
      (subset_union_of_subset_right (iUnion_mono fun j => Set.image_mono (by
        rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩)) _)
  have hcore_cpt : IsCompact coreSet := by
    have hcpt_b : IsCompact (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
        {q : StandardHandle | (q.2 : Euc 2) = 0})) :=
      ((isCompact_puncturedDiscBase S.toThickened.genus S.genus_pos).inter_right
        (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image
        isEmbedding_handleToEuc4.continuous
    have hcpt_t : IsCompact modelPuncturedTorusCore := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
      have hcl : IsClosed torusPunctured2D :=
        isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
           (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      have hcont : Continuous (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) := by
        unfold torusThickMap
        simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
        exact contDiff_euc2ProdToEuc4.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      exact hcl.isCompact.image hcont
    exact (hcpt_b.image_of_continuousOn (hbaseM_cd.continuousOn.mono
        ((Set.image_mono inter_subset_left).trans hbase_sub_dom))).union
      (isCompact_iUnion fun j => hcpt_t.image_of_continuousOn ((htorusM_cd j).continuousOn.mono
        ((show modelPuncturedTorusCore ⊆ modelPuncturedTorus4D from by
          rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩).trans
          (htorus_sub_dom j))))
  have hcore_trace : IsSmooth2DTrace coreSet := by
    have hbase_trace : IsSmooth2DTrace (baseM '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
        {q : StandardHandle | (q.2 : Euc 2) = 0}))) := by
      let emb0 : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (u, 0)
      have hemb0_cd : ContDiff ℝ ∞ emb0 := contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
      let Vb : Set (Euc 2) := emb0 ⁻¹' baseDom
      let Ab : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus ≤ ‖u - punctureCenter S.toThickened.genus j‖}
      have hAb_eq : baseM '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
          {q : StandardHandle | (q.2 : Euc 2) = 0})) = (baseM ∘ emb0) '' Ab := by
        ext y; constructor
        · rintro ⟨_, ⟨q, ⟨hq_punc, hqv⟩, rfl⟩, rfl⟩
          refine ⟨q.1.1, ⟨mem_closedBall_zero_iff.mp q.1.2, hq_punc⟩, ?_⟩
          change baseM (euc2ProdToEuc4 (q.1.1, 0)) = baseM (handleToEuc4 q)
          unfold handleToEuc4; rw [hqv]
        · rintro ⟨u, ⟨hu1, hup⟩, rfl⟩
          let q : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          exact ⟨handleToEuc4 q, ⟨q, ⟨hup, rfl⟩, rfl⟩, rfl⟩
      have hAb_sub : Ab ⊆ Vb := fun u hu => by
        let q : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact hbase_sub_dom ⟨q, hu.2, rfl⟩
      rw [hAb_eq]
      exact isSmooth2DTrace_of_contMDiffOn_euc2 (hbaseDom_open.preimage hemb0_cd.continuous) hAb_sub
        (hbaseM_cd.comp hemb0_cd.contMDiff.contMDiffOn fun _ hz => hz)
    have htor_trace : ∀ j : Fin S.toThickened.genus, IsSmooth2DTrace (torusM j '' modelPuncturedTorusCore) := fun j => by
      let paramT : Euc 2 → Euc4 := fun t =>
        torusThickMap (rotAngle2D (t 0) torusBaseE0) (rotAngle2D (t 1) torusBaseE0) 0
      have hparamT_cd : ContDiff ℝ ∞ paramT := by
        unfold paramT torusThickMap
        simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
        have hrot : ContDiff ℝ ∞ (fun s : ℝ => rotAngle2D s torusBaseE0) := by
          have hpi : ContDiff ℝ ∞ (fun s : ℝ => fun i : Fin 2 => ![Real.cos s, Real.sin s] i) := by
            refine contDiff_pi.mpr fun i => ?_; fin_cases i
            · exact Real.contDiff_cos
            · exact Real.contDiff_sin
          have hEq : (fun s : ℝ => rotAngle2D s torusBaseE0) =
              fun s => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => ![Real.cos s, Real.sin s] i) := by
            funext s; exact rotAngle2D_torusBaseE0 s
          rw [hEq]; exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
        have h1 := hrot.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        have h2 := hrot.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        exact contDiff_euc2ProdToEuc4.comp (h1.prodMk h2)
      let Vt : Set (Euc 2) := paramT ⁻¹' torusDom j
      let At : Set (Euc 2) := paramT ⁻¹' modelPuncturedTorusCore
      have hAt_sub : At ⊆ Vt := fun t ht => htorus_sub_dom j (by
        rcases ht with ⟨q, hq, hEq⟩
        exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, hEq⟩)
      have hAt_eq : torusM j '' modelPuncturedTorusCore = (torusM j ∘ paramT) '' At := by
        ext y; constructor
        · rintro ⟨_, ⟨⟨θ, φ⟩, hq, rfl⟩, rfl⟩
          have hex : ∀ u : BoundaryS1, ∃ a : ℝ, rotAngle2D a torusBaseE0 = (u : Euc 2) := fun u => by
            let z : ℂ := ⟨(u : Euc 2) 0, (u : Euc 2) 1⟩
            have hzn : ‖z‖ = 1 := by
              have h1 := EuclideanSpace.norm_sq_eq (u : Euc 2)
              rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp u.2] at h1
              simp only [Real.norm_eq_abs, sq_abs] at h1
              have h2 : ‖z‖ ^ 2 = ((u : Euc 2) 0) ^ 2 + ((u : Euc 2) 1) ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
              have h3 : ‖z‖ ^ 2 = 1 := by linarith
              nlinarith [norm_nonneg z]
            refine ⟨z.arg, ?_⟩
            rw [rotAngle2D_torusBaseE0]
            ext i; fin_cases i
            · simpa [z, hzn] using Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hzn; norm_num at hzn)
            · simpa [z, hzn] using Complex.sin_arg z
          obtain ⟨a, ha⟩ := hex θ
          obtain ⟨c, hc⟩ := hex φ
          let t : Euc 2 := WithLp.toLp 2 ![a, c]
          have htEq : paramT t = torusThickMap θ.1 φ.1 0 := by
            simp only [paramT, t, Matrix.cons_val_zero, Matrix.cons_val_one, ha, hc]
          exact ⟨t, ⟨(θ, φ), hq, htEq.symm⟩, by simp [htEq]⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨paramT t, ht, rfl⟩
      rw [hAt_eq]
      exact isSmooth2DTrace_of_contMDiffOn_euc2 ((htorusDom_open j).preimage hparamT_cd.continuous) hAt_sub
        ((htorusM_cd j).comp hparamT_cd.contMDiff.contMDiffOn fun _ hz => hz)
    have hUnion_eq : (⋃ j : Fin S.toThickened.genus, torusM j '' modelPuncturedTorusCore) =
        ⋃ j ∈ (Finset.univ : Finset (Fin S.toThickened.genus)), torusM j '' modelPuncturedTorusCore := by
      ext y; simp
    exact hbase_trace.union (hUnion_eq ▸ isSmooth2DTrace_biUnion_finset Finset.univ fun j _ => htor_trace j)
  -- Basis attaching regions `basisA'` and `basisB'`
  have hαB : |-Real.arcsin (8 * α)| ≤ 1 / 16 := by rw [abs_neg]; exact hαAB.1
  let basisA' : Fin S.toThickened.genus → FramedDiskBoundary M K := fun j =>
    (S.toThickened.basisA j).subDisc hαAB.1 hρ0 hρ
  let basisB' : Fin S.toThickened.genus → FramedDiskBoundary M K := fun j =>
    (S.toThickened.basisB j).subDisc hαB hρ0 hρ
  have h8α_le1 : |8 * α| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hbasisA_eq : ∀ (j : Fin S.toThickened.genus) (p : attachingRegion),
      (basisA' j).map p = torusM j (torusBasisAMap p) := fun j p => by
    change (S.toThickened.basisA j).map (subDiscAttachingCoord hαAB.1 hρ0 hρ p) =
      S.torusMap j (torusStripMap α ρ (torusBasisAMap p))
    rw [S.basisA_eq j, torusStripMap_basisA hα16 hρ0 hρ p]
    congr 1; unfold torusBasisAMap subDiscAttachingCoord
    simp only [Real.sin_arcsin (abs_le.mp h8α_le1).1 (abs_le.mp h8α_le1).2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hbasisB_eq : ∀ (j : Fin S.toThickened.genus) (p : attachingRegion),
      (basisB' j).map p = torusM j (torusBasisBMap p) := fun j p => by
    change (S.toThickened.basisB j).map (subDiscAttachingCoord hαB hρ0 hρ p) =
      S.torusMap j (torusStripMap α ρ (torusBasisBMap p))
    rw [S.basisB_eq j, torusStripMap_basisB hα16 hρ0 hρ p]
    congr 1; unfold torusBasisBMap subDiscAttachingCoord
    simp only [Real.sin_neg, Real.sin_arcsin (abs_le.mp h8α_le1).1 (abs_le.mp h8α_le1).2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hbasisA_mem_tor : ∀ (j : Fin S.toThickened.genus) (p : attachingRegion),
      torusBasisAMap p ∈ modelPuncturedTorus4D ∧
        (1 / 16 : ℝ) < ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := fun j p => by
    have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hφ0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0 ≤ -(1 / 2) := by
      rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
      have hcos : 1 - ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 / 2 ≤
          Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := Real.one_sub_sq_div_two_le_cos
      nlinarith [sq_abs ((p.1.2 : Euc 2) 0), (abs_le.mp hw0).1, (abs_le.mp hw0).2]
    have hφ_dist : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hgt : (1 / 16 : ℝ) < ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]
    let θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact ⟨⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩, hgt⟩
  have hbasisB_mem_tor : ∀ (j : Fin S.toThickened.genus) (p : attachingRegion),
      torusBasisBMap p ∈ modelPuncturedTorus4D ∧
        (1 / 16 : ℝ) < ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
          ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 := fun j p => by
    have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hθ0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0 ≤ -(1 / 2) := by
      rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
      have hcos : 1 - ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 / 2 ≤
          Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := Real.one_sub_sq_div_two_le_cos
      nlinarith [sq_abs ((p.1.2 : Euc 2) 0), (abs_le.mp hw0).1, (abs_le.mp hw0).2]
    have hθ_dist : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hgt : (1 / 16 : ℝ) < ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
        ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]
    let θ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let φ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    exact ⟨⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩, hgt⟩
  have htor_not_int_of_bdry : ∀ (j : Fin S.toThickened.genus) {θ φ : BoundaryS1} {v : ClosedD2},
      (1 / 16 : ℝ) < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖(v : Euc 2)‖ = 1 →
      torusM j (torusThickMap θ.1 φ.1 v.1) ∉ intSet' := by
    intro j θ φ v hgt hv1 hmem
    have htorMem : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D := ⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩
    have hnotBase : torusM j (torusThickMap θ.1 φ.1 v.1) ∉
        baseM '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) := by
      intro hb
      have hinter : torusM j (torusThickMap θ.1 φ.1 v.1) ∈
          baseM '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) := by
        rw [← hbase_inter_torus j]; exact ⟨hb, ⟨_, htorMem, rfl⟩⟩
      rcases hinter with ⟨_, ⟨q, hq_seam, rfl⟩, hEq⟩
      let uDir : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ •
          ((q.1 : Euc 2) - punctureCenter S.toThickened.genus j), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (punctureRadius_pos S.genus_pos), hq_seam, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne']⟩
      let qAtt : attachingRegion := ⟨(boundaryS1ToD2 uDir, q.2), uDir.2⟩
      have hq_eq : punctureSeamMap S.toThickened.genus S.genus_pos j qAtt = q := by
        apply Prod.ext
        · apply Subtype.ext
          change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus •
            ((punctureRadius S.toThickened.genus)⁻¹ • ((q.1 : Euc 2) - punctureCenter S.toThickened.genus j)) = q.1.1
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hq_eq, hseam_glue j qAtt] at hEq
      let qT := S.seamParam j uDir
      have hEqT : torusThickMap qT.1.1.1 qT.1.2.1 q.2.1 = torusThickMap θ.1 φ.1 v.1 :=
        htorus_inj j ⟨(qT.1, q.2), ⟨le_of_eq qT.2.symm, trivial⟩, rfl⟩ htorMem hEq
      have hinv1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp qT.1.1.2)
        (mem_sphere_zero_iff_norm.mp qT.1.2.2) (mem_closedBall_zero_iff.mp q.2.2)
      have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      have hθEq : (qT.1.1 : Euc 2) = θ.1 := by rw [← hinv1.1, hEqT, hinv2.1]
      have hφEq : (qT.1.2 : Euc 2) = φ.1 := by rw [← hinv1.2.1, hEqT, hinv2.2.1]
      have hbd : ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 := by
        rw [← hθEq, ← hφEq]; exact qT.2
      linarith
    rcases hmem with (h1 | h2) | h3
    · exact hnotBase (Set.image_mono (Set.image_mono (show handleInterior ∩
        {p : StandardHandle | ∀ j' : Fin S.toThickened.genus,
          punctureRadius S.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j'‖} ⊆
        puncturedDiscBase S.toThickened.genus S.genus_pos from fun q hq j' => le_of_lt (hq.2 j'))) h1)
    · rcases mem_iUnion.mp h2 with ⟨j', _, ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', hv'⟩, rfl⟩, hEq⟩
      by_cases hjEq : j' = j
      · subst j'
        have hEqT : torusThickMap θ'.1 φ'.1 v'.1 = torusThickMap θ.1 φ.1 v.1 :=
          htorus_inj j ⟨((θ', φ'), v'), ⟨torusPuncturedInt2D_subset hq', trivial⟩, rfl⟩ htorMem hEq
        have hinv1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2)
          (mem_sphere_zero_iff_norm.mp φ'.2) (mem_closedBall_zero_iff.mp v'.2)
        have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
        have hvEq : (v' : Euc 2) = v.1 := by rw [← hinv1.2.2, hEqT, hinv2.2.2]
        have hvlt : ‖(v : Euc 2)‖ < 1 := by rw [← hvEq]; exact mem_ball_zero_iff.mp hv'
        linarith
      · exact Set.disjoint_left.mp (htorus_pw hjEq)
          ⟨_, ⟨((θ', φ'), v'), ⟨torusPuncturedInt2D_subset hq', trivial⟩, rfl⟩, rfl⟩
          (hEq ▸ ⟨_, htorMem, rfl⟩)
    · rcases mem_iUnion.mp h3 with ⟨j', _, ⟨q, ⟨hq_seam, -⟩, rfl⟩, hEq⟩
      have hq_punc : q ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
        punctureSeam_subset_puncturedDiscBase S.genus_pos j' hq_seam
      exact hnotBase (hEq ▸ ⟨handleToEuc4 q, ⟨q, hq_punc, rfl⟩, rfl⟩)
  have hbasisA_bdry : ∀ j : Fin S.toThickened.genus,
      Set.range (basisA' j).map ⊆ torusM j '' modelPuncturedTorus4D \ intSet' := fun j => by
    rintro _ ⟨p, rfl⟩
    rw [hbasisA_eq j p]
    obtain ⟨hmem, hgt⟩ := hbasisA_mem_tor j p
    refine ⟨⟨_, hmem, rfl⟩, ?_⟩
    let θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact htor_not_int_of_bdry j (θ := θ) (φ := φ) (v := v) hgt (by simp [v, norm_rotAngle2D, norm_torusBaseE0])
  have hbasisB_bdry : ∀ j : Fin S.toThickened.genus,
      Set.range (basisB' j).map ⊆ torusM j '' modelPuncturedTorus4D \ intSet' := fun j => by
    rintro _ ⟨p, rfl⟩
    rw [hbasisB_eq j p]
    obtain ⟨hmem, hgt⟩ := hbasisB_mem_tor j p
    refine ⟨⟨_, hmem, rfl⟩, ?_⟩
    let θ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let φ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    exact htor_not_int_of_bdry j (θ := θ) (φ := φ) (v := v) hgt (by simp [v, norm_rotAngle2D, norm_torusAntiE0])
  let T' : ThickenedSurface4D (b.subDisc hα16 hρ0 hρ) :=
    { genus := S.toThickened.genus
      thickening := thickSet
      isCompact_thickening := hthick_cpt
      disjoint_K := S.toThickened.disjoint_K.mono_left hthick_sub
      bdry_subset := by
        rintro _ ⟨p, rfl⟩
        rw [← hagrees_b p]
        refine Or.inl ⟨handleToEuc4 p.1, ⟨p.1, fun j => ?_, rfl⟩, rfl⟩
        by_contra hlt; push Not at hlt
        have h1 := punctureBall_norm_lt_quarter S.genus_pos j hlt.le
        have h2 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        linarith
      intSet := intSet'
      isOpen_intSet := hint_open
      intSet_subset := hint_sub_thick
      coreSurface := coreSet
      isCompact_coreSurface := hcore_cpt
      coreSurface_subset := hcore_sub_thick
      isSmooth2DTrace_core := hcore_trace
      core_bdry_subset := by
        rintro _ ⟨z, -, rfl⟩
        let p : attachingRegion := ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
        change (b.subDisc hα16 hρ0 hρ).map p ∈ coreSet
        rw [← hagrees_b p]
        refine Or.inl ⟨handleToEuc4 p.1, ⟨p.1, ⟨fun j => ?_, rfl⟩, rfl⟩, rfl⟩
        by_contra hlt; push Not at hlt
        have h1 := punctureBall_norm_lt_quarter S.genus_pos j hlt.le
        have h2 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
        linarith
      basisA := basisA'
      basisB := basisB'
      basisA_subset := fun j => (hbasisA_bdry j).trans (sdiff_subset.trans
        (subset_union_of_subset_right (subset_iUnion (fun j' => torusM j' '' modelPuncturedTorus4D) j) _))
      basisB_subset := fun j => (hbasisB_bdry j).trans (sdiff_subset.trans
        (subset_union_of_subset_right (subset_iUnion (fun j' => torusM j' '' modelPuncturedTorus4D) j) _))
      basis_pairwiseDisjoint := fun x y hxy => by
        have h0 := S.toThickened.basis_pairwiseDisjoint hxy
        cases x <;> cases y <;>
          (dsimp only [Sum.elim, basisA', basisB', FramedDiskBoundary.subDisc] at h0 ⊢;
           exact h0.mono (Set.range_comp_subset_range _ _) (Set.range_comp_subset_range _ _)) }
  exact
    { toThickened := T'
      genus_pos := S.genus_pos
      baseMap := baseM
      baseOpenDom := baseDom
      isOpen_baseOpenDom := hbaseDom_open
      contMDiffOn_baseMap := hbaseM_cd
      bij_fderiv_baseMap := hbaseM_bij
      base_subset_dom := hbase_sub_dom
      injOn_base := hbase_inj
      agrees_b := hagrees_b
      torusMap := torusM
      torusOpenDom := torusDom
      isOpen_torusOpenDom := htorusDom_open
      contMDiffOn_torusMap := htorusM_cd
      bij_fderiv_torusMap := htorusM_bij
      torus_subset_dom := htorus_sub_dom
      injOn_torus := htorus_inj
      torus_pw_disjoint := htorus_pw
      seamParam := S.seamParam
      seam_glue := hseam_glue
      base_inter_torus := hbase_inter_torus
      thickening_eq := rfl
      intSet_eq := rfl
      coreSurface_eq := rfl
      basisA_subset_bdry := hbasisA_bdry
      basisB_subset_bdry := hbasisB_bdry
      basisA_eq := hbasisA_eq
      basisB_eq := hbasisB_eq }

lemma SmoothModelSurfaceStage4D.subStage_thickening_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (S.subStage hα hρ0 hρ).toThickened.thickening ⊆ S.toThickened.thickening := by
  have hα16 : |α| ≤ 1 / 16 := by linarith
  rw [(S.subStage hα hρ0 hρ).thickening_eq, S.thickening_eq]
  refine union_subset (subset_union_of_subset_left ?_ _) (subset_union_of_subset_right (iUnion_mono fun j => ?_) _)
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    let v' : ClosedD2 := ⟨normalStripBlendMap α ρ p.1.1 p.2.1,
      mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρ0 hρ
        (mem_closedBall_zero_iff.mp p.2.2))⟩
    refine ⟨handleToEuc4 (p.1, v'), ⟨(p.1, v'), hp, rfl⟩, ?_⟩
    change S.baseMap (handleToEuc4 (p.1, v')) = S.baseMap (baseStripMap4D α ρ (handleToEuc4 p))
    congr 1; simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
  · change (S.torusMap j ∘ torusStripMap α ρ) '' modelPuncturedTorus4D ⊆ S.torusMap j '' modelPuncturedTorus4D
    rw [Set.image_comp]; exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ)

lemma SmoothModelSurfaceStage4D.subStage_intSet_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (S.subStage hα hρ0 hρ).toThickened.intSet ⊆ S.toThickened.intSet := by
  have hα16 : |α| ≤ 1 / 16 := by linarith
  rw [(S.subStage hα hρ0 hρ).intSet_eq, S.intSet_eq]
  refine union_subset (union_subset ?_ ?_) ?_
  · refine subset_union_of_subset_left (subset_union_of_subset_left ?_ _) _
    rintro _ ⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpp⟩, rfl⟩, rfl⟩
    have hv' : ‖normalStripBlendMap α ρ p.1.1 p.2.1‖ < 1 :=
      normalStripBlendMap_maps_openD2 hα16 hρ0 hρ (mem_ball_zero_iff.mp hp2)
    let v' : ClosedD2 := ⟨normalStripBlendMap α ρ p.1.1 p.2.1, mem_closedBall_zero_iff.mpr hv'.le⟩
    refine ⟨handleToEuc4 (p.1, v'), ⟨(p.1, v'), ⟨⟨hp1, mem_ball_zero_iff.mpr hv'⟩, hpp⟩, rfl⟩, ?_⟩
    change S.baseMap (handleToEuc4 (p.1, v')) = S.baseMap (baseStripMap4D α ρ (handleToEuc4 p))
    congr 1; simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
  · refine subset_union_of_subset_left (subset_union_of_subset_right (iUnion_mono fun j => ?_) _) _
    change (S.torusMap j ∘ torusStripMap α ρ) '' modelPuncturedTorus4DInt ⊆ S.torusMap j '' modelPuncturedTorus4DInt
    rw [Set.image_comp]; exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4DInt hα16 hρ0 hρ)
  · refine subset_union_of_subset_right (iUnion_mono fun j => ?_) _
    rintro _ ⟨_, ⟨p, ⟨hp_seam, hp2⟩, rfl⟩, rfl⟩
    have hv' : ‖normalStripBlendMap α ρ p.1.1 p.2.1‖ < 1 :=
      normalStripBlendMap_maps_openD2 hα16 hρ0 hρ (mem_ball_zero_iff.mp hp2)
    let v' : ClosedD2 := ⟨normalStripBlendMap α ρ p.1.1 p.2.1, mem_closedBall_zero_iff.mpr hv'.le⟩
    refine ⟨handleToEuc4 (p.1, v'), ⟨(p.1, v'), ⟨hp_seam, mem_ball_zero_iff.mpr hv'⟩, rfl⟩, ?_⟩
    change S.baseMap (handleToEuc4 (p.1, v')) = S.baseMap (baseStripMap4D α ρ (handleToEuc4 p))
    congr 1; simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']

lemma SmoothModelSurfaceStage4D.subStage_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α₁ α₂ ρ : ℝ} (hα₁ : |α₁| ≤ 1 / 200) (hα₂ : |α₂| ≤ 1 / 200)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hsep : 5 * ρ ≤ |α₁ - α₂|) :
    Disjoint (S.subStage hα₁ hρ0 hρ).toThickened.thickening
      (S.subStage hα₂ hρ0 hρ).toThickened.thickening := by
  have hα₁' : |α₁| ≤ 1 / 16 := by linarith
  have hα₂' : |α₂| ≤ 1 / 16 := by linarith
  have hbase_mem : ∀ {α : ℝ} (hα : |α| ≤ 1 / 16) {p : StandardHandle},
      p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
      baseStripMap4D α ρ (handleToEuc4 p) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    intro α hα p hp
    let v' : ClosedD2 := ⟨normalStripBlendMap α ρ p.1.1 p.2.1,
      mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα hρ0 hρ (mem_closedBall_zero_iff.mp p.2.2))⟩
    exact ⟨(p.1, v'), hp, by simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']⟩
  have hbase_vs_tor : ∀ {β₁ β₂ : ℝ} (hβ₁ : |β₁| ≤ 1 / 16) (hβ₂ : |β₂| ≤ 1 / 16)
      (hsep' : 5 * ρ ≤ |β₁ - β₂|) (j : Fin S.toThickened.genus),
      Disjoint ((S.baseMap ∘ baseStripMap4D β₁ ρ) '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))
        ((S.torusMap j ∘ torusStripMap β₂ ρ) '' modelPuncturedTorus4D) := by
    intro β₁ β₂ hβ₁ hβ₂ hsep' j
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨z, hz, hEq⟩
    dsimp only [Function.comp_apply] at hEq
    have hmem : S.baseMap (baseStripMap4D β₁ ρ (handleToEuc4 p)) ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) := by
      refine ⟨⟨_, hbase_mem hβ₁ hp, rfl⟩, ?_⟩
      rw [← hEq]; exact ⟨_, torusStripMap_maps_modelPuncturedTorus4D hβ₂ hρ0 hρ ⟨z, hz, rfl⟩, rfl⟩
    rw [S.base_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨q, hq_seam, rfl⟩, hbase_eq⟩
    have hq_punc := punctureSeam_subset_puncturedDiscBase S.genus_pos j hq_seam
    have hzEq : handleToEuc4 q = baseStripMap4D β₁ ρ (handleToEuc4 p) :=
      S.injOn_base ⟨q, hq_punc, rfl⟩ (hbase_mem hβ₁ hp) hbase_eq
    have huEq : (q.1 : Euc 2) = (p.1 : Euc 2) := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).1) hzEq
      simpa [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hp_seam : p ∈ punctureSeam S.toThickened.genus j := by
      change ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus
      rw [← huEq]; exact hq_seam
    let uDir : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ •
        ((q.1 : Euc 2) - punctureCenter S.toThickened.genus j), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (punctureRadius_pos S.genus_pos), hq_seam, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne']⟩
    let qAtt : attachingRegion := ⟨(boundaryS1ToD2 uDir, q.2), uDir.2⟩
    have hq_eq : punctureSeamMap S.toThickened.genus S.genus_pos j qAtt = q := by
      apply Prod.ext
      · apply Subtype.ext
        change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus •
          ((punctureRadius S.toThickened.genus)⁻¹ • ((q.1 : Euc 2) - punctureCenter S.toThickened.genus j)) = q.1.1
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
      · rfl
    have htorEq : S.torusMap j (torusStripMap β₂ ρ z) = S.torusMap j (torusThickMap
        (S.seamParam j uDir).1.1.1 (S.seamParam j uDir).1.2.1 q.2.1) := by
      rw [hEq, ← hbase_eq]
      nth_rw 1 [← hq_eq]
      rw [S.seam_glue j qAtt]
      rfl
    have hEqT : torusStripMap β₂ ρ z = torusThickMap (S.seamParam j uDir).1.1.1 (S.seamParam j uDir).1.2.1 q.2.1 :=
      S.injOn_torus j (torusStripMap_maps_modelPuncturedTorus4D hβ₂ hρ0 hρ ⟨z, hz, rfl⟩)
        ⟨((S.seamParam j uDir).1, q.2), ⟨le_of_eq (S.seamParam j uDir).2.symm, trivial⟩, rfl⟩ htorEq
    rcases hz with ⟨⟨⟨θ, φ⟩, v₂⟩, ⟨_, _⟩, rfl⟩
    have hv₂ : ‖(v₂ : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
    have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp (S.seamParam j uDir).1.1.2)
      (mem_sphere_zero_iff_norm.mp (S.seamParam j uDir).1.2.2) (mem_closedBall_zero_iff.mp q.2.2)
    have hq2_eq : (q.2 : Euc 2) = normalStripMap β₂ ρ v₂.1 := by
      have hts := torusStripMap_on_thick (α := β₂) (ρ := ρ) (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) hv₂
      rw [hts] at hEqT
      have hinvS := torusThickInv_leftInverse
        (by rw [norm_circlePinchMap (thetaPinchScale ρ v₂.1), mem_sphere_zero_iff_norm.mp θ.2])
        (by rw [norm_circlePinchMap (phiPinchScale ρ v₂.1), mem_sphere_zero_iff_norm.mp φ.2])
        (normalStripMap_maps_closedD2 hβ₂ hρ0 hρ hv₂)
      have := congrArg torusThickInvV hEqT
      rw [hinvS.2.2, hinv2.2.2] at this
      exact this.symm
    have hq2_eq1 : (q.2 : Euc 2) = normalStripMap β₁ ρ p.2.1 := by
      have h1 := congrArg (fun w => (euc4ToEuc2Prod w).2) hzEq
      simp only [handleToEuc4, baseStripMap4D, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hu_le : ‖(p.1 : Euc 2)‖ ≤ 1 / 2 := (punctureBall_norm_lt_quarter S.genus_pos j (le_of_eq hp_seam)).le.trans (by norm_num)
      rwa [normalStripBlendMap_eq_strip hu_le] at h1
    have hy : (normalStripMap β₁ ρ p.2.1) 1 = (normalStripMap β₂ ρ v₂.1) 1 :=
      congrArg (fun w : Euc 2 => w 1) (hq2_eq1.symm.trans hq2_eq)
    have h1 : |(normalStripMap β₁ ρ p.2.1) 1 - Real.sin β₁| ≤ 2 * ρ := by
      have := normalStripBlendMap_y_in_band hβ₁ hρ0 hρ (u := (0 : Euc 2)) (mem_closedBall_zero_iff.mp p.2.2)
      rwa [normalStripBlendMap_eq_strip (by simp)] at this
    have h2 : |(normalStripMap β₂ ρ v₂.1) 1 - Real.sin β₂| ≤ 2 * ρ := by
      have := normalStripBlendMap_y_in_band hβ₂ hρ0 hρ (u := (0 : Euc 2)) hv₂
      rwa [normalStripBlendMap_eq_strip (by simp)] at this
    exact sin_band_disjoint hβ₁ hβ₂ hρ0 hsep' h1 (hy ▸ h2)
  rw [(S.subStage hα₁ hρ0 hρ).thickening_eq, (S.subStage hα₂ hρ0 hρ).thickening_eq]
  refine Disjoint.union_left (Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun j => hbase_vs_tor hα₁' hα₂' hsep j))
    (disjoint_iUnion_left.mpr fun j₁ => Disjoint.union_right (hbase_vs_tor hα₂' hα₁' (by rwa [abs_sub_comm]) j₁).symm
      (disjoint_iUnion_right.mpr fun j₂ => ?_))
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
    have hEqE := S.injOn_base (hbase_mem hα₁' hp₁) (hbase_mem hα₂' hp₂) hEq.symm
    exact Set.disjoint_left.mp (baseStripMap4D_y_disjoint hα₁' hα₂' hρ0 hρ hsep)
      ⟨handleToEuc4 p₁, ⟨p₁, trivial, rfl⟩, rfl⟩ (hEqE ▸ ⟨handleToEuc4 p₂, ⟨p₂, trivial, rfl⟩, rfl⟩)
  · by_cases hj : j₁ = j₂
    · subst j₂
      rw [Set.disjoint_left]
      rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      have hEqT := S.injOn_torus j₁ (torusStripMap_maps_modelPuncturedTorus4D hα₁' hρ0 hρ ⟨z₁, hz₁, rfl⟩)
        (torusStripMap_maps_modelPuncturedTorus4D hα₂' hρ0 hρ ⟨z₂, hz₂, rfl⟩) hEq.symm
      exact Set.disjoint_left.mp (torusStripMap_y_disjoint hα₁' hα₂' hρ0 hρ hsep)
        ⟨z₁, hz₁, rfl⟩ (hEqT ▸ ⟨z₂, hz₂, rfl⟩)
    · refine (S.torus_pw_disjoint hj).mono ?_ ?_
      · change (S.torusMap j₁ ∘ torusStripMap α₁ ρ) '' modelPuncturedTorus4D ⊆ S.torusMap j₁ '' modelPuncturedTorus4D
        rw [Set.image_comp]; exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hα₁' hρ0 hρ)
      · change (S.torusMap j₂ ∘ torusStripMap α₂ ρ) '' modelPuncturedTorus4D ⊆ S.torusMap j₂ '' modelPuncturedTorus4D
        rw [Set.image_comp]; exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hα₂' hρ0 hρ)

/-- Coordinate `-π/2` normal-fiber rotation on `attachingRegion`: `(u, (v₀, v₁)) ↦ (u, (v₁, -v₀))`. -/
def rotNegPiDivTwoAttachingCoord (p : attachingRegion) : attachingRegion :=
  ⟨(p.1.1, ⟨rotAngle2D (-(Real.pi / 2)) p.1.2.1, by
    rw [mem_closedBall_zero_iff, norm_rotAngle2D]; exact mem_closedBall_zero_iff.mp p.1.2.2⟩), p.2⟩

lemma isEmbedding_rotNegPiDivTwoAttachingCoord :
    Topology.IsEmbedding rotNegPiDivTwoAttachingCoord := by
  have hcpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed attachingRegion :=
      (isCompact_sphere (0 : Euc 2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hcont : Continuous rotNegPiDivTwoAttachingCoord := by
    refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk ?_ _)) _
    have hv : Continuous (fun p : attachingRegion => (p.1.2 : Euc 2)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hpi : Continuous (fun p : attachingRegion => fun i : Fin 2 =>
        ![Real.cos (-(Real.pi / 2)) * (p.1.2 : Euc 2) 0 - Real.sin (-(Real.pi / 2)) * (p.1.2 : Euc 2) 1,
          Real.sin (-(Real.pi / 2)) * (p.1.2 : Euc 2) 0 + Real.cos (-(Real.pi / 2)) * (p.1.2 : Euc 2) 1] i) := by
      refine continuous_pi fun i => ?_; fin_cases i
      · exact (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv)).sub
          (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))
      · exact (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv)).add
          (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
  have hinj : Function.Injective rotNegPiDivTwoAttachingCoord := fun p₁ p₂ h => by
    have hu : p₁.1.1 = p₂.1.1 := by simpa [rotNegPiDivTwoAttachingCoord] using congrArg (fun q : attachingRegion => q.1.1) h
    have hv : rotAngle2D (-(Real.pi / 2)) p₁.1.2.1 = rotAngle2D (-(Real.pi / 2)) p₂.1.2.1 := by
      simpa [rotNegPiDivTwoAttachingCoord] using congrArg (fun q : attachingRegion => (q.1.2 : Euc 2)) h
    have hv' : (p₁.1.2 : Euc 2) = p₂.1.2.1 := by
      have h1 := congrArg (rotAngle2D (Real.pi / 2)) hv
      have hadd : ∀ w : Euc 2, rotAngle2D (Real.pi / 2) (rotAngle2D (-(Real.pi / 2)) w) = w := fun w => by
        rw [← rotAngle2D_add]; simp [rotAngle2D_zero]
      rwa [hadd, hadd] at h1
    exact Subtype.ext (Prod.ext hu (Subtype.ext hv'))
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- `-π/2`-rotated framed boundary `b.rotNegPiDivTwo`. -/
def FramedDiskBoundary.rotNegPiDivTwo {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) : FramedDiskBoundary M K where
  map := b.map ∘ rotNegPiDivTwoAttachingCoord
  isEmbedding := b.isEmbedding.comp isEmbedding_rotNegPiDivTwoAttachingCoord
  disjoint_obstacle := b.disjoint_obstacle.mono_left (Set.range_comp_subset_range _ _)

/-- Rotating the base outer collar of `S` by `collarRotMap (-(π/2))` keeps `thickening`, `intSet`,
`coreSurface`, `torusMap`, `basisA`, and `basisB` **100% IDENTICAL** while rotating `b` by `-π/2`! -/
def SmoothModelSurfaceStage4D.rotNegPiDivTwo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) :
    SmoothModelSurfaceStage4D b.rotNegPiDivTwo := by
  let rotC := collarRotMap (-(Real.pi / 2))
  let rotInv := collarRotMap (Real.pi / 2)
  have hrot_cd : ContDiff ℝ ∞ rotC := contDiff_collarRotMap _
  have hrot_bij : ∀ z, Function.Bijective (fderiv ℝ rotC z) := collarRotMap_bijective_fderiv _
  have hrot_left : ∀ z, rotInv (rotC z) = z := fun z => by
    have := collarRotMap_comp_neg (-(Real.pi / 2)) z
    simpa [rotC, rotInv, neg_neg] using this
  have hrot_right : ∀ z, rotC (rotInv z) = z := fun z => by
    have := collarRotMap_comp_neg (Real.pi / 2) z
    simpa [rotC, rotInv] using this
  have hrot_norm : ∀ z : Euc4,
      (euc4ToEuc2Prod (rotC z)).1 = (euc4ToEuc2Prod z).1 ∧
      ‖(euc4ToEuc2Prod (rotC z)).2‖ = ‖(euc4ToEuc2Prod z).2‖ := fun z => by
    unfold rotC collarRotMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨rfl, norm_rotAngle2D _ _⟩
  have hrotInv_norm : ∀ z : Euc4,
      (euc4ToEuc2Prod (rotInv z)).1 = (euc4ToEuc2Prod z).1 ∧
      ‖(euc4ToEuc2Prod (rotInv z)).2‖ = ‖(euc4ToEuc2Prod z).2‖ := fun z => by
    unfold rotInv collarRotMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨rfl, norm_rotAngle2D _ _⟩
  have hrot_punc_img : rotC '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) =
      handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    ext z; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hn := hrot_norm (handleToEuc4 p)
      have hu : (euc4ToEuc2Prod (rotC (handleToEuc4 p))).1 = p.1.1 := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hn.1
      have hv : ‖(euc4ToEuc2Prod (rotC (handleToEuc4 p))).2‖ ≤ 1 := by
        rw [hn.2]; simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      let q : StandardHandle := (p.1, ⟨(euc4ToEuc2Prod (rotC (handleToEuc4 p))).2, mem_closedBall_zero_iff.mpr hv⟩)
      exact ⟨q, hp, by unfold handleToEuc4; rw [← hu]; exact euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    · rintro ⟨p, hp, rfl⟩
      have hn := hrotInv_norm (handleToEuc4 p)
      have hu : (euc4ToEuc2Prod (rotInv (handleToEuc4 p))).1 = p.1.1 := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hn.1
      have hv : ‖(euc4ToEuc2Prod (rotInv (handleToEuc4 p))).2‖ ≤ 1 := by
        rw [hn.2]; simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      let q : StandardHandle := (p.1, ⟨(euc4ToEuc2Prod (rotInv (handleToEuc4 p))).2, mem_closedBall_zero_iff.mpr hv⟩)
      have hqEq : handleToEuc4 q = rotInv (handleToEuc4 p) := by
        unfold handleToEuc4; rw [← hu]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
      exact ⟨handleToEuc4 q, ⟨q, hp, rfl⟩, by rw [hqEq, hrot_right]⟩
  have hrot_int_img : rotC '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j‖})) =
      handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j‖}) := by
    ext z; constructor
    · rintro ⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpp⟩, rfl⟩, rfl⟩
      have hn := hrot_norm (handleToEuc4 p)
      have hu : (euc4ToEuc2Prod (rotC (handleToEuc4 p))).1 = p.1.1 := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hn.1
      have hv : ‖(euc4ToEuc2Prod (rotC (handleToEuc4 p))).2‖ < 1 := by
        rw [hn.2]; simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp2
      let q : StandardHandle := (p.1, ⟨(euc4ToEuc2Prod (rotC (handleToEuc4 p))).2, mem_closedBall_zero_iff.mpr hv.le⟩)
      exact ⟨q, ⟨⟨hp1, mem_ball_zero_iff.mpr hv⟩, hpp⟩, by unfold handleToEuc4; rw [← hu]; exact euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    · rintro ⟨p, ⟨⟨hp1, hp2⟩, hpp⟩, rfl⟩
      have hn := hrotInv_norm (handleToEuc4 p)
      have hu : (euc4ToEuc2Prod (rotInv (handleToEuc4 p))).1 = p.1.1 := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hn.1
      have hv : ‖(euc4ToEuc2Prod (rotInv (handleToEuc4 p))).2‖ < 1 := by
        rw [hn.2]; simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp2
      let q : StandardHandle := (p.1, ⟨(euc4ToEuc2Prod (rotInv (handleToEuc4 p))).2, mem_closedBall_zero_iff.mpr hv.le⟩)
      have hqEq : handleToEuc4 q = rotInv (handleToEuc4 p) := by
        unfold handleToEuc4; rw [← hu]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
      exact ⟨handleToEuc4 q, ⟨q, ⟨⟨hp1, mem_ball_zero_iff.mpr hv⟩, hpp⟩, rfl⟩, by rw [hqEq, hrot_right]⟩
  have hrot_core_img : rotC '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
      {p : StandardHandle | (p.2 : Euc 2) = 0})) =
      handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
      {p : StandardHandle | (p.2 : Euc 2) = 0}) := by
    have hfix : ∀ p : StandardHandle, (p.2 : Euc 2) = 0 → rotC (handleToEuc4 p) = handleToEuc4 p := fun p hp => by
      unfold rotC collarRotMap handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hp]
      have h0 : ∀ s : ℝ, rotAngle2D s (0 : Euc 2) = 0 := fun s => by
        ext i; fin_cases i <;> simp [rotAngle2D]
      dsimp only
      rw [h0]
    ext z; constructor
    · rintro ⟨_, ⟨p, ⟨hp, hv⟩, rfl⟩, rfl⟩; rw [hfix p hv]; exact ⟨p, ⟨hp, hv⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hv⟩, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, ⟨hp, hv⟩, rfl⟩, hfix p hv⟩
  have hrot_seam_fix : ∀ j (p : StandardHandle), p ∈ punctureSeam S.toThickened.genus j →
      rotC (handleToEuc4 p) = handleToEuc4 p := fun j p hp => by
    have hu : ‖(p.1 : Euc 2)‖ ≤ 3 / 4 := (punctureBall_norm_lt_quarter S.genus_pos j (le_of_eq hp)).le.trans (by norm_num)
    exact collarRotMap_eq_id_of_norm_le (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hu)
  have hrot_bdry : ∀ p : attachingRegion,
      rotC (handleToEuc4 p.1) = handleToEuc4 (rotNegPiDivTwoAttachingCoord p).1 := fun p => by
    have hu : 7 / 8 ≤ ‖(p.1.1 : Euc 2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
    have h1 := collarRotMap_eq_rot_of_norm_ge (θ₀ := -(Real.pi / 2)) (z := handleToEuc4 p.1)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hu)
    simpa [rotC, rotNegPiDivTwoAttachingCoord, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
  let T' : ThickenedSurface4D b.rotNegPiDivTwo :=
    { genus := S.toThickened.genus
      thickening := S.toThickened.thickening
      isCompact_thickening := S.toThickened.isCompact_thickening
      disjoint_K := S.toThickened.disjoint_K
      bdry_subset := (Set.range_comp_subset_range rotNegPiDivTwoAttachingCoord b.map).trans S.toThickened.bdry_subset
      intSet := S.toThickened.intSet
      isOpen_intSet := S.toThickened.isOpen_intSet
      intSet_subset := S.toThickened.intSet_subset
      coreSurface := S.toThickened.coreSurface
      isCompact_coreSurface := S.toThickened.isCompact_coreSurface
      coreSurface_subset := S.toThickened.coreSurface_subset
      isSmooth2DTrace_core := S.toThickened.isSmooth2DTrace_core
      core_bdry_subset := by
        rintro _ ⟨z, -, rfl⟩
        have h0 : rotNegPiDivTwoAttachingCoord ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩ =
            ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩ := by
          apply Subtype.ext; apply Prod.ext; rfl; apply Subtype.ext
          ext i; fin_cases i <;> simp [rotNegPiDivTwoAttachingCoord, rotAngle2D]
        change b.map (rotNegPiDivTwoAttachingCoord _) ∈ S.toThickened.coreSurface
        rw [h0]
        exact S.toThickened.core_bdry_subset ⟨z, trivial, rfl⟩
      basisA := S.toThickened.basisA
      basisB := S.toThickened.basisB
      basisA_subset := S.toThickened.basisA_subset
      basisB_subset := S.toThickened.basisB_subset
      basis_pairwiseDisjoint := S.toThickened.basis_pairwiseDisjoint }
  exact
    { toThickened := T'
      genus_pos := S.genus_pos
      baseMap := S.baseMap ∘ rotC
      baseOpenDom := rotC ⁻¹' S.baseOpenDom
      isOpen_baseOpenDom := S.isOpen_baseOpenDom.preimage hrot_cd.continuous
      contMDiffOn_baseMap := S.contMDiffOn_baseMap.comp hrot_cd.contMDiff.contMDiffOn (fun _ hz => hz)
      bij_fderiv_baseMap := fun z hz => by
        let e := chartAt Euc4 (S.baseMap (rotC z))
        have h1_cd : ContDiffAt ℝ ∞ (e ∘ S.baseMap) (rotC z) := by
          have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ S.baseMap) (rotC z) :=
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (rotC z)
              (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hz))
          exact contMDiffAt_iff_contDiffAt.mp hmd
        change Function.Bijective (fderiv ℝ ((e ∘ S.baseMap) ∘ rotC) z)
        rw [fderiv_comp z (h1_cd.differentiableAt (by simp)) (hrot_cd.differentiable (by simp) z)]
        exact (S.bij_fderiv_baseMap (rotC z) hz).comp (hrot_bij z)
      base_subset_dom := fun z hz => S.base_subset_dom (hrot_punc_img ▸ ⟨z, hz, rfl⟩)
      injOn_base := fun z₁ hz₁ z₂ hz₂ hEq => by
        have h1 := S.injOn_base (hrot_punc_img ▸ ⟨z₁, hz₁, rfl⟩) (hrot_punc_img ▸ ⟨z₂, hz₂, rfl⟩) hEq
        have h2 := congrArg rotInv h1
        rwa [hrot_left, hrot_left] at h2
      agrees_b := fun p => by
        change S.baseMap (rotC (handleToEuc4 p.1)) = b.map (rotNegPiDivTwoAttachingCoord p)
        rw [hrot_bdry p, S.agrees_b]
      torusMap := S.torusMap
      torusOpenDom := S.torusOpenDom
      isOpen_torusOpenDom := S.isOpen_torusOpenDom
      contMDiffOn_torusMap := S.contMDiffOn_torusMap
      bij_fderiv_torusMap := S.bij_fderiv_torusMap
      torus_subset_dom := S.torus_subset_dom
      injOn_torus := S.injOn_torus
      torus_pw_disjoint := S.torus_pw_disjoint
      seamParam := S.seamParam
      seam_glue := fun j p => by
        change S.baseMap (rotC (handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p))) = _
        have hseam : punctureSeamMap S.toThickened.genus S.genus_pos j p ∈ punctureSeam S.toThickened.genus j := by
          change ‖(punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus • p.1.1.1) -
            punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos S.genus_pos),
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        rw [hrot_seam_fix j _ hseam]; exact S.seam_glue j p
      base_inter_torus := fun j => by
        rw [Set.image_comp, hrot_punc_img, S.base_inter_torus j]
        ext y; constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, by change S.baseMap (rotC (handleToEuc4 p)) = _; rw [hrot_seam_fix j p hp]⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, by change S.baseMap (handleToEuc4 p) = S.baseMap (rotC (handleToEuc4 p)); rw [hrot_seam_fix j p hp]⟩
      thickening_eq := by
        change S.toThickened.thickening = (S.baseMap ∘ rotC) '' _ ∪ _
        rw [Set.image_comp, hrot_punc_img, S.thickening_eq]
      intSet_eq := by
        change S.toThickened.intSet = ((S.baseMap ∘ rotC) '' _ ∪ _) ∪ _
        rw [Set.image_comp, hrot_int_img, S.intSet_eq]
        congr 1; ext y; simp only [mem_iUnion, mem_image]
        constructor
        · rintro ⟨j, _, ⟨p, ⟨hp, hv⟩, rfl⟩, rfl⟩
          exact ⟨j, handleToEuc4 p, ⟨p, ⟨hp, hv⟩, rfl⟩, by change S.baseMap (rotC _) = _; rw [hrot_seam_fix j p hp]⟩
        · rintro ⟨j, _, ⟨p, ⟨hp, hv⟩, rfl⟩, rfl⟩
          exact ⟨j, handleToEuc4 p, ⟨p, ⟨hp, hv⟩, rfl⟩, by change S.baseMap _ = S.baseMap (rotC _); rw [hrot_seam_fix j p hp]⟩
      coreSurface_eq := by
        change S.toThickened.coreSurface = (S.baseMap ∘ rotC) '' _ ∪ _
        rw [Set.image_comp, hrot_core_img, S.coreSurface_eq]
      basisA_subset_bdry := S.basisA_subset_bdry
      basisB_subset_bdry := S.basisB_subset_bdry
      basisA_eq := S.basisA_eq
      basisB_eq := S.basisB_eq }

lemma FramedDiskBoundary.rotNegPiDivTwo_subDisc_eq_subDiscRot
    {M : Type} [MetricSpace M] {K : Set M} (b : FramedDiskBoundary M K)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    b.rotNegPiDivTwo.subDisc hα hρ0 hρ = b.subDiscRot hα hρ0 hρ := by
  cases b with | mk map isEmb disj =>
  simp only [FramedDiskBoundary.rotNegPiDivTwo, FramedDiskBoundary.subDisc, FramedDiskBoundary.subDiscRot]
  congr 1; funext p
  change map (rotNegPiDivTwoAttachingCoord (subDiscAttachingCoord hα hρ0 hρ p)) =
    map (subDiscRotAttachingCoord hα hρ0 hρ p)
  congr 1; apply Subtype.ext; apply Prod.ext; rfl; apply Subtype.ext
  ext i; fin_cases i
  · simp [rotNegPiDivTwoAttachingCoord, subDiscAttachingCoord, subDiscRotAttachingCoord, rotAngle2D,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · simp [rotNegPiDivTwoAttachingCoord, subDiscAttachingCoord, subDiscRotAttachingCoord, rotAngle2D,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- **Rotated Parallel Sub-Stage (`SmoothModelSurfaceStage4D.subStageRot`)**:
Obtained in ONE line from `S.rotNegPiDivTwo.subStage`! -/
def SmoothModelSurfaceStage4D.subStageRot
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    SmoothModelSurfaceStage4D (b.subDiscRot (by linarith : |α| ≤ 1 / 16) hρ0 hρ) :=
  (b.rotNegPiDivTwo_subDisc_eq_subDiscRot (by linarith : |α| ≤ 1 / 16) hρ0 hρ) ▸
    S.rotNegPiDivTwo.subStage hα hρ0 hρ

lemma eqRec_smoothModelSurfaceStage_thickening
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (h : b₁ = b₂) (S : SmoothModelSurfaceStage4D b₁) :
    (h ▸ S).toThickened.thickening = S.toThickened.thickening := by
  subst h; rfl

lemma SmoothModelSurfaceStage4D.subStageRot_thickening_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (S.subStageRot hα hρ0 hρ).toThickened.thickening ⊆ S.toThickened.thickening := by
  unfold SmoothModelSurfaceStage4D.subStageRot
  rw [eqRec_smoothModelSurfaceStage_thickening]
  exact S.rotNegPiDivTwo.subStage_thickening_subset hα hρ0 hρ

lemma SmoothModelSurfaceStage4D.subStage_zero_disjoint_subStageRot
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hsep : 5 * ρ ≤ |α|) :
    Disjoint (S.subStage (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hρ0 hρ).toThickened.thickening
      (S.subStageRot hα hρ0 hρ).toThickened.thickening := by
  have h0_16 : |(0 : ℝ)| ≤ 1 / 16 := by norm_num
  have hα16 : |α| ≤ 1 / 16 := by linarith
  have hthickRot : (S.subStageRot hα hρ0 hρ).toThickened.thickening =
      (S.rotNegPiDivTwo.subStage hα hρ0 hρ).toThickened.thickening := by
    unfold SmoothModelSurfaceStage4D.subStageRot
    exact eqRec_smoothModelSurfaceStage_thickening _ _
  rw [hthickRot, (S.subStage (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hρ0 hρ).thickening_eq,
    (S.rotNegPiDivTwo.subStage hα hρ0 hρ).thickening_eq]
  have hbase_disj : Disjoint
      ((S.baseMap ∘ baseStripMap4D 0 ρ) '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))
      (((S.baseMap ∘ collarRotMap (-(Real.pi / 2))) ∘ baseStripMap4D α ρ) ''
        (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
    let v₁' : ClosedD2 := ⟨normalStripBlendMap 0 ρ p₁.1.1 p₁.2.1,
      mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 h0_16 hρ0 hρ (mem_closedBall_zero_iff.mp p₁.2.2))⟩
    let v₂' : ClosedD2 := ⟨normalStripBlendMap α ρ p₂.1.1 p₂.2.1,
      mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρ0 hρ (mem_closedBall_zero_iff.mp p₂.2.2))⟩
    let z₂ := collarRotMap (-(Real.pi / 2)) (baseStripMap4D α ρ (handleToEuc4 p₂))
    have hz₂_u : (euc4ToEuc2Prod z₂).1 = p₂.1.1 := by
      simp [z₂, collarRotMap, baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hz₂_vnorm : ‖(euc4ToEuc2Prod z₂).2‖ = ‖normalStripBlendMap α ρ p₂.1.1 p₂.2.1‖ := by
      simp [z₂, collarRotMap, baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
    have hz₁_mem : baseStripMap4D 0 ρ (handleToEuc4 p₁) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos :=
      ⟨(p₁.1, v₁'), hp₁, by simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v₁']⟩
    have hz₂_mem : z₂ ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos :=
      ⟨(p₂.1, ⟨(euc4ToEuc2Prod z₂).2, mem_closedBall_zero_iff.mpr (by rw [hz₂_vnorm]; exact mem_closedBall_zero_iff.mp v₂'.2)⟩),
        hp₂, by change euc2ProdToEuc4 (p₂.1.1, (euc4ToEuc2Prod z₂).2) = z₂; rw [← hz₂_u]; exact euc2ProdToEuc4_euc4ToEuc2Prod z₂⟩
    have hEqE : baseStripMap4D 0 ρ (handleToEuc4 p₁) = z₂ := S.injOn_base hz₁_mem hz₂_mem hEq.symm
    have huEq : (p₁.1 : Euc 2) = p₂.1.1 := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).1) hEqE
      simpa [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hz₂_u] using this
    by_cases hu : ‖(p₂.1 : Euc 2)‖ ≤ 3 / 4
    · have hrot_id : z₂ = baseStripMap4D α ρ (handleToEuc4 p₂) :=
        collarRotMap_eq_id_of_norm_le (by simpa [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hu)
      rw [hrot_id] at hEqE
      exact Set.disjoint_left.mp (baseStripMap4D_y_disjoint h0_16 hα16 hρ0 hρ (by simpa using hsep))
        ⟨handleToEuc4 p₁, ⟨p₁, trivial, rfl⟩, rfl⟩ (hEqE ▸ ⟨handleToEuc4 p₂, ⟨p₂, trivial, rfl⟩, rfl⟩)
    · push Not at hu
      have hv1_norm : ‖normalStripBlendMap 0 ρ p₁.1.1 p₁.2.1‖ ≤ ρ := by
        rw [normalStripBlendMap_eq_affine (by rw [huEq]; linarith)]
        have hveq : (WithLp.toLp 2 ![ρ * (p₁.2 : Euc 2) 0, Real.sin 0 + ρ * (p₁.2 : Euc 2) 1] : Euc 2) =
            ρ • (p₁.2 : Euc 2) := by ext i; fin_cases i <;> simp [Real.sin_zero]
        rw [hveq, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        nlinarith [mem_closedBall_zero_iff.mp p₁.2.2]
      have hv2_ge : |Real.sin α| - ρ ≤ ‖normalStripBlendMap α ρ p₂.1.1 p₂.2.1‖ := by
        rw [normalStripBlendMap_eq_affine (by linarith)]
        have hy : |(WithLp.toLp 2 ![ρ * (p₂.2 : Euc 2) 0, Real.sin α + ρ * (p₂.2 : Euc 2) 1] : Euc 2) 1| ≤
            ‖(WithLp.toLp 2 ![ρ * (p₂.2 : Euc 2) 0, Real.sin α + ρ * (p₂.2 : Euc 2) 1] : Euc 2)‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1
        have hw1 : |(p₂.2 : Euc 2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.2.1 1).trans (mem_closedBall_zero_iff.mp p₂.2.2)
        have htri : |Real.sin α| - ρ * |(p₂.2 : Euc 2) 1| ≤ |Real.sin α + ρ * (p₂.2 : Euc 2) 1| := by
          have h := abs_sub_abs_le_abs_sub (Real.sin α) (-(ρ * (p₂.2 : Euc 2) 1))
          simp only [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos hρ0] at h; linarith
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hy
        nlinarith [hw1]
      have hsin_gt : 2 * ρ < |Real.sin α| := by
        by_contra hle; push Not at hle
        exact sin_band_disjoint h0_16 hα16 hρ0 (by simpa using hsep) (y := 0)
          (by simp [Real.sin_zero]; linarith) (by simpa [zero_sub, abs_neg] using hle)
      have hnorm_eq : ‖normalStripBlendMap 0 ρ p₁.1.1 p₁.2.1‖ = ‖normalStripBlendMap α ρ p₂.1.1 p₂.2.1‖ := by
        have := congrArg (fun w => ‖(euc4ToEuc2Prod w).2‖) hEqE
        simpa [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hz₂_vnorm] using this
      linarith
  have hsub_disj := S.subStage_disjoint (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hα hρ0 hρ (by simpa using hsep)
  rw [(S.subStage (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hρ0 hρ).thickening_eq,
    (S.subStage hα hρ0 hρ).thickening_eq] at hsub_disj
  have h01 := hsub_disj.mono subset_union_left subset_union_right
  have h11 := hsub_disj.mono subset_union_right subset_union_right
  have h10 : Disjoint (⋃ j, (S.torusMap j ∘ torusStripMap 0 ρ) '' modelPuncturedTorus4D)
      (((S.baseMap ∘ collarRotMap (-(Real.pi / 2))) ∘ baseStripMap4D α ρ) ''
        (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
    have h0' := (S.rotNegPiDivTwo.subStage_disjoint (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hα hρ0 hρ (by simpa using hsep))
    rw [(S.rotNegPiDivTwo.subStage (by norm_num : |(0 : ℝ)| ≤ 1 / 200) hρ0 hρ).thickening_eq,
      (S.rotNegPiDivTwo.subStage hα hρ0 hρ).thickening_eq] at h0'
    exact h0'.mono subset_union_right subset_union_left
  exact Disjoint.union_left (Disjoint.union_right hbase_disj h01) (Disjoint.union_right h10 h11)

/-! #### 1.2.3 Inductive Smooth Model Gropes (`SmoothModelGrope4D`, `SmoothModelAsymGrope4D`) & Parallel Copies -/

/-- One inductive surface stage attaching child gropes (of any type `Child`) to `basisA j` and `basisB j`. -/
structure SmoothModelGropeStep
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K)
    (ChildA ChildB : FramedDiskBoundary M K → Type)
    (bodyA openCapsA : ∀ {b'}, ChildA b' → Set M)
    (bodyB openCapsB : ∀ {b'}, ChildB b' → Set M) where
  stage : SmoothModelSurfaceStage4D b
  childA : ∀ j : Fin stage.toThickened.genus, ChildA (stage.toThickened.basisA j)
  childB : ∀ j : Fin stage.toThickened.genus, ChildB (stage.toThickened.basisB j)
  childA_inter_stage : ∀ j,
    bodyA (childA j) ∩ stage.toThickened.thickening = Set.range (stage.toThickened.basisA j).map
  childB_inter_stage : ∀ j,
    bodyB (childB j) ∩ stage.toThickened.thickening = Set.range (stage.toThickened.basisB j).map
  child_body_pw :
    Pairwise fun (x y : Fin stage.toThickened.genus ⊕ Fin stage.toThickened.genus) =>
      Disjoint
        (Sum.elim (fun j => bodyA (childA j)) (fun j => bodyB (childB j)) x)
        (Sum.elim (fun j => bodyA (childA j)) (fun j => bodyB (childB j)) y)
  child_openCaps_disj_body :
    ∀ x : Fin stage.toThickened.genus ⊕ Fin stage.toThickened.genus,
      Disjoint
        (Sum.elim (fun j => openCapsA (childA j)) (fun j => openCapsB (childB j)) x)
        (stage.toThickened.thickening ∪
          (⋃ j, bodyA (childA j)) ∪ (⋃ j, bodyB (childB j)))

/-- Bundled recursive carrier package for height-`h` smooth model capped gropes (`h = 0` is a single
`SmoothCap4D b`, `h + 1` is a `SmoothModelSurfaceStage4D b` with height-`h` child gropes on `basisA`/`basisB`). -/
structure SmoothModelGropeLevel
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (K : Set M) where
  Grope : FramedDiskBoundary M K → Type
  bodyCarrier : ∀ {b}, Grope b → Set M
  capsCarrier : ∀ {b}, Grope b → Set M
  openCapsCarrier : ∀ {b}, Grope b → Set M

def smoothModelGropeLevel
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (K : Set M) : ℕ → SmoothModelGropeLevel K
  | 0 =>
    { Grope := fun b => SmoothCap4D b
      bodyCarrier := fun {b} _ => Set.range b.map
      capsCarrier := fun C => Set.range C.disc.framing
      openCapsCarrier := fun C => C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} }
  | h + 1 =>
    let L := smoothModelGropeLevel K h
    { Grope := fun b => SmoothModelGropeStep b L.Grope L.Grope L.bodyCarrier L.openCapsCarrier L.bodyCarrier L.openCapsCarrier
      bodyCarrier := fun G =>
        G.stage.toThickened.thickening ∪
          (⋃ j, L.bodyCarrier (G.childA j)) ∪ (⋃ j, L.bodyCarrier (G.childB j))
      capsCarrier := fun G =>
        (⋃ j, L.capsCarrier (G.childA j)) ∪ (⋃ j, L.capsCarrier (G.childB j))
      openCapsCarrier := fun G =>
        (⋃ j, L.openCapsCarrier (G.childA j)) ∪ (⋃ j, L.openCapsCarrier (G.childB j)) }

/-- Genuine smooth embedded capped grope of symmetric height `h` (`h = 0` is a cap, `h = 1` is a
capped surface, `h = 2` is a height-2 capped grope, etc.). -/
abbrev SmoothModelGrope4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) (h : ℕ) : Type :=
  (smoothModelGropeLevel K h).Grope b

abbrev SmoothModelGrope4D.bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ} (G : SmoothModelGrope4D b h) : Set M :=
  (smoothModelGropeLevel K h).bodyCarrier G

abbrev SmoothModelGrope4D.capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ} (G : SmoothModelGrope4D b h) : Set M :=
  (smoothModelGropeLevel K h).capsCarrier G

abbrev SmoothModelGrope4D.openCapsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ} (G : SmoothModelGrope4D b h) : Set M :=
  (smoothModelGropeLevel K h).openCapsCarrier G

abbrev SmoothModelGrope4D.carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ} (G : SmoothModelGrope4D b h) : Set M :=
  G.bodyCarrier ∪ G.capsCarrier

/-- Asymmetric smooth model capped grope of type `(a, b')` (Stage 1 plus height-`a` A-gropes and
height-`b'` B-gropes, matching BKKPR Lemmas 17.4–17.5!). -/
abbrev SmoothModelAsymGrope4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) (a b' : ℕ) : Type :=
  SmoothModelGropeStep b
    (smoothModelGropeLevel K a).Grope (smoothModelGropeLevel K b').Grope
    (smoothModelGropeLevel K a).bodyCarrier (smoothModelGropeLevel K a).openCapsCarrier
    (smoothModelGropeLevel K b').bodyCarrier (smoothModelGropeLevel K b').openCapsCarrier

def SmoothModelAsymGrope4D.bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ} (G : SmoothModelAsymGrope4D b a b') : Set M :=
  G.stage.toThickened.thickening ∪
    (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪
    (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j))

def SmoothModelAsymGrope4D.capsACarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ} (G : SmoothModelAsymGrope4D b a b') : Set M :=
  ⋃ j, SmoothModelGrope4D.capsCarrier (G.childA j)

def SmoothModelAsymGrope4D.capsBCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ} (G : SmoothModelAsymGrope4D b a b') : Set M :=
  ⋃ j, SmoothModelGrope4D.capsCarrier (G.childB j)

def SmoothModelAsymGrope4D.carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ} (G : SmoothModelAsymGrope4D b a b') : Set M :=
  G.bodyCarrier ∪ G.capsACarrier ∪ G.capsBCarrier

/-- Canonical conversion from Pillar 1A's `SmoothModelHeight2Grope4D b` to `SmoothModelGrope4D b 2`! -/
def SmoothModelHeight2Grope4D.toSmoothModelGrope2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) :
    SmoothModelGrope4D b 2 :=
  let bodySet :=
    G.stage1.toThickened.thickening ∪
    (⋃ j' : Fin G.stage1.toThickened.genus, (G.stage2A j').toThickened.thickening) ∪
    (⋃ j' : Fin G.stage1.toThickened.genus, (G.stage2B j').toThickened.thickening)
  let mkCapAA : ∀ (j : Fin G.stage1.toThickened.genus) (i : Fin (G.stage2A j).toThickened.genus),
      SmoothCap4D ((G.stage2A j).toThickened.basisA i) := fun j i =>
    { disc := G.capAA j i
      bij_fderiv := G.cap_bij_fderiv.1 j i
      open_disj_bdy := (G.cap_open_disjoint_body.1 j i).mono_right
        (((G.stage2A j).toThickened.basisA_subset i).trans
          (subset_union_of_subset_left (subset_union_of_subset_right (subset_iUnion (fun j' => (G.stage2A j').toThickened.thickening) j) _) _)) }
  let mkCapAB : ∀ (j : Fin G.stage1.toThickened.genus) (i : Fin (G.stage2A j).toThickened.genus),
      SmoothCap4D ((G.stage2A j).toThickened.basisB i) := fun j i =>
    { disc := G.capAB j i
      bij_fderiv := G.cap_bij_fderiv.2.1 j i
      open_disj_bdy := (G.cap_open_disjoint_body.2.1 j i).mono_right
        (((G.stage2A j).toThickened.basisB_subset i).trans
          (subset_union_of_subset_left (subset_union_of_subset_right (subset_iUnion (fun j' => (G.stage2A j').toThickened.thickening) j) _) _)) }
  let mkCapBA : ∀ (j : Fin G.stage1.toThickened.genus) (i : Fin (G.stage2B j).toThickened.genus),
      SmoothCap4D ((G.stage2B j).toThickened.basisA i) := fun j i =>
    { disc := G.capBA j i
      bij_fderiv := G.cap_bij_fderiv.2.2.1 j i
      open_disj_bdy := (G.cap_open_disjoint_body.2.2.1 j i).mono_right
        (((G.stage2B j).toThickened.basisA_subset i).trans
          (subset_union_of_subset_right (subset_iUnion (fun j' => (G.stage2B j').toThickened.thickening) j) _)) }
  let mkCapBB : ∀ (j : Fin G.stage1.toThickened.genus) (i : Fin (G.stage2B j).toThickened.genus),
      SmoothCap4D ((G.stage2B j).toThickened.basisB i) := fun j i =>
    { disc := G.capBB j i
      bij_fderiv := G.cap_bij_fderiv.2.2.2 j i
      open_disj_bdy := (G.cap_open_disjoint_body.2.2.2 j i).mono_right
        (((G.stage2B j).toThickened.basisB_subset i).trans
          (subset_union_of_subset_right (subset_iUnion (fun j' => (G.stage2B j').toThickened.thickening) j) _)) }
  let gA : ∀ j : Fin G.stage1.toThickened.genus, SmoothModelGrope4D (G.stage1.toThickened.basisA j) 1 := fun j =>
    { stage := G.stage2A j
      childA := mkCapAA j
      childB := mkCapAB j
      childA_inter_stage := fun i => Set.inter_eq_left.mpr ((G.stage2A j).toThickened.basisA_subset i)
      childB_inter_stage := fun i => Set.inter_eq_left.mpr ((G.stage2A j).toThickened.basisB_subset i)
      child_body_pw := (G.stage2A j).toThickened.basis_pairwiseDisjoint
      child_openCaps_disj_body := fun x => by
        have hsub : (G.stage2A j).toThickened.thickening ∪
            (⋃ i, Set.range ((G.stage2A j).toThickened.basisA i).map) ∪
            (⋃ i, Set.range ((G.stage2A j).toThickened.basisB i).map) ⊆ bodySet := by
          refine union_subset (union_subset ?_ (iUnion_subset fun i => ((G.stage2A j).toThickened.basisA_subset i).trans ?_))
            (iUnion_subset fun i => ((G.stage2A j).toThickened.basisB_subset i).trans ?_)
          all_goals exact subset_union_of_subset_left (subset_union_of_subset_right
            (subset_iUnion (fun j' => (G.stage2A j').toThickened.thickening) j) _) _
        cases x with
        | inl i => exact (G.cap_open_disjoint_body.1 j i).mono_right hsub
        | inr i => exact (G.cap_open_disjoint_body.2.1 j i).mono_right hsub }
  let gB : ∀ j : Fin G.stage1.toThickened.genus, SmoothModelGrope4D (G.stage1.toThickened.basisB j) 1 := fun j =>
    { stage := G.stage2B j
      childA := mkCapBA j
      childB := mkCapBB j
      childA_inter_stage := fun i => Set.inter_eq_left.mpr ((G.stage2B j).toThickened.basisA_subset i)
      childB_inter_stage := fun i => Set.inter_eq_left.mpr ((G.stage2B j).toThickened.basisB_subset i)
      child_body_pw := (G.stage2B j).toThickened.basis_pairwiseDisjoint
      child_openCaps_disj_body := fun x => by
        have hsub : (G.stage2B j).toThickened.thickening ∪
            (⋃ i, Set.range ((G.stage2B j).toThickened.basisA i).map) ∪
            (⋃ i, Set.range ((G.stage2B j).toThickened.basisB i).map) ⊆ bodySet := by
          refine union_subset (union_subset ?_ (iUnion_subset fun i => ((G.stage2B j).toThickened.basisA_subset i).trans ?_))
            (iUnion_subset fun i => ((G.stage2B j).toThickened.basisB_subset i).trans ?_)
          all_goals exact subset_union_of_subset_right (subset_iUnion (fun j' => (G.stage2B j').toThickened.thickening) j) _
        cases x with
        | inl i => exact (G.cap_open_disjoint_body.2.2.1 j i).mono_right hsub
        | inr i => exact (G.cap_open_disjoint_body.2.2.2 j i).mono_right hsub }
  have hgA_body : ∀ j, SmoothModelGrope4D.bodyCarrier (gA j) = (G.stage2A j).toThickened.thickening := fun j => by
    apply Subset.antisymm
    · exact union_subset (union_subset Subset.rfl (iUnion_subset fun i => (G.stage2A j).toThickened.basisA_subset i))
        (iUnion_subset fun i => (G.stage2A j).toThickened.basisB_subset i)
    · exact subset_union_of_subset_left subset_union_left _
  have hgB_body : ∀ j, SmoothModelGrope4D.bodyCarrier (gB j) = (G.stage2B j).toThickened.thickening := fun j => by
    apply Subset.antisymm
    · exact union_subset (union_subset Subset.rfl (iUnion_subset fun i => (G.stage2B j).toThickened.basisA_subset i))
        (iUnion_subset fun i => (G.stage2B j).toThickened.basisB_subset i)
    · exact subset_union_of_subset_left subset_union_left _
  { stage := G.stage1
    childA := gA
    childB := gB
    childA_inter_stage := fun j => by
      change SmoothModelGrope4D.bodyCarrier (gA j) ∩ _ = _
      rw [hgA_body j]; exact G.stage2A_inter_stage1 j
    childB_inter_stage := fun j => by
      change SmoothModelGrope4D.bodyCarrier (gB j) ∩ _ = _
      rw [hgB_body j]; exact G.stage2B_inter_stage1 j
    child_body_pw := fun x y hxy => by
      have h0 := G.stage2_pw_disjoint hxy
      cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0 ⊢
      · change Disjoint (SmoothModelGrope4D.bodyCarrier (gA _)) (SmoothModelGrope4D.bodyCarrier (gA _))
        rwa [hgA_body, hgA_body]
      · change Disjoint (SmoothModelGrope4D.bodyCarrier (gA _)) (SmoothModelGrope4D.bodyCarrier (gB _))
        rwa [hgA_body, hgB_body]
      · change Disjoint (SmoothModelGrope4D.bodyCarrier (gB _)) (SmoothModelGrope4D.bodyCarrier (gA _))
        rwa [hgB_body, hgA_body]
      · change Disjoint (SmoothModelGrope4D.bodyCarrier (gB _)) (SmoothModelGrope4D.bodyCarrier (gB _))
        rwa [hgB_body, hgB_body]
    child_openCaps_disj_body := fun x => by
      have hbodyEq : G.stage1.toThickened.thickening ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier (gA j)) ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier (gB j)) = bodySet := by
        simp only [hgA_body, hgB_body]; rfl
      change Disjoint _ (G.stage1.toThickened.thickening ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier (gA j)) ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier (gB j)))
      rw [hbodyEq]
      cases x with
      | inl j =>
        exact Disjoint.union_left (disjoint_iUnion_left.mpr fun i => G.cap_open_disjoint_body.1 j i)
          (disjoint_iUnion_left.mpr fun i => G.cap_open_disjoint_body.2.1 j i)
      | inr j =>
        exact Disjoint.union_left (disjoint_iUnion_left.mpr fun i => G.cap_open_disjoint_body.2.2.1 j i)
          (disjoint_iUnion_left.mpr fun i => G.cap_open_disjoint_body.2.2.2 j i) }

lemma abs_arcsin_eight_sub_ge {x₁ x₂ : ℝ} (h₁ : |x₁| ≤ 1 / 200) (h₂ : |x₂| ≤ 1 / 200) :
    8 * |x₁ - x₂| ≤ |Real.arcsin (8 * x₁) - Real.arcsin (8 * x₂)| := by
  have h1 : |8 * x₁| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have h2 : |8 * x₂| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hsin := Real.abs_sin_sub_sin_le (Real.arcsin (8 * x₁)) (Real.arcsin (8 * x₂))
  rw [Real.sin_arcsin (abs_le.mp h1).1 (abs_le.mp h1).2,
      Real.sin_arcsin (abs_le.mp h2).1 (abs_le.mp h2).2] at hsin
  have hmul : |8 * x₁ - 8 * x₂| = 8 * |x₁ - x₂| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
  linarith

/-- Recursive depth-`h` safe shift bound `|α| ≤ 1 / (200 * 10 ^ h)` for zero-flow parallel grope copies! -/
def gropeShiftBound (h : ℕ) : ℝ := 1 / (200 * (10 : ℝ) ^ h)

lemma gropeShiftBound_le_200 (h : ℕ) : gropeShiftBound h ≤ 1 / 200 := by
  unfold gropeShiftBound
  have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ h := one_le_pow₀ (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma abs_arcsin_eight_le_gropeShiftBound {h : ℕ} {α : ℝ} (hα : |α| ≤ gropeShiftBound (h + 1)) :
    |Real.arcsin (8 * α)| ≤ gropeShiftBound h := by
  have h8 : |8 * α| ≤ 1 / 20 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have := hα.trans (gropeShiftBound_le_200 (h + 1)); linarith
  have h1 := abs_arcsin_le_five_fourths h8
  have h2 : 5 / 4 * |8 * α| = 10 * |α| := by rw [abs_mul, abs_of_pos (by norm_num)]; ring
  have h3 : 10 * gropeShiftBound (h + 1) = gropeShiftBound h := by
    unfold gropeShiftBound; rw [pow_succ]; field_simp
  linarith

lemma SmoothModelSurfaceStage4D.subStage_inter_bdry
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (S.subStage hα hρ0 hρ).toThickened.thickening ∩ Set.range b.map =
      Set.range (b.subDisc (by linarith : |α| ≤ 1 / 16) hρ0 hρ).map := by
  have hα16 : |α| ≤ 1 / 16 := by linarith
  apply Subset.antisymm
  · rintro y ⟨hyS', ⟨q, rfl⟩⟩
    have hq_punc : q.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j => by
      by_contra hlt; push Not at hlt
      have h1 := punctureBall_norm_lt_quarter S.genus_pos j hlt.le
      have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      linarith
    rw [(S.subStage hα hρ0 hρ).thickening_eq] at hyS'
    rcases hyS' with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyTor
    · let v' : ClosedD2 := ⟨normalStripBlendMap α ρ p.1.1 p.2.1,
        mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρ0 hρ (mem_closedBall_zero_iff.mp p.2.2))⟩
      have hp_mem : baseStripMap4D α ρ (handleToEuc4 p) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos :=
        ⟨(p.1, v'), hp, by simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']⟩
      have hEqB : S.baseMap (baseStripMap4D α ρ (handleToEuc4 p)) = S.baseMap (handleToEuc4 q.1) := by
        change S.baseMap (baseStripMap4D α ρ (handleToEuc4 p)) = b.map q at hEq
        exact hEq.trans (S.agrees_b q).symm
      have hEqE := S.injOn_base hp_mem ⟨q.1, hq_punc, rfl⟩ hEqB
      have huEq : (p.1 : Euc 2) = q.1.1 := by
        have := congrArg (fun w => (euc4ToEuc2Prod w).1) hEqE
        simpa [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      let pAtt : attachingRegion := ⟨p, by change (p.1 : Euc 2) ∈ BoundaryS1; rw [huEq]; exact q.2⟩
      refine ⟨pAtt, ?_⟩
      change (b.subDisc hα16 hρ0 hρ).map pAtt = b.map q
      rw [← (S.subStage hα hρ0 hρ).agrees_b pAtt]; exact hEq
    · rcases mem_iUnion.mp hyTor with ⟨j, z, hz, hEq⟩
      have hmem : b.map q ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) := by
        refine ⟨⟨handleToEuc4 q.1, ⟨q.1, hq_punc, rfl⟩, S.agrees_b q⟩, ?_⟩
        rw [← hEq]; exact ⟨_, torusStripMap_maps_modelPuncturedTorus4D hα16 hρ0 hρ ⟨z, hz, rfl⟩, rfl⟩
      rw [S.base_inter_torus j] at hmem
      rcases hmem with ⟨_, ⟨p, hp_seam, rfl⟩, hEqB⟩
      rw [← S.agrees_b q] at hEqB
      have hEqE := S.injOn_base ⟨p, punctureSeam_subset_puncturedDiscBase S.genus_pos j hp_seam, rfl⟩ ⟨q.1, hq_punc, rfl⟩ hEqB
      have huEq : (p.1 : Euc 2) = q.1.1 := congrArg (fun p0 => (p0.1 : Euc 2)) (isEmbedding_handleToEuc4.injective hEqE)
      have h1 := punctureBall_norm_lt_quarter S.genus_pos j (le_of_eq hp_seam)
      have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      rw [huEq] at h1; linarith
  · exact subset_inter (S.subStage hα hρ0 hρ).toThickened.bdry_subset
      (Set.range_comp_subset_range (subDiscAttachingCoord hα16 hρ0 hρ) b.map)

lemma SmoothModelSurfaceStage4D.torus_disjoint_bdry
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) :
    Disjoint (S.torusMap j '' modelPuncturedTorus4D) (Set.range b.map) := by
  rw [Set.disjoint_left]
  rintro _ hT ⟨q, rfl⟩
  have hq_punc : q.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j' => by
    by_contra hlt; push Not at hlt
    have h1 := punctureBall_norm_lt_quarter S.genus_pos j' hlt.le
    have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    linarith
  have hmem : b.map q ∈ S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) := by
    rw [← S.base_inter_torus j]
    exact ⟨⟨handleToEuc4 q.1, ⟨q.1, hq_punc, rfl⟩, S.agrees_b q⟩, hT⟩
  rcases hmem with ⟨_, ⟨p, hp_seam, rfl⟩, hEqB⟩
  rw [← S.agrees_b q] at hEqB
  have hEqE := S.injOn_base ⟨p, punctureSeam_subset_puncturedDiscBase S.genus_pos j hp_seam, rfl⟩ ⟨q.1, hq_punc, rfl⟩ hEqB
  have huEq : (p.1 : Euc 2) = q.1.1 := congrArg (fun p0 => (p0.1 : Euc 2)) (isEmbedding_handleToEuc4.injective hEqE)
  have h1 := punctureBall_norm_lt_quarter S.genus_pos j (le_of_eq hp_seam)
  have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [huEq] at h1; linarith

lemma SmoothModelGrope4D.bdry_subset_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      Set.range b.map ⊆ G.bodyCarrier
  | 0, _, _ => Subset.rfl
  | _ + 1, _, G => G.stage.toThickened.bdry_subset.trans (subset_union_of_subset_left subset_union_left _)

/-- **Recursive Zero-Flow Parallel Sub-Grope (`SmoothModelGrope4D.subGrope`)**:
Produces a parallel copy of ANY height-`h` smooth model capped grope inside `G.carrier`,
whose body/caps/openCaps are subsets of `G`'s and whose intersection with `Set.range b.map` is
EXACTLY `Set.range (b.subDisc ...).map`! -/
def SmoothModelGrope4D.subGrope
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h)
      {α ρ : ℝ} (hα : |α| ≤ gropeShiftBound h) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      { G' : SmoothModelGrope4D (b.subDisc ((hα.trans (gropeShiftBound_le_200 h)).trans (by norm_num)) hρ0 hρ) h //
        SmoothModelGrope4D.bodyCarrier G' ⊆ SmoothModelGrope4D.bodyCarrier G ∧
        SmoothModelGrope4D.capsCarrier G' ⊆ SmoothModelGrope4D.capsCarrier G ∧
        SmoothModelGrope4D.openCapsCarrier G' ⊆ SmoothModelGrope4D.openCapsCarrier G ∧
        SmoothModelGrope4D.bodyCarrier G' ∩ Set.range b.map =
          Set.range (b.subDisc ((hα.trans (gropeShiftBound_le_200 h)).trans (by norm_num)) hρ0 hρ).map }
  | 0, b, C, α, ρ, hα, hρ0, hρ =>
    ⟨C.subCap ((hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)) hρ0 hρ,
      Set.range_comp_subset_range (subDiscAttachingCoord ((hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)) hρ0 hρ) b.map,
      C.subCap_range_subset _ hρ0 hρ,
      C.subCap_open_subset _ hρ0 hρ,
      Set.inter_eq_left.mpr (Set.range_comp_subset_range (subDiscAttachingCoord ((hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)) hρ0 hρ) b.map)⟩
  | h + 1, b, G, α, ρ, hα, hρ0, hρ => by
    have hα200 : |α| ≤ 1 / 200 := hα.trans (gropeShiftBound_le_200 (h + 1))
    have hα16 : |α| ≤ 1 / 16 := hα200.trans (by norm_num)
    have hαA : |Real.arcsin (8 * α)| ≤ gropeShiftBound h := abs_arcsin_eight_le_gropeShiftBound hα
    have hαB : |-Real.arcsin (8 * α)| ≤ gropeShiftBound h := by rwa [abs_neg]
    let S' := G.stage.subStage hα200 hρ0 hρ
    let subA := fun j => SmoothModelGrope4D.subGrope (G.childA j) hαA hρ0 hρ
    let subB := fun j => SmoothModelGrope4D.subGrope (G.childB j) hαB hρ0 hρ
    have hS'_thick : S'.toThickened.thickening ⊆ G.stage.toThickened.thickening :=
      G.stage.subStage_thickening_subset hα200 hρ0 hρ
    have hA_inter : ∀ j, SmoothModelGrope4D.bodyCarrier (subA j).1 ∩ S'.toThickened.thickening =
        Set.range (S'.toThickened.basisA j).map := fun j => by
      apply Subset.antisymm
      · intro y ⟨hyA, hyS'⟩
        have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) ∩ G.stage.toThickened.thickening :=
          ⟨(subA j).2.1 hyA, hS'_thick hyS'⟩
        rw [G.childA_inter_stage j] at hy0
        have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier (subA j).1 ∩ Set.range (G.stage.toThickened.basisA j).map := ⟨hyA, hy0⟩
        rw [(subA j).2.2.2.2] at hy1
        exact hy1
      · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (subA j).1) (S'.toThickened.basisA_subset j)
    have hB_inter : ∀ j, SmoothModelGrope4D.bodyCarrier (subB j).1 ∩ S'.toThickened.thickening =
        Set.range (S'.toThickened.basisB j).map := fun j => by
      apply Subset.antisymm
      · intro y ⟨hyB, hyS'⟩
        have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) ∩ G.stage.toThickened.thickening :=
          ⟨(subB j).2.1 hyB, hS'_thick hyS'⟩
        rw [G.childB_inter_stage j] at hy0
        have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier (subB j).1 ∩ Set.range (G.stage.toThickened.basisB j).map := ⟨hyB, hy0⟩
        rw [(subB j).2.2.2.2] at hy1
        exact hy1
      · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (subB j).1) (S'.toThickened.basisB_subset j)
    let G' : SmoothModelGrope4D (b.subDisc hα16 hρ0 hρ) (h + 1) :=
      { stage := S'
        childA := fun j => (subA j).1
        childB := fun j => (subB j).1
        childA_inter_stage := hA_inter
        childB_inter_stage := hB_inter
        child_body_pw := fun x y hxy => by
          have h0 := G.child_body_pw hxy
          cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0 ⊢
          · exact h0.mono (subA _).2.1 (subA _).2.1
          · exact h0.mono (subA _).2.1 (subB _).2.1
          · exact h0.mono (subB _).2.1 (subA _).2.1
          · exact h0.mono (subB _).2.1 (subB _).2.1
        child_openCaps_disj_body := fun x => by
          have hsubB : S'.toThickened.thickening ∪
              (⋃ j, SmoothModelGrope4D.bodyCarrier (subA j).1) ∪
              (⋃ j, SmoothModelGrope4D.bodyCarrier (subB j).1) ⊆
              SmoothModelGrope4D.bodyCarrier G :=
            union_subset (union_subset (hS'_thick.trans (subset_union_of_subset_left subset_union_left _))
              (subset_union_of_subset_left (subset_union_of_subset_right (iUnion_mono fun j => (subA j).2.1) _) _))
              (subset_union_of_subset_right (iUnion_mono fun j => (subB j).2.1) _)
          have h0 := G.child_openCaps_disj_body x
          cases x with
          | inl j => exact h0.mono (subA j).2.2.2.1 hsubB
          | inr j => exact h0.mono (subB j).2.2.2.1 hsubB }
    have hbody_sub : SmoothModelGrope4D.bodyCarrier G' ⊆ SmoothModelGrope4D.bodyCarrier G :=
      union_subset (union_subset (hS'_thick.trans (subset_union_of_subset_left subset_union_left _))
        (subset_union_of_subset_left (subset_union_of_subset_right (iUnion_mono fun j => (subA j).2.1) _) _))
        (subset_union_of_subset_right (iUnion_mono fun j => (subB j).2.1) _)
    have hcaps_sub : SmoothModelGrope4D.capsCarrier G' ⊆ SmoothModelGrope4D.capsCarrier G :=
      union_subset (subset_union_of_subset_left (iUnion_mono fun j => (subA j).2.2.1) _)
        (subset_union_of_subset_right (iUnion_mono fun j => (subB j).2.2.1) _)
    have hopen_sub : SmoothModelGrope4D.openCapsCarrier G' ⊆ SmoothModelGrope4D.openCapsCarrier G :=
      union_subset (subset_union_of_subset_left (iUnion_mono fun j => (subA j).2.2.2.1) _)
        (subset_union_of_subset_right (iUnion_mono fun j => (subB j).2.2.2.1) _)
    have hinter_bdy : SmoothModelGrope4D.bodyCarrier G' ∩ Set.range b.map = Set.range (b.subDisc hα16 hρ0 hρ).map := by
      apply Subset.antisymm
      · rintro y ⟨hyG', hyb⟩
        rcases hyG' with (hyS' | hyA) | hyB
        · exact (G.stage.subStage_inter_bdry hα200 hρ0 hρ) ▸ ⟨hyS', hyb⟩
        · rcases mem_iUnion.mp hyA with ⟨j, hyAj⟩
          have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) ∩ G.stage.toThickened.thickening :=
            ⟨(subA j).2.1 hyAj, G.stage.toThickened.bdry_subset hyb⟩
          rw [G.childA_inter_stage j] at hy0
          have hdisj := (G.stage.torus_disjoint_bdry j).mono_left
            ((G.stage.basisA_subset_bdry j).trans sdiff_subset)
          exact False.elim (Set.disjoint_left.mp hdisj hy0 hyb)
        · rcases mem_iUnion.mp hyB with ⟨j, hyBj⟩
          have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) ∩ G.stage.toThickened.thickening :=
            ⟨(subB j).2.1 hyBj, G.stage.toThickened.bdry_subset hyb⟩
          rw [G.childB_inter_stage j] at hy0
          have hdisj := (G.stage.torus_disjoint_bdry j).mono_left
            ((G.stage.basisB_subset_bdry j).trans sdiff_subset)
          exact False.elim (Set.disjoint_left.mp hdisj hy0 hyb)
      · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G')
          (Set.range_comp_subset_range (subDiscAttachingCoord hα16 hρ0 hρ) b.map)
    exact ⟨G', hbody_sub, hcaps_sub, hopen_sub, hinter_bdy⟩

/-- **Zero-Flow Parallel Grope Body Disjointness**:
For ANY height-`h` smooth model capped grope `G` and shifts `α₁, α₂` separated by `5 * ρ ≤ |α₁ - α₂|`,
the entire bodies of `G.subGrope α₁ ρ` and `G.subGrope α₂ ρ` are **100% DISJOINT ACROSS ALL `h` STAGES**! -/
theorem SmoothModelGrope4D.subGrope_body_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h)
      {α₁ α₂ ρ : ℝ} (hα₁ : |α₁| ≤ gropeShiftBound h) (hα₂ : |α₂| ≤ gropeShiftBound h)
      (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (_hsep : 5 * ρ ≤ |α₁ - α₂|),
      Disjoint (SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope G hα₁ hρ0 hρ).1)
        (SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope G hα₂ hρ0 hρ).1)
  | 0, b, _, α₁, α₂, ρ, hα₁, hα₂, hρ0, hρ, hsep => by
    have hα₁' : |α₁| ≤ 1 / 16 := (hα₁.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
    have hα₂' : |α₂| ≤ 1 / 16 := (hα₂.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
    rw [Set.disjoint_left]
    rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    have hEqC := b.isEmbedding.injective hEq
    have hy : Real.sin α₁ + ρ * (p₁.1.2 : Euc 2) 1 = Real.sin α₂ + ρ * (p₂.1.2 : Euc 2) 1 := by
      have := congrArg (fun q : attachingRegion => (q.1.2 : Euc 2) 1) hEqC
      simpa [subDiscAttachingCoord, Matrix.cons_val_one] using this.symm
    have hw1 : |(p₁.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.1.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.1.2.2)
    have hw2 : |(p₂.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.1.2.1 1).trans (mem_closedBall_zero_iff.mp p₂.1.2.2)
    have h1 : |(Real.sin α₁ + ρ * (p₁.1.2 : Euc 2) 1) - Real.sin α₁| ≤ 2 * ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith
    have h2 : |(Real.sin α₂ + ρ * (p₂.1.2 : Euc 2) 1) - Real.sin α₂| ≤ 2 * ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]; nlinarith
    exact sin_band_disjoint hα₁' hα₂' hρ0 hsep h1 (hy ▸ h2)
  | h + 1, b, G, α₁, α₂, ρ, hα₁, hα₂, hρ0, hρ, hsep => by
    have hα₁_200 : |α₁| ≤ 1 / 200 := hα₁.trans (gropeShiftBound_le_200 (h + 1))
    have hα₂_200 : |α₂| ≤ 1 / 200 := hα₂.trans (gropeShiftBound_le_200 (h + 1))
    have hα₁A : |Real.arcsin (8 * α₁)| ≤ gropeShiftBound h := abs_arcsin_eight_le_gropeShiftBound hα₁
    have hα₂A : |Real.arcsin (8 * α₂)| ≤ gropeShiftBound h := abs_arcsin_eight_le_gropeShiftBound hα₂
    have hα₁B : |-Real.arcsin (8 * α₁)| ≤ gropeShiftBound h := by rwa [abs_neg]
    have hα₂B : |-Real.arcsin (8 * α₂)| ≤ gropeShiftBound h := by rwa [abs_neg]
    have hsepA : 5 * ρ ≤ |Real.arcsin (8 * α₁) - Real.arcsin (8 * α₂)| := by
      have h8 := abs_arcsin_eight_sub_ge hα₁_200 hα₂_200; linarith
    have hsepB : 5 * ρ ≤ |-Real.arcsin (8 * α₁) - -Real.arcsin (8 * α₂)| := by
      have hEq : |-Real.arcsin (8 * α₁) - -Real.arcsin (8 * α₂)| =
          |Real.arcsin (8 * α₁) - Real.arcsin (8 * α₂)| := by
        rw [show -Real.arcsin (8 * α₁) - -Real.arcsin (8 * α₂) = -(Real.arcsin (8 * α₁) - Real.arcsin (8 * α₂)) by ring, abs_neg]
      rw [hEq]; exact hsepA
    have hS_disj := G.stage.subStage_disjoint hα₁_200 hα₂_200 hρ0 hρ hsep
    let subA1 := fun j => SmoothModelGrope4D.subGrope (G.childA j) hα₁A hρ0 hρ
    let subA2 := fun j => SmoothModelGrope4D.subGrope (G.childA j) hα₂A hρ0 hρ
    let subB1 := fun j => SmoothModelGrope4D.subGrope (G.childB j) hα₁B hρ0 hρ
    let subB2 := fun j => SmoothModelGrope4D.subGrope (G.childB j) hα₂B hρ0 hρ
    have hA1_S2 : ∀ j, Disjoint (SmoothModelGrope4D.bodyCarrier (subA1 j).1)
        (G.stage.subStage hα₂_200 hρ0 hρ).toThickened.thickening := fun j => by
      rw [Set.disjoint_left]
      intro y hyA hyS2
      have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) ∩ G.stage.toThickened.thickening :=
        ⟨(subA1 j).2.1 hyA, G.stage.subStage_thickening_subset hα₂_200 hρ0 hρ hyS2⟩
      rw [G.childA_inter_stage j] at hy0
      have hyB : y ∈ Set.range ((G.stage.subStage hα₁_200 hρ0 hρ).toThickened.basisA j).map :=
        (subA1 j).2.2.2.2 ▸ ⟨hyA, hy0⟩
      exact Set.disjoint_left.mp hS_disj ((G.stage.subStage hα₁_200 hρ0 hρ).toThickened.basisA_subset j hyB) hyS2
    have hB1_S2 : ∀ j, Disjoint (SmoothModelGrope4D.bodyCarrier (subB1 j).1)
        (G.stage.subStage hα₂_200 hρ0 hρ).toThickened.thickening := fun j => by
      rw [Set.disjoint_left]
      intro y hyB hyS2
      have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) ∩ G.stage.toThickened.thickening :=
        ⟨(subB1 j).2.1 hyB, G.stage.subStage_thickening_subset hα₂_200 hρ0 hρ hyS2⟩
      rw [G.childB_inter_stage j] at hy0
      have hyB' : y ∈ Set.range ((G.stage.subStage hα₁_200 hρ0 hρ).toThickened.basisB j).map :=
        (subB1 j).2.2.2.2 ▸ ⟨hyB, hy0⟩
      exact Set.disjoint_left.mp hS_disj ((G.stage.subStage hα₁_200 hρ0 hρ).toThickened.basisB_subset j hyB') hyS2
    have hS1_A2 : ∀ j, Disjoint (G.stage.subStage hα₁_200 hρ0 hρ).toThickened.thickening
        (SmoothModelGrope4D.bodyCarrier (subA2 j).1) := fun j => by
      rw [Set.disjoint_left]
      intro y hyS1 hyA
      have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) ∩ G.stage.toThickened.thickening :=
        ⟨(subA2 j).2.1 hyA, G.stage.subStage_thickening_subset hα₁_200 hρ0 hρ hyS1⟩
      rw [G.childA_inter_stage j] at hy0
      have hyB : y ∈ Set.range ((G.stage.subStage hα₂_200 hρ0 hρ).toThickened.basisA j).map :=
        (subA2 j).2.2.2.2 ▸ ⟨hyA, hy0⟩
      exact Set.disjoint_left.mp hS_disj hyS1 ((G.stage.subStage hα₂_200 hρ0 hρ).toThickened.basisA_subset j hyB)
    have hS1_B2 : ∀ j, Disjoint (G.stage.subStage hα₁_200 hρ0 hρ).toThickened.thickening
        (SmoothModelGrope4D.bodyCarrier (subB2 j).1) := fun j => by
      rw [Set.disjoint_left]
      intro y hyS1 hyB
      have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) ∩ G.stage.toThickened.thickening :=
        ⟨(subB2 j).2.1 hyB, G.stage.subStage_thickening_subset hα₁_200 hρ0 hρ hyS1⟩
      rw [G.childB_inter_stage j] at hy0
      have hyB' : y ∈ Set.range ((G.stage.subStage hα₂_200 hρ0 hρ).toThickened.basisB j).map :=
        (subB2 j).2.2.2.2 ▸ ⟨hyB, hy0⟩
      exact Set.disjoint_left.mp hS_disj hyS1 ((G.stage.subStage hα₂_200 hρ0 hρ).toThickened.basisB_subset j hyB')
    have hAA : ∀ j₁ j₂, Disjoint (SmoothModelGrope4D.bodyCarrier (subA1 j₁).1)
        (SmoothModelGrope4D.bodyCarrier (subA2 j₂).1) := fun j₁ j₂ => by
      by_cases hj : j₁ = j₂
      · subst j₂; exact SmoothModelGrope4D.subGrope_body_disjoint (G.childA j₁) hα₁A hα₂A hρ0 hρ hsepA
      · exact (G.child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ by simp [hj])).mono
          (subA1 j₁).2.1 (subA2 j₂).2.1
    have hBB : ∀ j₁ j₂, Disjoint (SmoothModelGrope4D.bodyCarrier (subB1 j₁).1)
        (SmoothModelGrope4D.bodyCarrier (subB2 j₂).1) := fun j₁ j₂ => by
      by_cases hj : j₁ = j₂
      · subst j₂; exact SmoothModelGrope4D.subGrope_body_disjoint (G.childB j₁) hα₁B hα₂B hρ0 hρ hsepB
      · exact (G.child_body_pw (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ by simp [hj])).mono
          (subB1 j₁).2.1 (subB2 j₂).2.1
    have hAB : ∀ j₁ j₂, Disjoint (SmoothModelGrope4D.bodyCarrier (subA1 j₁).1)
        (SmoothModelGrope4D.bodyCarrier (subB2 j₂).1) := fun j₁ j₂ =>
      (G.child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ by simp)).mono
        (subA1 j₁).2.1 (subB2 j₂).2.1
    have hBA : ∀ j₁ j₂, Disjoint (SmoothModelGrope4D.bodyCarrier (subB1 j₁).1)
        (SmoothModelGrope4D.bodyCarrier (subA2 j₂).1) := fun j₁ j₂ =>
      (G.child_body_pw (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ by simp)).mono
        (subB1 j₁).2.1 (subA2 j₂).2.1
    change Disjoint
      ((G.stage.subStage hα₁_200 hρ0 hρ).toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (subA1 j).1) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (subB1 j).1))
      ((G.stage.subStage hα₂_200 hρ0 hρ).toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (subA2 j).1) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (subB2 j).1))
    exact Disjoint.union_left
      (Disjoint.union_left
        (Disjoint.union_right (Disjoint.union_right hS_disj (disjoint_iUnion_right.mpr hS1_A2)) (disjoint_iUnion_right.mpr hS1_B2))
        (disjoint_iUnion_left.mpr fun j₁ => Disjoint.union_right (Disjoint.union_right (hA1_S2 j₁) (disjoint_iUnion_right.mpr (hAA j₁))) (disjoint_iUnion_right.mpr (hAB j₁))))
      (disjoint_iUnion_left.mpr fun j₁ => Disjoint.union_right (Disjoint.union_right (hB1_S2 j₁) (disjoint_iUnion_right.mpr (hBA j₁))) (disjoint_iUnion_right.mpr (hBB j₁)))

end SmoothModelGropesAndParallelCopies

/-! ### Section 1.3 — Compact `C^∞` Local Inverse, Universal 4D Seam-Gluing, & BKKPR Fig. 17.2 `T_minus` -/

section Smooth4DSeamGluingAndTMinus

/-- **Compact Global Open-Neighborhood Diffeomorphism Theorem**:
If `F : Euc4 → M` is `ContMDiffOn ∞` with bijective chart differential on an open set `U ⊆ Euc4`,
and `F` is injective on a compact subset `K ⊆ U`, then there exists an open neighborhood `W` of `K`
(`K ⊆ W ⊆ U`) such that `Set.InjOn F W`, `IsOpen (F '' W)`, AND there exists an inverse `inv : M → Euc4`
that is `ContMDiffOn ∞` on `F '' W` with `inv (F z) = z` for all `z ∈ W` and `F (inv y) = y` for all
`y ∈ F '' W`! -/
theorem exists_open_diffeo_of_compact_injOn
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U K : Set Euc4} {F : Euc4 → M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hinj : Set.InjOn F K) :
    ∃ (W : Set Euc4) (inv : M → Euc4),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      Set.InjOn F W ∧
      IsOpen (F '' W) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W) ∧
      (∀ z ∈ W, inv (F z) = z) ∧
      (∀ y ∈ F '' W, F (inv y) = y) := by
  classical
  -- Step 1: By compactness of `K`, find `r > 0` such that `W := ⋃ x ∈ K, Metric.ball x r ⊆ U` and `Set.InjOn F W`!
  have hex_r : ∃ r > 0, (⋃ x ∈ K, Metric.ball x r) ⊆ U ∧ Set.InjOn F (⋃ x ∈ K, Metric.ball x r) := by
    by_contra hno
    push Not at hno
    -- First find `r₀ > 0` with `thickening r₀ K ⊆ U` (if `K = ∅`, trivial with `r = 1`).
    by_cases hKne : K.Nonempty
    · have hex_U : ∃ r₀ > 0, (⋃ x ∈ K, Metric.ball x r₀) ⊆ U := by
        obtain ⟨r₀, hr₀, hUsub⟩ : ∃ r₀ > 0, Metric.thickening r₀ K ⊆ U := by
          by_cases hUc : Uᶜ.Nonempty
          · obtain ⟨x₀, hx₀K, hmin⟩ := hK.exists_isMinOn hKne (Metric.continuous_infDist_pt Uᶜ).continuousOn
            have hpos : 0 < Metric.infDist x₀ Uᶜ :=
              (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (fun h => h (hKU hx₀K))
            refine ⟨Metric.infDist x₀ Uᶜ, hpos, fun z hz => ?_⟩
            rw [Metric.mem_thickening_iff] at hz
            rcases hz with ⟨x, hxK, hzx⟩
            have hle : Metric.infDist x₀ Uᶜ ≤ Metric.infDist x Uᶜ := hmin hxK
            by_contra hzU
            have hinf : Metric.infDist x Uᶜ ≤ dist x z := Metric.infDist_le_dist_of_mem hzU
            rw [dist_comm] at hzx
            linarith
          · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
            exact ⟨1, zero_lt_one, by simp [hUc]⟩
        refine ⟨r₀, hr₀, fun z hz => hUsub (Metric.mem_thickening_iff.mpr ?_)⟩
        rcases mem_iUnion₂.mp hz with ⟨x, hxK, hzx⟩
        exact ⟨x, hxK, Metric.mem_ball.mp hzx⟩
      obtain ⟨r₀, hr₀, hUsub₀⟩ := hex_U
      -- For every `n : ℕ`, with `ρ n = r₀ / (n + 1)`, `F` is not injective on `⋃ x ∈ K, ball x (ρ n)`!
      have hfail : ∀ n : ℕ, ∃ a b : Euc4,
          a ∈ (⋃ x ∈ K, Metric.ball x (r₀ / ((n : ℝ) + 1))) ∧
          b ∈ (⋃ x ∈ K, Metric.ball x (r₀ / ((n : ℝ) + 1))) ∧
          F a = F b ∧ a ≠ b := fun n => by
        have hρ_pos : 0 < r₀ / ((n : ℝ) + 1) := div_pos hr₀ (by positivity)
        have hρ_le : r₀ / ((n : ℝ) + 1) ≤ r₀ := div_le_self hr₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hsub : (⋃ x ∈ K, Metric.ball x (r₀ / ((n : ℝ) + 1))) ⊆ U :=
          (iUnion₂_mono fun _ _ => Metric.ball_subset_ball hρ_le).trans hUsub₀
        have hnotinj := hno (r₀ / ((n : ℝ) + 1)) hρ_pos hsub
        unfold Set.InjOn at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨a, ha, b, hb, hFab, hne⟩
        exact ⟨a, b, ha, hb, hFab, hne⟩
      choose a b ha hb hFab hne using hfail
      choose x_a hx_aK hda using fun n => mem_iUnion₂.mp (ha n)
      choose x_b hx_bK hdb using fun n => mem_iUnion₂.mp (hb n)
      -- Pass to a convergent subsequence of `(x_a n, x_b n)` in compact `K × K`!
      obtain ⟨⟨p, q⟩, ⟨hpK, hqK⟩, φ, hφ_mono, hφ_tend⟩ :=
        (hK.prod hK).tendsto_subseq (x := fun n => (x_a n, x_b n)) (fun n => ⟨hx_aK n, hx_bK n⟩)
      have hxa_tend : Tendsto (fun n => x_a (φ n)) atTop (𝓝 p) :=
        (continuous_fst.tendsto (p, q)).comp hφ_tend
      have hxb_tend : Tendsto (fun n => x_b (φ n)) atTop (𝓝 q) :=
        (continuous_snd.tendsto (p, q)).comp hφ_tend
      have hρ_tend : Tendsto (fun n => r₀ / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (r₀ : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (r₀ * 0)) :=
          tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
        rw [mul_zero] at h1
        have h2 : (fun n : ℕ => r₀ / ((φ n : ℝ) + 1)) = (fun n : ℕ => r₀ * (1 / ((n : ℝ) + 1))) ∘ φ := by
          funext n; simp [div_eq_mul_inv]
        rw [h2]; exact h1.comp hφ_mono.tendsto_atTop
      have ha_tend : Tendsto (fun n => a (φ n)) atTop (𝓝 p) := by
        rw [Metric.tendsto_nhds] at hxa_tend hρ_tend ⊢
        intro ε hε
        filter_upwards [hxa_tend (ε / 2) (half_pos hε), hρ_tend (ε / 2) (half_pos hε)] with n h1 h2
        have hd : dist (a (φ n)) (x_a (φ n)) < r₀ / ((φ n : ℝ) + 1) := Metric.mem_ball.mp (hda (φ n))
        have h2' : r₀ / ((φ n : ℝ) + 1) < ε / 2 := by
          have hpos : 0 < r₀ / ((φ n : ℝ) + 1) := div_pos hr₀ (by positivity)
          rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at h2; exact h2
        calc dist (a (φ n)) p ≤ dist (a (φ n)) (x_a (φ n)) + dist (x_a (φ n)) p := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := add_halves ε
      have hb_tend : Tendsto (fun n => b (φ n)) atTop (𝓝 q) := by
        rw [Metric.tendsto_nhds] at hxb_tend hρ_tend ⊢
        intro ε hε
        filter_upwards [hxb_tend (ε / 2) (half_pos hε), hρ_tend (ε / 2) (half_pos hε)] with n h1 h2
        have hd : dist (b (φ n)) (x_b (φ n)) < r₀ / ((φ n : ℝ) + 1) := Metric.mem_ball.mp (hdb (φ n))
        have h2' : r₀ / ((φ n : ℝ) + 1) < ε / 2 := by
          have hpos : 0 < r₀ / ((φ n : ℝ) + 1) := div_pos hr₀ (by positivity)
          rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at h2; exact h2
        calc dist (b (φ n)) q ≤ dist (b (φ n)) (x_b (φ n)) + dist (x_b (φ n)) q := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := add_halves ε
      -- Continuity of `F` on `U` gives `F p = F q`, hence `p = q` by `hinj`!
      have hFp : Tendsto (fun n => F (a (φ n))) atTop (𝓝 (F p)) :=
        (hF.continuousOn.continuousAt (hU.mem_nhds (hKU hpK))).tendsto.comp ha_tend
      have hFq : Tendsto (fun n => F (b (φ n))) atTop (𝓝 (F q)) :=
        (hF.continuousOn.continuousAt (hU.mem_nhds (hKU hqK))).tendsto.comp hb_tend
      have hFpq : F p = F q := tendsto_nhds_unique hFp (by simpa only [hFab] using hFq)
      have hpq : p = q := hinj hpK hqK hFpq
      subst hpq
      -- Local injectivity of `F` at `p ∈ U` contradicts `a (φ n) ≠ b (φ n)` with `F (a (φ n)) = F (b (φ n))`!
      obtain ⟨V, hV_open, hpV, _, hV_inj, _⟩ :=
        exists_open_injOn_of_contMDiffOn_bijective_fderiv hU hF hbij hU Subset.rfl (hKU hpK)
      have hEv : ∀ᶠ n in atTop, a (φ n) ∈ V ∧ b (φ n) ∈ V :=
        (ha_tend.eventually (hV_open.mem_nhds hpV)).and (hb_tend.eventually (hV_open.mem_nhds hpV))
      obtain ⟨n, haV, hbV⟩ := hEv.exists
      exact hne (φ n) (hV_inj haV hbV (hFab (φ n)))
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact hno 1 zero_lt_one (by simp) (by simp)
  obtain ⟨r, hr, hW_sub, hW_inj⟩ := hex_r
  let W : Set Euc4 := ⋃ x ∈ K, Metric.ball x r
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hKW : K ⊆ W := fun x hxK => mem_iUnion₂.mpr ⟨x, hxK, Metric.mem_ball_self hr⟩
  have hFW_open : IsOpen (F '' W) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hU hF hbij hW_open hW_sub
  let inv : M → Euc4 := fun y => if h : ∃ z ∈ W, F z = y then h.choose else 0
  have hinv_left : ∀ z ∈ W, inv (F z) = z := fun z hzW => by
    have hex : ∃ w ∈ W, F w = F z := ⟨z, hzW, rfl⟩
    simp only [inv, hex, ↓reduceDIte]
    exact hW_inj hex.choose_spec.1 hzW hex.choose_spec.2
  have hinv_right : ∀ y ∈ F '' W, F (inv y) = y := by
    rintro _ ⟨z, hzW, rfl⟩
    rw [hinv_left z hzW]
  -- `ContMDiffOn ∞ inv (F '' W)`: at every `y = F z` (`z ∈ W`), `inv` agrees locally with the IFT local inverse!
  have hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W) := by
    intro y hy
    rcases hy with ⟨z, hzW, rfl⟩
    let e := chartAt Euc4 (F z)
    have hFz_src : F z ∈ e.source := mem_chart_source Euc4 (F z)
    have hf_cd : ContDiffAt ℝ ∞ (e ∘ F) z := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ F) z :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds hFz_src)).comp z (hF.contMDiffAt (hU.mem_nhds (hW_sub hzW)))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z).toLinearMap (hbij z (hW_sub hzW))).toContinuousLinearEquiv
    have hfd : HasFDerivAt (e ∘ F) (L : Euc4 →L[ℝ] Euc4) z := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) z := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hf_cd.differentiableAt (by simp)).hasFDerivAt
    let φ := hf_cd.toOpenPartialHomeomorph (e ∘ F) hfd (by simp)
    have hφ_src : z ∈ φ.source := hf_cd.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hφ_symm_cd : ContDiffAt ℝ ∞ φ.symm (e (F z)) :=
      hf_cd.to_localInverse hfd (by simp)
    -- Open neighborhood `V_W := W ∩ φ.source ∩ F ⁻¹' e.source` of `z` in `Euc4`!
    let V_W : Set Euc4 := (W ∩ φ.source) ∩ (U ∩ F ⁻¹' e.source)
    have hVW_open : IsOpen V_W :=
      (hW_open.inter φ.open_source).inter (hF.continuousOn.isOpen_inter_preimage hU e.open_source)
    have hz_VW : z ∈ V_W := ⟨⟨hzW, hφ_src⟩, ⟨hW_sub hzW, hFz_src⟩⟩
    have hFVW_open : IsOpen (F '' V_W) :=
      isOpen_image_of_contMDiffOn_bijective_fderiv hU hF hbij hVW_open (fun _ hw => hw.2.1)
    have hinv_eq_loc : ∀ w ∈ F '' V_W, inv w = φ.symm (e w) := by
      rintro _ ⟨x, ⟨⟨hxW, hxφ⟩, ⟨_, hxe⟩⟩, rfl⟩
      rw [hinv_left x hxW]
      change x = φ.symm (φ x)
      exact (φ.left_inv hxφ).symm
    have hloc_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ.symm ∘ e) (F z) :=
      (contMDiffAt_iff_contDiffAt.mpr hφ_symm_cd).comp (F z)
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds hFz_src))
    have hEqEv : inv =ᶠ[𝓝 (F z)] (φ.symm ∘ e) :=
      Filter.eventually_of_mem (hFVW_open.mem_nhds ⟨z, hz_VW, rfl⟩) hinv_eq_loc
    exact (hloc_cd.congr_of_eventuallyEq hEqEv).contMDiffWithinAt
  exact ⟨W, inv, hW_open, hKW, hW_sub, hW_inj, hFW_open, hinv_cd, hinv_left, hinv_right⟩

/-- **1D Monotone Radial Collar Smoother**:
Given any `C^∞` radial profile `ρ : ℝ → ℝ` with `ρ 1 = 1` and `c ≤ deriv ρ r ≤ C` on `[1 - η, 1]`
(`0 < c ≤ C`), for `Λ := 2 * C` and sufficiently small `δ ∈ (0, η]` (`Λ * δ ≤ 1/4`), smoothly blends
`ρ` (on `[1 - δ/4, 1]`) with the linear profile `1 - Λ * (1 - r)` (on `[1 - δ, 1 - 3δ/4]`) while
maintaining strictly positive derivative `≥ c / 2 > 0` EVERYWHERE on `[1 - δ, 1]`! -/
def radialCollarBlend (Λ δ : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  let φ := 1 - Real.smoothTransition (2 * ((1 - r) / δ) - 1 / 2)
  φ * ρ r + (1 - φ) * (1 - Λ * (1 - r))

lemma radialCollarBlend_eq_rho {Λ δ : ℝ} (hδ : 0 < δ) {ρ : ℝ → ℝ} {r : ℝ}
    (hr : 1 - δ / 4 ≤ r) : radialCollarBlend Λ δ ρ r = ρ r := by
  unfold radialCollarBlend
  have h1 : 2 * ((1 - r) / δ) - 1 / 2 ≤ 0 := by
    have : (1 - r) / δ ≤ 1 / 4 := (div_le_iff₀ hδ).mpr (by linarith)
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h1]; ring

lemma radialCollarBlend_eq_lin {Λ δ : ℝ} (hδ : 0 < δ) {ρ : ℝ → ℝ} {r : ℝ}
    (hr : r ≤ 1 - 3 * δ / 4) : radialCollarBlend Λ δ ρ r = 1 - Λ * (1 - r) := by
  unfold radialCollarBlend
  have h1 : 1 ≤ 2 * ((1 - r) / δ) - 1 / 2 := by
    have : 3 / 4 ≤ (1 - r) / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  rw [Real.smoothTransition.one_of_one_le h1]; ring

lemma hasDerivAt_radialCollarBlend_pos {c C δ : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hδ : 0 < δ)
    {ρ : ℝ → ℝ} (hρ1 : ρ 1 = 1)
    (hρ_deriv : ∀ r ∈ Set.Icc (1 - δ) 1, ∃ d, HasDerivAt ρ d r ∧ c ≤ d ∧ d ≤ C)
    {r : ℝ} (hr : r ∈ Set.Icc (1 - δ) 1) :
    ∃ d, HasDerivAt (radialCollarBlend (2 * C) δ ρ) d r ∧ c ≤ d := by
  obtain ⟨dρ, hdρ, hdρ_lo, hdρ_hi⟩ := hρ_deriv r hr
  -- Show `1 - (2 * C) * (1 - r) ≤ ρ r` by Mean Value Theorem (`deriv ρ ≤ C` on `[r, 1]`):
  have hρ_ge : 1 - 2 * C * (1 - r) ≤ ρ r := by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · simp [hρ1]
    · have hcont : ContinuousOn ρ (Set.Icc r 1) := fun t ht =>
        let ⟨_, hd, _, _⟩ := hρ_deriv t ⟨hr.1.trans ht.1, ht.2⟩
        hd.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ ρ (Set.Ioo r 1) := fun t ht =>
        let ⟨_, hd, _, _⟩ := hρ_deriv t ⟨hr.1.trans ht.1.le, ht.2.le⟩
        hd.differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope ρ hlt hcont hdiff
      obtain ⟨dξ, hdξ, _, hdξ_hi⟩ := hρ_deriv ξ ⟨hr.1.trans hξ.1.le, hξ.2.le⟩
      rw [hdξ.deriv] at hslope
      have hmul : dξ * (1 - r) = ρ 1 - ρ r := (eq_div_iff (by linarith : 1 - r ≠ 0)).mp hslope
      rw [hρ1] at hmul
      nlinarith
  -- Compute derivative of `radialCollarBlend (2 * C) δ ρ` at `r`!
  let u : ℝ → ℝ := fun t => 2 * ((1 - t) / δ) - 1 / 2
  have hu : HasDerivAt u (-(2 / δ)) r := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) r := by
      have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
      have hEq : (0 : ℝ) - 1 = -1 := by ring
      exact hEq ▸ h
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) / δ) (-1 / δ) r := h1.div_const δ
    have h3 : HasDerivAt (fun t : ℝ => 2 * ((1 - t) / δ) - 1 / 2) (2 * (-1 / δ) - 0) r :=
      (h2.const_mul 2).sub (hasDerivAt_const r (1 / 2 : ℝ))
    have hEq : 2 * (-1 / δ) - 0 = -(2 / δ) := by ring
    exact hEq ▸ h3
  have hst : HasDerivAt (fun t => Real.smoothTransition (u t))
      (deriv Real.smoothTransition (u r) * -(2 / δ)) r :=
    (Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) (u r)).hasDerivAt.comp r hu
  have hφ : HasDerivAt (fun t => 1 - Real.smoothTransition (u t))
      (-(deriv Real.smoothTransition (u r) * -(2 / δ))) r := by
    have h1 := (hasDerivAt_const r (1 : ℝ)).sub hst
    have hEq : (0 : ℝ) - deriv Real.smoothTransition (u r) * -(2 / δ) =
        -(deriv Real.smoothTransition (u r) * -(2 / δ)) := by ring
    exact hEq ▸ h1
  have hlin : HasDerivAt (fun t => 1 - 2 * C * (1 - t)) (2 * C) r := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) r := by
      have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
      have hEq : (0 : ℝ) - 1 = -1 := by ring
      exact hEq ▸ h
    have h2 : HasDerivAt (fun t : ℝ => 1 - 2 * C * (1 - t)) (0 - 2 * C * (-1)) r :=
      (hasDerivAt_const r (1 : ℝ)).sub (h1.const_mul (2 * C))
    exact h2.congr_deriv (by ring)
  have h1 := hφ.mul hdρ
  have h2 := hst.mul hlin
  have htot : HasDerivAt (radialCollarBlend (2 * C) δ ρ)
      ((-(deriv Real.smoothTransition (u r) * -(2 / δ))) * ρ r + (1 - Real.smoothTransition (u r)) * dρ +
       ((deriv Real.smoothTransition (u r) * -(2 / δ)) * (1 - 2 * C * (1 - r)) + Real.smoothTransition (u r) * (2 * C))) r := by
    have hEq : radialCollarBlend (2 * C) δ ρ = fun t =>
        (1 - Real.smoothTransition (u t)) * ρ t + Real.smoothTransition (u t) * (1 - 2 * C * (1 - t)) := by
      funext t; unfold radialCollarBlend u; ring
    rw [hEq]; exact h1.add h2
  have hst0 : 0 ≤ Real.smoothTransition (u r) := Real.smoothTransition.nonneg _
  have hst1 : Real.smoothTransition (u r) ≤ 1 := Real.smoothTransition.le_one _
  have hst_deriv_nn : 0 ≤ deriv Real.smoothTransition (u r) :=
    Real.smoothTransition.monotone.deriv_nonneg
  refine ⟨_, htot, ?_⟩
  have hterm3 : 0 ≤ (2 / δ) * deriv Real.smoothTransition (u r) * (ρ r - (1 - 2 * C * (1 - r))) := by
    have h2δ : 0 < 2 / δ := div_pos (by norm_num) hδ
    have hdiff : 0 ≤ ρ r - (1 - 2 * C * (1 - r)) := by linarith
    exact mul_nonneg (mul_nonneg h2δ.le hst_deriv_nn) hdiff
  nlinarith

/-- **Explicit BKKPR Fig. 17.2 Linking Annulus Core on `modelPuncturedTorus4D`**:
Connects `basisA.subDiscRot (+α)` (`s = +1`) to `basisA.subDiscRot (-α)` (`s = -1`) inside
`modelPuncturedTorus4D` along `θ ↦ θ`, `φ(s) = rotAngle2D ((1/8) sin α * s) (-e₀)`,
`v(s) = rotAngle2D (π * (1 - s)) (+e₀)` — hitting the core of `basisB` at the **UNIQUE** point
`(θ = -e₀, s = 0)` (`torusThickMap (-e₀) (-e₀) (-e₀)`), completely avoiding the puncture `B°`
and the unshifted `basisA.subDisc 0 ρ`! -/
def modelLinkingAnnulusCore (α : ℝ) (θ : BoundaryS1) (s : ℝ) : Euc4 :=
  torusThickMap θ.1
    (rotAngle2D ((1 / 8 : ℝ) * Real.sin α * s) torusAntiE0)
    (rotAngle2D (Real.pi * (1 - s)) torusBaseE0)

lemma modelLinkingAnnulusCore_mem_torus {α : ℝ} (hα : |α| ≤ 1 / 16) (θ : BoundaryS1)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    modelLinkingAnnulusCore α θ s ∈ modelPuncturedTorus4D := by
  have hsin : |Real.sin α| ≤ 1 / 16 := (Real.abs_sin_le_abs).trans hα
  have habs : |(1 / 8 : ℝ) * Real.sin α * s| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hs1 : |s| ≤ 1 := abs_le.mpr hs
    nlinarith [abs_nonneg (Real.sin α), abs_nonneg s]
  have hφ0 : (rotAngle2D ((1 / 8 : ℝ) * Real.sin α * s) torusAntiE0) 0 ≤ -(1 / 2) := by
    rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * Real.sin α * s)
    nlinarith [sq_abs ((1 / 8 : ℝ) * Real.sin α * s), (abs_le.mp habs).1, (abs_le.mp habs).2]
  have hφ_dist : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * Real.sin α * s) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]; nlinarith
  let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * Real.sin α * s) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let v : ClosedD2 := ⟨rotAngle2D (Real.pi * (1 - s)) torusBaseE0,
    mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  exact ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 +
    ‖rotAngle2D ((1 / 8 : ℝ) * Real.sin α * s) torusAntiE0 - torusBaseE0‖ ^ 2 by
      nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖], trivial⟩, rfl⟩

lemma modelLinkingAnnulusCore_pos_end {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (θ : BoundaryS1) :
    modelLinkingAnnulusCore α θ 1 =
      torusBasisAMap (subDiscRotAttachingCoord hα hρ0 hρ
        ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩) := by
  unfold modelLinkingAnnulusCore torusBasisAMap subDiscRotAttachingCoord boundaryS1ToD2
  simp only [sub_self, mul_zero, mul_one, rotAngle2D_zero, PiLp.zero_apply, add_zero, neg_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]

lemma modelLinkingAnnulusCore_neg_end {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (θ : BoundaryS1) :
    modelLinkingAnnulusCore α θ (-1) =
      torusBasisAMap (subDiscRotAttachingCoord (by rwa [abs_neg] : |-α| ≤ 1 / 16) hρ0 hρ
        ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩) := by
  unfold modelLinkingAnnulusCore torusBasisAMap subDiscRotAttachingCoord boundaryS1ToD2
  have h2pi : rotAngle2D (Real.pi * (1 - (-1))) torusBaseE0 = torusBaseE0 := by
    rw [show Real.pi * (1 - (-1)) = 2 * Real.pi by ring, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [torusBaseE0, Real.cos_two_pi, Real.sin_two_pi]
  simp only [h2pi, Real.sin_neg, PiLp.zero_apply, mul_zero, add_zero, neg_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, rotAngle2D_zero]
  congr 1; ring_nf

lemma modelLinkingAnnulusCore_unique_hit_basisB_core {α : ℝ} (θ φ : BoundaryS1)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    modelLinkingAnnulusCore α θ s = torusThickMap torusAntiE0 φ.1 torusAntiE0 ↔
      (θ : Euc 2) = torusAntiE0 ∧ s = 0 ∧ (φ : Euc 2) = torusAntiE0 := by
  constructor
  · intro hEq
    unfold modelLinkingAnnulusCore at hEq
    have hinv1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (by rw [norm_rotAngle2D ((1 / 8 : ℝ) * Real.sin α * s), norm_torusAntiE0])
      (by rw [norm_rotAngle2D (Real.pi * (1 - s)), norm_torusBaseE0])
    have hinv2 := torusThickInv_leftInverse norm_torusAntiE0 (mem_sphere_zero_iff_norm.mp φ.2)
      (by rw [norm_torusAntiE0])
    have hθ : (θ : Euc 2) = torusAntiE0 := by
      have := congrArg torusThickInvTheta hEq; rwa [hinv1.1, hinv2.1] at this
    have hv : rotAngle2D (Real.pi * (1 - s)) torusBaseE0 = torusAntiE0 := by
      have := congrArg torusThickInvV hEq; rwa [hinv1.2.2, hinv2.2.2] at this
    have hcos : Real.cos (Real.pi * (1 - s)) = -1 := by
      have := congrArg (fun w : Euc 2 => w 0) hv
      simpa [rotAngle2D_torusBaseE0, torusAntiE0, Matrix.cons_val_zero] using this
    have hs0 : s = 0 := by
      have hcos_s : Real.cos (Real.pi * s) = 1 := by
        have h1 : Real.cos (Real.pi * (1 - s)) = -Real.cos (Real.pi * s) := by
          rw [show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.cos_pi_sub]
        linarith
      by_contra hne
      have habs_pos : 0 < |Real.pi * s| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_pos Real.pi_pos (abs_pos.mpr hne)
      have habs_le : |Real.pi * s| ≤ Real.pi := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos, abs_le.mpr hs]
      have hlt : Real.cos (Real.pi * s) < 1 := by
        rw [← Real.cos_abs]
        have hpos_sin := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl habs_le habs_pos
        simpa [Real.cos_zero] using hpos_sin
      linarith
    have hφ : (φ : Euc 2) = torusAntiE0 := by
      have := congrArg torusThickInvPhi hEq
      rw [hinv1.2.1, hinv2.2.1, hs0, mul_zero, rotAngle2D_zero] at this
      exact this.symm
    exact ⟨hθ, hs0, hφ⟩
  · rintro ⟨hθ, rfl, hφ⟩
    unfold modelLinkingAnnulusCore
    rw [hθ, hφ, mul_zero, rotAngle2D_zero, sub_zero, mul_one]
    have hpi : rotAngle2D Real.pi torusBaseE0 = torusAntiE0 := by
      rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp [torusAntiE0, Real.cos_pi, Real.sin_pi]
    rw [hpi]

/-! #### Section 1.3.2 — Global `C^∞` Extension from `StandardHandle` & Universal 4D Seam-Gluing -/

/-- Smooth radial clamp `Euc 2 → Euc 2` which equals `id` on `{‖u‖ ≤ 1 + η/2}` and maps all of
`Euc 2` into `{‖u‖ ≤ 1 + η}` (`0 < η`). -/
def smoothClamp2D (η : ℝ) (u : Euc 2) : Euc 2 :=
  let t : ℝ := (‖u‖ ^ 2 - (1 + η / 2) ^ 2) / ((1 + η) ^ 2 - (1 + η / 2) ^ 2)
  (1 - Real.smoothTransition t) • u

lemma contDiff_smoothClamp2D {η : ℝ} : ContDiff ℝ ∞ (smoothClamp2D η) := by
  unfold smoothClamp2D
  have hnormsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
    have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u : Euc 2 => (u 0) ^ 2 + (u 1) ^ 2 := by
      funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2)
  have ht : ContDiff ℝ ∞ (fun u : Euc 2 =>
      (‖u‖ ^ 2 - (1 + η / 2) ^ 2) / ((1 + η) ^ 2 - (1 + η / 2) ^ 2)) :=
    (hnormsq.sub contDiff_const).div_const _
  exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp ht)).smul contDiff_id

lemma smoothClamp2D_eq_self {η : ℝ} (hη : 0 < η) {u : Euc 2} (hu : ‖u‖ ≤ 1 + η / 2) :
    smoothClamp2D η u = u := by
  unfold smoothClamp2D; dsimp only
  have hden : 0 < (1 + η) ^ 2 - (1 + η / 2) ^ 2 := by nlinarith
  have hnum : ‖u‖ ^ 2 - (1 + η / 2) ^ 2 ≤ 0 := by nlinarith [norm_nonneg u]
  have htle : (‖u‖ ^ 2 - (1 + η / 2) ^ 2) / ((1 + η) ^ 2 - (1 + η / 2) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hden.le
  rw [Real.smoothTransition.zero_of_nonpos htle, sub_zero, one_smul]

lemma norm_smoothClamp2D_le {η : ℝ} (hη : 0 < η) (u : Euc 2) :
    ‖smoothClamp2D η u‖ ≤ 1 + η := by
  unfold smoothClamp2D; dsimp only
  have hden : 0 < (1 + η) ^ 2 - (1 + η / 2) ^ 2 := by nlinarith
  by_cases hle : ‖u‖ ≤ 1 + η
  · rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    have hnn : 0 ≤ Real.smoothTransition ((‖u‖ ^ 2 - (1 + η / 2) ^ 2) /
        ((1 + η) ^ 2 - (1 + η / 2) ^ 2)) := Real.smoothTransition.nonneg _
    nlinarith [norm_nonneg u]
  · push Not at hle
    have hge1 : 1 ≤ (‖u‖ ^ 2 - (1 + η / 2) ^ 2) / ((1 + η) ^ 2 - (1 + η / 2) ^ 2) := by
      rw [one_le_div hden]; nlinarith [norm_nonneg u]
    rw [Real.smoothTransition.one_of_one_le hge1, sub_self, zero_smul, norm_zero]
    linarith

/-- Smooth clamp `Euc4 → Euc4` equal to `id` on `{‖u‖ ≤ 1 + η/2 ∧ ‖v‖ ≤ 1 + η/2}` and mapping
all of `Euc4` into `{‖u‖ ≤ 1 + η ∧ ‖v‖ ≤ 1 + η}`. -/
def smoothClamp4D (η : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (smoothClamp2D η (euc4ToEuc2Prod z).1, smoothClamp2D η (euc4ToEuc2Prod z).2)

lemma contDiff_smoothClamp4D {η : ℝ} : ContDiff ℝ ∞ (smoothClamp4D η) := by
  unfold smoothClamp4D
  exact contDiff_euc2ProdToEuc4.comp
    ((contDiff_smoothClamp2D.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
      (contDiff_smoothClamp2D.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))

/-- Extend any `ContMDiffOn ∞` map `F : Euc4 → M` defined on an open neighborhood `W` of
`handleToEuc4 '' Set.univ` to a global `ContMDiff ∞` map `F_ext : Euc4 → M` agreeing with `F`
on an open neighborhood of `handleToEuc4 '' Set.univ` (hence with identical values and `fderiv`
at every point of `StandardHandle`). -/
theorem extend_contMDiffOn_standardHandle_to_euc4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W : Set Euc4} {F : Euc4 → M}
    (hW_open : IsOpen W)
    (hW_sub : handleToEuc4 '' Set.univ ⊆ W)
    (hF : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W) :
    ∃ F_ext : Euc4 → M,
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_ext ∧
      (∀ z ∈ handleToEuc4 '' Set.univ, F_ext =ᶠ[𝓝 z] F) ∧
      (∀ p : StandardHandle, F_ext (handleToEuc4 p) = F (handleToEuc4 p)) := by
  have hK_cpt : IsCompact (handleToEuc4 '' (Set.univ : Set StandardHandle)) :=
    isCompact_univ.image isEmbedding_handleToEuc4.continuous
  obtain ⟨r₀, hr₀, hthick⟩ : ∃ r₀ > 0,
      Metric.thickening r₀ (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ W := by
    by_cases hWc : Wᶜ.Nonempty
    · have hKne : (handleToEuc4 '' (Set.univ : Set StandardHandle)).Nonempty :=
        ⟨handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          ⟨_, trivial, rfl⟩⟩
      obtain ⟨x₀, hx₀K, hmin⟩ := hK_cpt.exists_isMinOn hKne (Metric.continuous_infDist_pt Wᶜ).continuousOn
      have hpos : 0 < Metric.infDist x₀ Wᶜ :=
        (hW_open.isClosed_compl.notMem_iff_infDist_pos hWc).mp (fun h => h (hW_sub hx₀K))
      refine ⟨Metric.infDist x₀ Wᶜ, hpos, fun z hz => ?_⟩
      rcases Metric.mem_thickening_iff.mp hz with ⟨x, hxK, hzx⟩
      have hle : Metric.infDist x₀ Wᶜ ≤ Metric.infDist x Wᶜ := hmin hxK
      by_contra hzW
      have hinf : Metric.infDist x Wᶜ ≤ dist x z := Metric.infDist_le_dist_of_mem hzW
      rw [dist_comm] at hzx; linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hWc
      exact ⟨1, zero_lt_one, by simp [hWc]⟩
  let η : ℝ := min (r₀ / 4) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hclamp_mem : ∀ z : Euc4, smoothClamp4D η z ∈ W := fun z => by
    apply hthick
    rw [Metric.mem_thickening_iff]
    let u₁ : Euc 2 := smoothClamp2D η (euc4ToEuc2Prod z).1
    let v₁ : Euc 2 := smoothClamp2D η (euc4ToEuc2Prod z).2
    have hu₁ : ‖u₁‖ ≤ 1 + η := norm_smoothClamp2D_le hη _
    have hv₁ : ‖v₁‖ ≤ 1 + η := norm_smoothClamp2D_le hη _
    let u₀ : ClosedD2 := ⟨(1 + η)⁻¹ • u₁, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
      exact (inv_mul_le_iff₀ (by linarith)).mpr (by linarith)⟩
    let v₀ : ClosedD2 := ⟨(1 + η)⁻¹ • v₁, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
      exact (inv_mul_le_iff₀ (by linarith)).mpr (by linarith)⟩
    refine ⟨handleToEuc4 (u₀, v₀), ⟨(u₀, v₀), trivial, rfl⟩, ?_⟩
    have hdu : ‖u₁ - u₀.1‖ ≤ η := by
      have hsub : u₁ - u₀.1 = (η / (1 + η)) • u₁ := by
        change u₁ - (1 + η)⁻¹ • u₁ = _
        have hc : (1 : ℝ) - (1 + η)⁻¹ = η / (1 + η) := by field_simp [show (1 : ℝ) + η ≠ 0 by linarith]; ring
        rw [← hc, sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hη.le (by linarith))]
      have hmul : (η / (1 + η)) * ‖u₁‖ ≤ (η / (1 + η)) * (1 + η) :=
        mul_le_mul_of_nonneg_left hu₁ (div_nonneg hη.le (by linarith))
      rwa [div_mul_cancel₀ _ (by linarith : (1 : ℝ) + η ≠ 0)] at hmul
    have hdv : ‖v₁ - v₀.1‖ ≤ η := by
      have hsub : v₁ - v₀.1 = (η / (1 + η)) • v₁ := by
        change v₁ - (1 + η)⁻¹ • v₁ = _
        have hc : (1 : ℝ) - (1 + η)⁻¹ = η / (1 + η) := by field_simp [show (1 : ℝ) + η ≠ 0 by linarith]; ring
        rw [← hc, sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hη.le (by linarith))]
      have hmul : (η / (1 + η)) * ‖v₁‖ ≤ (η / (1 + η)) * (1 + η) :=
        mul_le_mul_of_nonneg_left hv₁ (div_nonneg hη.le (by linarith))
      rwa [div_mul_cancel₀ _ (by linarith : (1 : ℝ) + η ≠ 0)] at hmul
    have hsq : dist (smoothClamp4D η z) (handleToEuc4 (u₀, v₀)) ^ 2 = ‖u₁ - u₀.1‖ ^ 2 + ‖v₁ - v₀.1‖ ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [smoothClamp4D, handleToEuc4, euc2ProdToEuc4, u₁, v₁, Real.norm_eq_abs, sq_abs]
      ring
    have hle2 : dist (smoothClamp4D η z) (handleToEuc4 (u₀, v₀)) ^ 2 ≤ (2 * η) ^ 2 := by
      rw [hsq]
      have h1 : ‖u₁ - u₀.1‖ ^ 2 ≤ η ^ 2 := (sq_le_sq₀ (norm_nonneg _) hη.le).mpr hdu
      have h2 : ‖v₁ - v₀.1‖ ^ 2 ≤ η ^ 2 := (sq_le_sq₀ (norm_nonneg _) hη.le).mpr hdv
      nlinarith
    have hle : dist (smoothClamp4D η z) (handleToEuc4 (u₀, v₀)) ≤ 2 * η := by
      nlinarith [dist_nonneg (x := smoothClamp4D η z) (y := handleToEuc4 (u₀, v₀))]
    have h2η : 2 * η < r₀ := by
      have : η ≤ r₀ / 4 := min_le_left _ _
      linarith
    exact lt_of_le_of_lt hle h2η
  let F_ext : Euc4 → M := F ∘ smoothClamp4D η
  refine ⟨F_ext, fun z => (hF.contMDiffAt (hW_open.mem_nhds (hclamp_mem z))).comp z
    (contDiff_smoothClamp4D.contMDiff.contMDiffAt), ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    let V : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ < 1 + η / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + η / 2}
    have hV_open : IsOpen V :=
      (isOpen_lt (continuous_norm.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const)
    have hpV : handleToEuc4 p ∈ V := by
      refine ⟨?_, ?_⟩
      · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        linarith [mem_closedBall_zero_iff.mp p.1.2]
      · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        linarith [mem_closedBall_zero_iff.mp p.2.2]
    refine Filter.eventually_of_mem (hV_open.mem_nhds hpV) fun z hz => ?_
    change F (smoothClamp4D η z) = F z
    unfold smoothClamp4D
    rw [smoothClamp2D_eq_self hη hz.1.le, smoothClamp2D_eq_self hη hz.2.le, euc2ProdToEuc4_euc4ToEuc2Prod]
  · intro p
    change F (smoothClamp4D η (handleToEuc4 p)) = F (handleToEuc4 p)
    unfold smoothClamp4D handleToEuc4
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,
      smoothClamp2D_eq_self hη (by linarith [mem_closedBall_zero_iff.mp p.1.2]),
      smoothClamp2D_eq_self hη (by linarith [mem_closedBall_zero_iff.mp p.2.2])]

/-- Continuous linear map `euc2ProdToEuc4 : (Euc 2 × Euc 2) →L[ℝ] Euc4`. -/
def euc2ProdToEuc4CLM : (Euc 2 × Euc 2) →L[ℝ] Euc4 where
  toFun := euc2ProdToEuc4
  map_add' x y := by ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3]
  map_smul' r x := by ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3]
  cont := contDiff_euc2ProdToEuc4.continuous

/-- Continuous linear map `(fun z => (euc4ToEuc2Prod z).1) : Euc4 →L[ℝ] Euc 2`. -/
def euc4FstCLM : Euc4 →L[ℝ] Euc 2 where
  toFun z := (euc4ToEuc2Prod z).1
  map_add' x y := by ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1]
  map_smul' r x := by ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1]
  cont := continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous

/-- Continuous linear map `(fun z => (euc4ToEuc2Prod z).2) : Euc4 →L[ℝ] Euc 2`. -/
def euc4SndCLM : Euc4 →L[ℝ] Euc 2 where
  toFun z := (euc4ToEuc2Prod z).2
  map_add' x y := by ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1]
  map_smul' r x := by ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1]
  cont := continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous

/-- Unit radial vector `(‖u‖⁻¹ • u, 0)` in `Euc4`. -/
def collarRadUnit (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  euc2ProdToEuc4 (‖u‖⁻¹ • u, 0)

lemma norm_collarRadUnit {z : Euc4} (hu : (euc4ToEuc2Prod z).1 ≠ 0) : ‖collarRadUnit z‖ = 1 := by
  have hsq : ‖collarRadUnit z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [collarRadUnit, euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Real.norm_eq_abs, sq_abs,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have hnu : ‖(euc4ToEuc2Prod z).1‖ ^ 2 =
        (euc4ToEuc2Prod z).1 0 ^ 2 + (euc4ToEuc2Prod z).1 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hne : ‖(euc4ToEuc2Prod z).1‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    calc (‖(euc4ToEuc2Prod z).1‖⁻¹ * (euc4ToEuc2Prod z).1 0) ^ 2 +
          (‖(euc4ToEuc2Prod z).1‖⁻¹ * (euc4ToEuc2Prod z).1 1) ^ 2
        = (‖(euc4ToEuc2Prod z).1‖⁻¹) ^ 2 *
            ((euc4ToEuc2Prod z).1 0 ^ 2 + (euc4ToEuc2Prod z).1 1 ^ 2) := by ring
      _ = (‖(euc4ToEuc2Prod z).1‖ ^ 2)⁻¹ * ‖(euc4ToEuc2Prod z).1‖ ^ 2 := by rw [← hnu, inv_pow]
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hne)
  nlinarith [norm_nonneg (collarRadUnit z)]

lemma inner_collarRadUnit (z w : Euc4) :
    inner ℝ w (collarRadUnit z) =
      inner ℝ (euc4ToEuc2Prod w).1 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) := by
  simp only [collarRadUnit, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, euc4ToEuc2Prod,
    mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
    mkEuc2_apply_0, mkEuc2_apply_1, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    zero_mul, add_zero]

/-- Radial linear collar map `L_Λ (u, v) = ((1 - Λ (1 - ‖u‖)) * ‖u‖⁻¹ • u, v)`. -/
def collarLinMap (Λ : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  euc2ProdToEuc4 (((1 - Λ * (1 - ‖u‖)) * ‖u‖⁻¹) • u, (euc4ToEuc2Prod z).2)

/-- Smooth cutoff `φ_δ(z) = smoothTransition (2 ((1 - ‖u‖) / δ) - 1/2)`. -/
def collarCut (δ : ℝ) (z : Euc4) : ℝ :=
  Real.smoothTransition (2 * ((1 - ‖(euc4ToEuc2Prod z).1‖) / δ) - 1 / 2)

/-- Smooth collar transition blend `φ_δ • T + (1 - φ_δ) • L_Λ`. -/
def collarBlendMap (Λ δ : ℝ) (T : Euc4 → Euc4) (z : Euc4) : Euc4 :=
  collarCut δ z • T z + (1 - collarCut δ z) • collarLinMap Λ z

/-- If `T : Euc4 → Euc4` is `C^∞` on an open `U ⊇ K_ρ := {‖u‖ = 1 ∧ ‖v‖ ≤ ρ}` and equals `id`
on `K_ρ`, then at every `z₀ ∈ K_ρ`, `fderiv ℝ T z₀` fixes every tangent vector `w ⊥ collarRadUnit z₀`. -/
lemma fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2
    {U : Set Euc4} {T : Euc4 → Euc4} {ρ : ℝ}
    (hU : IsOpen U) (hρ0 : 0 < ρ)
    (hK_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ U)
    (hT_cd : ContDiffOn ℝ ∞ T U)
    (hT_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T z = z)
    {z₀ : Euc4} (hz₀ : ‖(euc4ToEuc2Prod z₀).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z₀).2‖ ≤ ρ)
    {w : Euc4} (hw : inner ℝ w (collarRadUnit z₀) = 0) :
    fderiv ℝ T z₀ w = w := by
  let K : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  have hfdT_cont : ContinuousOn (fderiv ℝ T) U := hT_cd.continuousOn_fderiv_of_isOpen hU (by simp)
  let u₀ : Euc 2 := (euc4ToEuc2Prod z₀).1
  let v₀ : Euc 2 := (euc4ToEuc2Prod z₀).2
  have hu₀ : ‖u₀‖ = 1 := hz₀.1
  have hwu₀ : inner ℝ (euc4ToEuc2Prod w).1 u₀ = 0 := by
    have h1 := inner_collarRadUnit z₀ w
    simpa [u₀, hu₀] using h1.symm.trans hw
  -- Part A: `fderiv ℝ T z₀ (0, wv) = (0, wv)`.
  have hfv : ∀ wv : Euc 2, fderiv ℝ T z₀ (euc2ProdToEuc4 (0, wv)) = euc2ProdToEuc4 (0, wv) := by
    intro wv
    have hlt : ∀ z ∈ K, ‖(euc4ToEuc2Prod z).2‖ < ρ →
        fderiv ℝ T z (euc2ProdToEuc4 (0, wv)) = euc2ProdToEuc4 (0, wv) := by
      intro z hz hvlt
      let γ : ℝ → Euc4 := fun t => z + t • euc2ProdToEuc4 (0, wv)
      have hγ0 : γ 0 = z := by simp [γ]
      have hγ_deriv : HasDerivAt γ (euc2ProdToEuc4 (0, wv)) 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (euc2ProdToEuc4 (0, wv))).const_add z
      have hTγ_ev : (T ∘ γ) =ᶠ[𝓝 (0 : ℝ)] γ := by
        have hopen : IsOpen {t : ℝ | ‖(euc4ToEuc2Prod (γ t)).2‖ < ρ} :=
          isOpen_lt (continuous_norm.comp (euc4SndCLM.continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const)))) continuous_const
        refine Filter.eventually_of_mem (hopen.mem_nhds (by simpa [γ] using hvlt)) fun t ht => ?_
        apply hT_id (γ t)
        · have h1 : (euc4ToEuc2Prod (γ t)).1 = (euc4ToEuc2Prod z).1 := by
            ext i; fin_cases i <;> simp [γ, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc2_apply_0, mkEuc2_apply_1]
          rw [h1]; exact hz.1
        · exact ht.le
      have hTd : HasFDerivAt T (fderiv ℝ T z) (γ 0) := by
        rw [hγ0]; exact ((hT_cd.contDiffAt (hU.mem_nhds (hK_sub hz))).differentiableAt (by simp)).hasFDerivAt
      exact (hTd.comp_hasDerivAt 0 hγ_deriv).unique (hγ_deriv.congr_of_eventuallyEq hTγ_ev)
    let zn : ℕ → Euc4 := fun n => euc2ProdToEuc4 (u₀, (1 - 1 / ((n : ℝ) + 2)) • v₀)
    have hzn_tend : Tendsto zn atTop (𝓝 z₀) := by
      have h10 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h.congr fun n => ?_; simp [Function.comp]; ring_nf
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h10
      have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • v₀) atTop (𝓝 v₀) := by
        simpa using h1.smul (tendsto_const_nhds (x := v₀))
      have h3 : Tendsto (fun n : ℕ => euc2ProdToEuc4 (u₀, (1 - 1 / ((n : ℝ) + 2)) • v₀)) atTop
          (𝓝 (euc2ProdToEuc4 (u₀, v₀))) :=
        (euc2ProdToEuc4CLM.continuous.tendsto (u₀, v₀)).comp ((tendsto_const_nhds (x := u₀)).prodMk_nhds h2)
      rwa [show euc2ProdToEuc4 (u₀, v₀) = z₀ from euc2ProdToEuc4_euc4ToEuc2Prod z₀] at h3
    have hzn_eq : ∀ n : ℕ, fderiv ℝ T (zn n) (euc2ProdToEuc4 (0, wv)) = euc2ProdToEuc4 (0, wv) := fun n => by
      have hfac_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have hfac_lt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have hv_lt : ‖(euc4ToEuc2Prod (zn n)).2‖ < ρ := by
        simp only [zn, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hfac_pos]
        have : (1 - 1 / ((n : ℝ) + 2)) * ‖v₀‖ ≤ (1 - 1 / ((n : ℝ) + 2)) * ρ :=
          mul_le_mul_of_nonneg_left hz₀.2 hfac_pos.le
        nlinarith [hz₀.2]
      exact hlt (zn n) ⟨by simp [zn, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀], hv_lt.le⟩ hv_lt
    have hlim : Tendsto (fun n => fderiv ℝ T (zn n) (euc2ProdToEuc4 (0, wv))) atTop
        (𝓝 (fderiv ℝ T z₀ (euc2ProdToEuc4 (0, wv)))) :=
      ((ContinuousLinearMap.apply ℝ Euc4 (euc2ProdToEuc4 (0, wv))).continuous.tendsto _).comp
        ((hfdT_cont.continuousAt (hU.mem_nhds (hK_sub hz₀))).tendsto.comp hzn_tend)
    exact tendsto_nhds_unique hlim (by simpa only [hzn_eq] using tendsto_const_nhds)
  -- Part B: `fderiv ℝ T z₀ ((euc4ToEuc2Prod w).1, 0) = ((euc4ToEuc2Prod w).1, 0)`.
  have hfu : fderiv ℝ T z₀ (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, 0)) =
      euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, 0) := by
    let u_t : Euc 2 := (euc4ToEuc2Prod w).1
    let Ju₀ : Euc 2 := WithLp.toLp 2 ![-u₀ 1, u₀ 0]
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4CLM (Real.cos t • u₀ + Real.sin t • Ju₀, v₀)
    have hγ_K : ∀ t : ℝ, γ t ∈ K := fun t => by
      refine ⟨?_, ?_⟩
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (Real.cos t • u₀ + Real.sin t • Ju₀, v₀))).1‖ = 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hsq : ‖Real.cos t • u₀ + Real.sin t • Ju₀‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Ju₀, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have hu2 : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
            have h := congrArg (· ^ 2) hu₀
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
            simpa [Real.norm_eq_abs, sq_abs] using h
          nlinarith [Real.cos_sq_add_sin_sq t]
        nlinarith [norm_nonneg (Real.cos t • u₀ + Real.sin t • Ju₀)]
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (Real.cos t • u₀ + Real.sin t • Ju₀, v₀))).2‖ ≤ ρ
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz₀.2
    have hγ0 : γ 0 = z₀ := by
      change euc2ProdToEuc4 (Real.cos 0 • u₀ + Real.sin 0 • Ju₀, v₀) = z₀
      simp [u₀, v₀, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hγ_deriv : HasDerivAt γ (euc2ProdToEuc4 (Ju₀, 0)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => Real.cos t • u₀ + Real.sin t • Ju₀) Ju₀ 0 := by
        have hc := (Real.hasDerivAt_cos 0).smul_const u₀
        have hs := (Real.hasDerivAt_sin 0).smul_const Ju₀
        have hadd := HasDerivAt.add hc hs
        exact (hadd.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have h2 := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk (hasDerivAt_const (0 : ℝ) v₀))
      exact h2
    have hTγ : T ∘ γ = γ := funext fun t => hT_id (γ t) (hγ_K t).1 (hγ_K t).2
    have hTd : HasFDerivAt T (fderiv ℝ T z₀) (γ 0) := by
      rw [hγ0]; exact ((hT_cd.contDiffAt (hU.mem_nhds (hK_sub hz₀))).differentiableAt (by simp)).hasFDerivAt
    have hJu_fix : fderiv ℝ T z₀ (euc2ProdToEuc4 (Ju₀, 0)) = euc2ProdToEuc4 (Ju₀, 0) :=
      (hTd.comp_hasDerivAt 0 hγ_deriv).unique (hTγ.symm ▸ hγ_deriv)
    let s : ℝ := u_t 1 * u₀ 0 - u_t 0 * u₀ 1
    have hut_eq : u_t = s • Ju₀ := by
      have hperp : u_t 0 * u₀ 0 + u_t 1 * u₀ 1 = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm] using hwu₀
      have hu2 : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hu₀
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      ext i; fin_cases i
      · change u_t 0 = s * Ju₀ 0
        have hJ0 : Ju₀ 0 = -u₀ 1 := by simp [Ju₀]
        rw [hJ0]; dsimp only [s]
        calc u_t 0 = u_t 0 * (u₀ 0 ^ 2 + u₀ 1 ^ 2) - u₀ 0 * (u_t 0 * u₀ 0 + u_t 1 * u₀ 1) := by
              rw [hu2, hperp]; ring
          _ = (u_t 1 * u₀ 0 - u_t 0 * u₀ 1) * -u₀ 1 := by ring
      · change u_t 1 = s * Ju₀ 1
        have hJ1 : Ju₀ 1 = u₀ 0 := by simp [Ju₀]
        rw [hJ1]; dsimp only [s]
        calc u_t 1 = u_t 1 * (u₀ 0 ^ 2 + u₀ 1 ^ 2) - u₀ 1 * (u_t 0 * u₀ 0 + u_t 1 * u₀ 1) := by
              rw [hu2, hperp]; ring
          _ = (u_t 1 * u₀ 0 - u_t 0 * u₀ 1) * u₀ 0 := by ring
    have hvec : euc2ProdToEuc4 (u_t, 0) = s • euc2ProdToEuc4 (Ju₀, 0) := by
      rw [hut_eq]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3]
    rw [show (euc4ToEuc2Prod w).1 = u_t from rfl, hvec, map_smul, hJu_fix]
  have hw_split : w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, 0) + euc2ProdToEuc4 (0, (euc4ToEuc2Prod w).2) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1,
      mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1]
  conv_lhs => rw [hw_split]
  rw [map_add, hfu, hfv, ← hw_split]

/-- Radial segment estimates for a `C^∞` collar transition `T` on the tube `S_η`. -/
lemma collarBlend_radial_estimates
    {U : Set Euc4} {T : Euc4 → Euc4} {ρ η c M_1 M_2 : ℝ}
    (hU : IsOpen U) (hρ0 : 0 < ρ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    (hc_pos : 0 < c) (hc_le1 : c ≤ 1) (_hM1_ge1 : 1 ≤ M_1) (_hM2_ge1 : 1 ≤ M_2)
    (hS_sub : {z : Euc4 | |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η} ⊆ U)
    (hT_cd : ContDiffOn ℝ ∞ T U)
    (hT_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T z = z)
    (hS_rad : ∀ z : Euc4, |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η →
      c / 2 ≤ inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z))
    (hM1_le : ∀ z : Euc4, |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η →
      ‖fderiv ℝ T z‖ ≤ M_1)
    (hM2_le : ∀ z : Euc4, |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η →
      ‖fderiv ℝ (fderiv ℝ T) z‖ ≤ M_2)
    {z : Euc4} (hz_lo : 1 - η ≤ ‖(euc4ToEuc2Prod z).1‖)
    (hz_hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) (hz_v : ‖(euc4ToEuc2Prod z).2‖ ≤ ρ) :
    let r_z := ‖(euc4ToEuc2Prod z).1‖
    ‖T z - z‖ ≤ (M_1 + 1) * (1 - r_z) ∧
    ‖collarLinMap (c / 4) z - z‖ ≤ 1 - r_z ∧
    ‖T z - collarLinMap (c / 4) z‖ ≤ (M_1 + 2) * (1 - r_z) ∧
    inner ℝ (T z - collarLinMap (c / 4) z) (collarRadUnit z) ≤ -(c / 4) * (1 - r_z) ∧
    ‖fderiv ℝ T z (collarRadUnit z)‖ ≤ M_1 ∧
    (∀ w : Euc4, inner ℝ w (collarRadUnit z) = 0 → ‖fderiv ℝ T z w - w‖ ≤ M_2 * (1 - r_z) * ‖w‖) := by
  dsimp only
  let r_z : ℝ := ‖(euc4ToEuc2Prod z).1‖
  have hrz_pos : 0 < r_z := by dsimp [r_z]; linarith
  have hrz_le1 : r_z ≤ 1 := hz_hi
  let u₀ : Euc 2 := r_z⁻¹ • (euc4ToEuc2Prod z).1
  let v₀ : Euc 2 := (euc4ToEuc2Prod z).2
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrz_pos, inv_mul_cancel₀ hrz_pos.ne']
  let zK : Euc4 := euc2ProdToEuc4 (u₀, v₀)
  have hzK_K : ‖(euc4ToEuc2Prod zK).1‖ = 1 ∧ ‖(euc4ToEuc2Prod zK).2‖ ≤ ρ :=
    ⟨by simp [zK, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀_norm], by simpa [zK, euc4ToEuc2Prod_euc2ProdToEuc4] using hz_v⟩
  have hK_sub : {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ = 1 ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ ρ} ⊆ U := fun y hy =>
    hS_sub ⟨by simp [hy.1, hη_pos.le], by linarith [hy.2]⟩
  have hzK_sub : zK - z = (1 - r_z) • collarRadUnit z := by
    apply euc4HomeoEuc2Prod.injective
    change euc4ToEuc2Prod (zK - z) = euc4ToEuc2Prod ((1 - r_z) • collarRadUnit z)
    rw [show euc4ToEuc2Prod (zK - z) = (euc4ToEuc2Prod zK - euc4ToEuc2Prod z) from by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1]),
      show euc4ToEuc2Prod ((1 - r_z) • collarRadUnit z) = (1 - r_z) • euc4ToEuc2Prod (collarRadUnit z) from by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1])]
    dsimp only [zK, collarRadUnit, u₀, v₀]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    apply Prod.ext
    · change r_z⁻¹ • (euc4ToEuc2Prod z).1 - (euc4ToEuc2Prod z).1 = (1 - r_z) • (r_z⁻¹ • (euc4ToEuc2Prod z).1)
      rw [smul_smul, sub_mul, one_mul, mul_inv_cancel₀ hrz_pos.ne', sub_smul, one_smul]
    · simp
  have hseg_S : ∀ t ∈ Set.Icc r_z 1,
      |‖(euc4ToEuc2Prod (euc2ProdToEuc4 (t • u₀, v₀))).1‖ - 1| ≤ η ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (t • u₀, v₀))).2‖ ≤ ρ + η := fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le hrz_pos ht.1
    refine ⟨?_, ?_⟩
    · simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu₀_norm, mul_one]
      exact abs_le.mpr ⟨by linarith [hz_lo, ht.1], by linarith [ht.2]⟩
    · simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hz_v]
  have hseg_eq : ∀ t : ℝ, euc2ProdToEuc4 (t • u₀, v₀) = z + (t - r_z) • collarRadUnit z := fun t => by
    apply euc4HomeoEuc2Prod.injective
    change euc4ToEuc2Prod (euc2ProdToEuc4 (t • u₀, v₀)) = euc4ToEuc2Prod (z + (t - r_z) • collarRadUnit z)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,
      show euc4ToEuc2Prod (z + (t - r_z) • collarRadUnit z) =
        euc4ToEuc2Prod z + (t - r_z) • euc4ToEuc2Prod (collarRadUnit z) from by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1])]
    dsimp only [collarRadUnit, u₀, v₀]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    apply Prod.ext
    · change t • (r_z⁻¹ • (euc4ToEuc2Prod z).1) = (euc4ToEuc2Prod z).1 + (t - r_z) • (r_z⁻¹ • (euc4ToEuc2Prod z).1)
      rw [smul_smul, smul_smul, sub_mul, mul_inv_cancel₀ hrz_pos.ne', sub_smul, one_smul, add_sub_cancel]
    · simp
  have hseg_er : ∀ t ∈ Set.Icc r_z 1, collarRadUnit (euc2ProdToEuc4 (t • u₀, v₀)) = collarRadUnit z := fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le hrz_pos ht.1
    dsimp only [collarRadUnit]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      hu₀_norm, mul_one, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
  have her_z_norm : ‖collarRadUnit z‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp hrz_pos.ne')
  let q : ℝ → Euc4 := fun t => z + (t - r_z) • collarRadUnit z
  have hqd : ∀ t : ℝ, HasDerivAt q (collarRadUnit z) t := fun t => by
    simpa [q] using (((hasDerivAt_id t).sub_const r_z).smul_const (collarRadUnit z)).const_add z
  have hq1 : q 1 = zK := by dsimp only [q]; rw [← hseg_eq 1, one_smul]
  have hqr : q r_z = z := by simp [q]
  have hTzK_dist : ‖T zK - T z‖ ≤ M_1 * (1 - r_z) := by
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := T ∘ q) (f' := fun t => fderiv ℝ T (q t) (collarRadUnit z)) (s := Set.Icc r_z 1)
      (fun t ht => by
        have hmem : q t ∈ U := hS_sub (by dsimp only [q]; rw [← hseg_eq t]; exact hseg_S t ht)
        exact (((hT_cd.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hqd t)).hasDerivWithinAt)
      (fun t ht => by
        have hmem := hseg_S t ht; rw [hseg_eq t] at hmem
        calc ‖fderiv ℝ T (q t) (collarRadUnit z)‖ ≤ ‖fderiv ℝ T (q t)‖ * ‖collarRadUnit z‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_1 * 1 := by rw [her_z_norm]; linarith [hM1_le (q t) hmem.1 hmem.2]
          _ = M_1 := mul_one M_1)
      (convex_Icc r_z 1) (left_mem_Icc.mpr hrz_le1) (right_mem_Icc.mpr hrz_le1)
    simpa [hq1, hqr, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrz_le1)] using h1
  have hTz_sub : ‖T z - z‖ ≤ (M_1 + 1) * (1 - r_z) := by
    have hsplit : T z - z = (zK - z) - (T zK - T z) := by rw [hT_id zK hzK_K.1 hzK_K.2]; abel
    rw [hsplit]
    have hzK_n : ‖zK - z‖ = 1 - r_z := by
      rw [hzK_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrz_le1), her_z_norm, mul_one]
    calc ‖(zK - z) - (T zK - T z)‖ ≤ ‖zK - z‖ + ‖T zK - T z‖ := norm_sub_le _ _
      _ ≤ (1 - r_z) + M_1 * (1 - r_z) := by linarith
      _ = (M_1 + 1) * (1 - r_z) := by ring
  have hLz_sub_eq : collarLinMap (c / 4) z - z = ((1 - c / 4) * (1 - r_z)) • collarRadUnit z := by
    apply euc4HomeoEuc2Prod.injective
    change euc4ToEuc2Prod (collarLinMap (c / 4) z - z) =
      euc4ToEuc2Prod (((1 - c / 4) * (1 - r_z)) • collarRadUnit z)
    rw [show euc4ToEuc2Prod (collarLinMap (c / 4) z - z) =
        euc4ToEuc2Prod (collarLinMap (c / 4) z) - euc4ToEuc2Prod z from by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1]),
      show euc4ToEuc2Prod (((1 - c / 4) * (1 - r_z)) • collarRadUnit z) =
        ((1 - c / 4) * (1 - r_z)) • euc4ToEuc2Prod (collarRadUnit z) from by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1])]
    dsimp only [collarLinMap, collarRadUnit]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    apply Prod.ext
    · change ((1 - c / 4 * (1 - r_z)) * r_z⁻¹) • (euc4ToEuc2Prod z).1 - (euc4ToEuc2Prod z).1 =
        ((1 - c / 4) * (1 - r_z)) • (r_z⁻¹ • (euc4ToEuc2Prod z).1)
      rw [show ((1 - c / 4 * (1 - r_z)) * r_z⁻¹) • (euc4ToEuc2Prod z).1 - (euc4ToEuc2Prod z).1 =
          ((1 - c / 4 * (1 - r_z)) * r_z⁻¹ - 1) • (euc4ToEuc2Prod z).1 by rw [sub_smul, one_smul],
        smul_smul]
      congr 1; field_simp [hrz_pos.ne']; ring
    · simp
  have hLz_sub : ‖collarLinMap (c / 4) z - z‖ ≤ 1 - r_z := by
    rw [hLz_sub_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hrz_le1)), her_z_norm, mul_one]
    nlinarith
  have hTL_sub : ‖T z - collarLinMap (c / 4) z‖ ≤ (M_1 + 2) * (1 - r_z) := by
    rw [show T z - collarLinMap (c / 4) z = (T z - z) - (collarLinMap (c / 4) z - z) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hTL_rad : inner ℝ (T z - collarLinMap (c / 4) z) (collarRadUnit z) ≤ -(c / 4) * (1 - r_z) := by
    have hLzK_eq : zK - collarLinMap (c / 4) z = ((c / 4) * (1 - r_z)) • collarRadUnit z := by
      rw [show zK - collarLinMap (c / 4) z = (zK - z) - (collarLinMap (c / 4) z - z) by abel,
        hzK_sub, hLz_sub_eq, ← sub_smul]; congr 1; ring
    have hinner_LzK : inner ℝ (zK - collarLinMap (c / 4) z) (collarRadUnit z) = (c / 4) * (1 - r_z) := by
      rw [hLzK_eq, inner_smul_left, real_inner_self_eq_norm_sq, her_z_norm]; simp
    have hinner_TzK : (c / 2) * (1 - r_z) ≤ inner ℝ (T zK - T z) (collarRadUnit z) := by
      rcases eq_or_lt_of_le hrz_le1 with hEq1 | hlt1
      · have hzEq : zK = z := by
          have := hzK_sub; rw [hEq1, sub_self, zero_smul] at this; exact sub_eq_zero.mp this
        rw [hzEq, hEq1]; simp
      · let f : ℝ → ℝ := fun t => inner ℝ (T (q t)) (collarRadUnit z)
        have hfd : ∀ t ∈ Set.Icc r_z 1, HasDerivAt f (inner ℝ (fderiv ℝ T (q t) (collarRadUnit z)) (collarRadUnit z)) t :=
          fun t ht => by
            have hmem : q t ∈ U := hS_sub (by dsimp only [q]; rw [← hseg_eq t]; exact hseg_S t ht)
            have hTq := ((hT_cd.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hqd t)
            have hfEq : (fun s => innerSL ℝ (collarRadUnit z) (T (q s))) = f :=
              funext fun s => by simp [f, innerSL_apply_apply, real_inner_comm]
            have hcomp := (innerSL ℝ (collarRadUnit z)).hasFDerivAt.comp_hasDerivAt t hTq
            rw [show ((innerSL ℝ (collarRadUnit z)) ∘ (T ∘ q)) = f from hfEq] at hcomp
            exact hcomp.congr_deriv (by simp [innerSL_apply_apply]; exact real_inner_comm _ _)
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hlt1
          (fun t ht => (hfd t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hfd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
        have hξ_mem := hseg_S ξ ⟨hξ.1.le, hξ.2.le⟩; rw [hseg_eq ξ] at hξ_mem
        have hξ_er := hseg_er ξ ⟨hξ.1.le, hξ.2.le⟩; rw [hseg_eq ξ] at hξ_er
        rw [(hfd ξ ⟨hξ.1.le, hξ.2.le⟩).deriv] at hslope
        have hge : c / 2 ≤ inner ℝ (fderiv ℝ T (q ξ) (collarRadUnit z)) (collarRadUnit z) := by
          have h := hS_rad (q ξ) hξ_mem.1 hξ_mem.2; rwa [hξ_er] at h
        have hmul : inner ℝ (fderiv ℝ T (q ξ) (collarRadUnit z)) (collarRadUnit z) * (1 - r_z) = f 1 - f r_z :=
          (eq_div_iff (by linarith)).mp hslope
        have hf1 : f 1 = inner ℝ (T zK) (collarRadUnit z) := by dsimp [f]; rw [hq1]
        have hfr : f r_z = inner ℝ (T z) (collarRadUnit z) := by dsimp [f]; rw [hqr]
        rw [hf1, hfr, ← inner_sub_left] at hmul; nlinarith
    have hsplit : inner ℝ (T z - collarLinMap (c / 4) z) (collarRadUnit z) =
        inner ℝ (zK - collarLinMap (c / 4) z) (collarRadUnit z) - inner ℝ (T zK - T z) (collarRadUnit z) := by
      rw [hT_id zK hzK_K.1 hzK_K.2, ← inner_sub_left]; congr 1; abel
    rw [hsplit, hinner_LzK]; linarith
  have hfd_er_bd : ‖fderiv ℝ T z (collarRadUnit z)‖ ≤ M_1 := by
    calc ‖fderiv ℝ T z (collarRadUnit z)‖ ≤ ‖fderiv ℝ T z‖ * ‖collarRadUnit z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_1 * 1 := by rw [her_z_norm]; linarith [hM1_le z (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)]
      _ = M_1 := mul_one M_1
  have hfd_tang_bd : ∀ w : Euc4, inner ℝ w (collarRadUnit z) = 0 → ‖fderiv ℝ T z w - w‖ ≤ M_2 * (1 - r_z) * ‖w‖ := by
    intro w hw
    have hK_er : collarRadUnit zK = collarRadUnit z := by simpa [zK] using hseg_er 1 (right_mem_Icc.mpr hrz_le1)
    have hfix : fderiv ℝ T zK w = w :=
      fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hU hρ0 hK_sub hT_cd hT_id hzK_K (hK_er.symm ▸ hw)
    have hfd1_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ T) U := hT_cd.fderiv_of_isOpen hU (by simp)
    have hdiff_op : ‖fderiv ℝ T zK - fderiv ℝ T z‖ ≤ M_2 * (1 - r_z) := by
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := (fderiv ℝ T) ∘ q) (f' := fun t => fderiv ℝ (fderiv ℝ T) (q t) (collarRadUnit z)) (s := Set.Icc r_z 1)
        (fun t ht => by
          have hmem : q t ∈ U := hS_sub (by dsimp only [q]; rw [← hseg_eq t]; exact hseg_S t ht)
          exact (((hfd1_cd.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hqd t)).hasDerivWithinAt)
        (fun t ht => by
          have hmem := hseg_S t ht; rw [hseg_eq t] at hmem
          calc ‖fderiv ℝ (fderiv ℝ T) (q t) (collarRadUnit z)‖
              ≤ ‖fderiv ℝ (fderiv ℝ T) (q t)‖ * ‖collarRadUnit z‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M_2 * 1 := by rw [her_z_norm]; linarith [hM2_le (q t) hmem.1 hmem.2]
            _ = M_2 := mul_one M_2)
        (convex_Icc r_z 1) (left_mem_Icc.mpr hrz_le1) (right_mem_Icc.mpr hrz_le1)
      simpa [hq1, hqr, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrz_le1)] using h1
    calc ‖fderiv ℝ T z w - w‖ = ‖(fderiv ℝ T zK - fderiv ℝ T z) w‖ := by
          rw [sub_apply, hfix, norm_sub_rev]
      _ ≤ ‖fderiv ℝ T zK - fderiv ℝ T z‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_2 * (1 - r_z) * ‖w‖ := mul_le_mul_of_nonneg_right hdiff_op (norm_nonneg w)
  exact ⟨hTz_sub, hLz_sub, hTL_sub, hTL_rad, hfd_er_bd, hfd_tang_bd⟩

set_option maxHeartbeats 400000 in
/-- Exact `fderiv` radial and tangential estimates for `collarBlendMap (c/4) δ T` on `A2`. -/
lemma collarBlend_fderiv_estimates
    {U : Set Euc4} {T : Euc4 → Euc4} {ρ η c δ M_st M_1 M_2 : ℝ}
    (hU : IsOpen U) (hρ0 : 0 < ρ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    (hc_pos : 0 < c) (hc_le1 : c ≤ 1) (hδ_pos : 0 < δ) (hδ_le8 : δ ≤ 1 / 8) (hδ_leη : 8 * δ ≤ η)
    (hMst_ge1 : 1 ≤ M_st) (hMst_bound : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st)
    (hM1_ge1 : 1 ≤ M_1) (hM2_ge1 : 1 ≤ M_2)
    (hS_sub : {z : Euc4 | |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η} ⊆ U)
    (hT_cd : ContDiffOn ℝ ∞ T U)
    (hT_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T z = z)
    (hS_rad : ∀ z : Euc4, |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η →
      c / 2 ≤ inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z))
    (hM1_le : ∀ z : Euc4, |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η →
      ‖fderiv ℝ T z‖ ≤ M_1)
    (hM2_le : ∀ z : Euc4, |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η →
      ‖fderiv ℝ (fderiv ℝ T) z‖ ≤ M_2)
    {z : Euc4} (hz_lo : 1 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖)
    (hz_hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) (hz_v : ‖(euc4ToEuc2Prod z).2‖ ≤ ρ) :
    let C_1 : ℝ := (2 * M_st + 2) * (M_1 + 4)
    let K_lip : ℝ := 8 * M_2 + 16 * M_1 + 48
    c / 4 ≤ inner ℝ (fderiv ℝ (collarBlendMap (c / 4) δ T) z (collarRadUnit z)) (collarRadUnit z) ∧
    ‖fderiv ℝ (collarBlendMap (c / 4) δ T) z (collarRadUnit z)‖ ≤ C_1 ∧
    (∀ w : Euc4, inner ℝ w (collarRadUnit z) = 0 →
      ‖fderiv ℝ (collarBlendMap (c / 4) δ T) z w - w‖ ≤ K_lip * δ * ‖w‖) := by
  dsimp only
  let Λ : ℝ := c / 4
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; linarith
  have hrz_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp hrz_pos.ne'
  have her_z_norm : ‖collarRadUnit z‖ = 1 := norm_collarRadUnit hu_ne
  have hzU : z ∈ U := hS_sub ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  have hnormu_fd : HasFDerivAt (fun y : Euc4 => ‖(euc4ToEuc2Prod y).1‖) (innerSL ℝ (collarRadUnit z)) z := by
    have hsq_fd : HasFDerivAt (fun u : Euc 2 => ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).1 := by
      have h := (hasFDerivAt_id (euc4ToEuc2Prod z).1).inner ℝ (hasFDerivAt_id (euc4ToEuc2Prod z).1)
      simp only [id_eq] at h
      have hEqf : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => inner ℝ u u := funext fun u => (real_inner_self_eq_norm_sq u).symm
      rw [hEqf]
      have hEqL : fderivInnerCLM ℝ ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).1) ∘SL
          ((ContinuousLinearMap.id ℝ (Euc 2)).prod (ContinuousLinearMap.id ℝ (Euc 2))) =
          (2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1 := by
        ext w
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
          innerSL_apply_apply, smul_eq_mul]
        rw [real_inner_comm w (euc4ToEuc2Prod z).1]; ring
      rwa [hEqL] at h
    have hsqrt_fd : HasDerivAt Real.sqrt (1 / (2 * ‖(euc4ToEuc2Prod z).1‖)) (‖(euc4ToEuc2Prod z).1‖ ^ 2) := by
      have h := Real.hasDerivAt_sqrt (pow_ne_zero 2 hrz_pos.ne')
      rwa [Real.sqrt_sq hrz_pos.le] at h
    have h1 : HasFDerivAt (fun u : Euc 2 => ‖u‖)
        (innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)) (euc4ToEuc2Prod z).1 := by
      have h := hsqrt_fd.comp_hasFDerivAt (euc4ToEuc2Prod z).1 hsq_fd
      have hEqf : Real.sqrt ∘ (fun u : Euc 2 => ‖u‖ ^ 2) = fun u : Euc 2 => ‖u‖ :=
        funext fun u => Real.sqrt_sq (norm_nonneg u)
      rw [hEqf] at h
      have hEqL : (1 / (2 * ‖(euc4ToEuc2Prod z).1‖)) • ((2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1) =
          innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) := by
        ext w
        simp only [smul_apply, innerSL_apply_apply, inner_smul_left,
          RCLike.conj_to_real, smul_eq_mul]
        field_simp [hrz_pos.ne']
      rwa [hEqL] at h
    have hcomp := h1.comp z euc4FstCLM.hasFDerivAt
    have hEqCLM : (innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)).comp euc4FstCLM =
        innerSL ℝ (collarRadUnit z) := by
      ext w
      change inner ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod w).1 =
        inner ℝ (collarRadUnit z) w
      rw [real_inner_comm (euc4ToEuc2Prod w).1 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1),
        real_inner_comm w (collarRadUnit z)]
      exact (inner_collarRadUnit z w).symm
    rwa [hEqCLM] at hcomp
  let t_z : ℝ := 2 * ((1 - ‖(euc4ToEuc2Prod z).1‖) / δ) - 1 / 2
  let dφ_val : ℝ := -(2 / δ) * deriv Real.smoothTransition t_z
  have hdφ_nonpos : dφ_val ≤ 0 := by
    dsimp only [dφ_val]
    nlinarith [Real.smoothTransition.monotone.deriv_nonneg (x := t_z), show 0 < 2 / δ by positivity]
  have hdφ_abs : |dφ_val| ≤ (2 * M_st) / δ := by
    dsimp only [dφ_val]
    rw [abs_mul, abs_neg, abs_of_pos (show 0 < 2 / δ by positivity)]
    have : (2 / δ) * |deriv Real.smoothTransition t_z| ≤ (2 / δ) * M_st :=
      mul_le_mul_of_nonneg_left (hMst_bound t_z) (by positivity)
    linarith [show (2 / δ) * M_st = 2 * M_st / δ by ring]
  have hφ_fd : HasFDerivAt (collarCut δ) (dφ_val • innerSL ℝ (collarRadUnit z)) z := by
    have hu1 : HasFDerivAt (fun y : Euc4 => 2 * ((1 - ‖(euc4ToEuc2Prod y).1‖) / δ) - 1 / 2)
        ((-(2 / δ)) • innerSL ℝ (collarRadUnit z)) z := by
      have h1 : HasFDerivAt (fun y : Euc4 => 1 - ‖(euc4ToEuc2Prod y).1‖) (-(innerSL ℝ (collarRadUnit z))) z :=
        hnormu_fd.const_sub (1 : ℝ)
      have h2 : HasFDerivAt (fun y : Euc4 => (2 / δ) * (1 - ‖(euc4ToEuc2Prod y).1‖) - 1 / 2)
          ((-(2 / δ)) • innerSL ℝ (collarRadUnit z)) z := by
        have h := (h1.const_mul (2 / δ)).sub_const (1 / 2 : ℝ)
        have hCLM : (2 / δ) • (-(innerSL ℝ (collarRadUnit z))) = (-(2 / δ)) • innerSL ℝ (collarRadUnit z) := by
          ext w; simp [smul_eq_mul]
        rwa [hCLM] at h
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by ring)
    have hst := (Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) t_z).hasDerivAt
    have hcomp := hst.comp_hasFDerivAt z hu1
    have hEq : deriv Real.smoothTransition t_z • ((-(2 / δ)) • innerSL ℝ (collarRadUnit z)) =
        dφ_val • innerSL ℝ (collarRadUnit z) := by ext w; simp [dφ_val]; ring
    rwa [hEq] at hcomp
  let gsc : Euc4 → ℝ := fun y => (1 - Λ * (1 - ‖(euc4ToEuc2Prod y).1‖)) * ‖(euc4ToEuc2Prod y).1‖⁻¹
  have hgsc_fd : ∃ a : ℝ, HasFDerivAt gsc (a • innerSL ℝ (collarRadUnit z)) z := by
    have h1 := (hasFDerivAt_const (1 : ℝ) z).sub (((hasFDerivAt_const (1 : ℝ) z).sub hnormu_fd).const_mul Λ)
    have hinv : HasFDerivAt (fun y : Euc4 => ‖(euc4ToEuc2Prod y).1‖⁻¹)
        ((-(‖(euc4ToEuc2Prod z).1‖ ^ 2)⁻¹) • innerSL ℝ (collarRadUnit z)) z :=
      (hasDerivAt_inv hrz_pos.ne').comp_hasFDerivAt z hnormu_fd
    have h3 := h1.mul hinv
    refine ⟨Λ * ‖(euc4ToEuc2Prod z).1‖⁻¹ - (1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖)) * (‖(euc4ToEuc2Prod z).1‖ ^ 2)⁻¹, ?_⟩
    convert h3 using 1; ext x; simp [smul_eq_mul]; ring
  obtain ⟨a_sc, ha_sc⟩ := hgsc_fd
  have hL_fd : HasFDerivAt (collarLinMap Λ)
      (euc2ProdToEuc4CLM.comp ((gsc z • euc4FstCLM + (a_sc • innerSL ℝ (collarRadUnit z)).smulRight (euc4FstCLM z)).prod
        euc4SndCLM)) z := by
    have hfull := euc2ProdToEuc4CLM.hasFDerivAt.comp z ((ha_sc.smul euc4FstCLM.hasFDerivAt).prodMk euc4SndCLM.hasFDerivAt)
    exact hfull
  have hL_er : fderiv ℝ (collarLinMap Λ) z (collarRadUnit z) = Λ • collarRadUnit z := by
    let γ : ℝ → Euc4 := fun s => z + s • collarRadUnit z
    have hγ0 : γ 0 = z := by simp [γ]
    have hγd : HasDerivAt γ (collarRadUnit z) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (collarRadUnit z)).const_add z
    have hLγ_ev : (collarLinMap Λ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (fun s => collarLinMap Λ z + (Λ * s) • collarRadUnit z) := by
      have hopen : IsOpen {s : ℝ | 0 < ‖(euc4ToEuc2Prod z).1‖ + s} :=
        isOpen_lt continuous_const (continuous_const.add continuous_id)
      refine Filter.eventually_of_mem (hopen.mem_nhds (by simpa using hrz_pos)) fun s hs => ?_
      apply euc4HomeoEuc2Prod.injective
      change euc4ToEuc2Prod (collarLinMap Λ (γ s)) = euc4ToEuc2Prod (collarLinMap Λ z + (Λ * s) • collarRadUnit z)
      have hγ_pair : euc4ToEuc2Prod (γ s) =
          (((‖(euc4ToEuc2Prod z).1‖ + s) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := by
        rw [show euc4ToEuc2Prod (γ s) = euc4ToEuc2Prod z + s • euc4ToEuc2Prod (collarRadUnit z) from by
          apply Prod.ext <;> (ext i; fin_cases i <;> simp [γ, euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1])]
        dsimp only [collarRadUnit]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        apply Prod.ext
        · change (euc4ToEuc2Prod z).1 + s • (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) = _
          rw [smul_smul, add_mul, mul_inv_cancel₀ hrz_pos.ne', add_smul, one_smul]
        · simp
      have hnorm_s : ‖(euc4ToEuc2Prod (γ s)).1‖ = ‖(euc4ToEuc2Prod z).1‖ + s := by
        rw [hγ_pair, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hs (inv_pos.mpr hrz_pos)),
          mul_assoc, inv_mul_cancel₀ hrz_pos.ne', mul_one]
      rw [show euc4ToEuc2Prod (collarLinMap Λ z + (Λ * s) • collarRadUnit z) =
          euc4ToEuc2Prod (collarLinMap Λ z) + (Λ * s) • euc4ToEuc2Prod (collarRadUnit z) from by
          apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1])]
      dsimp only [collarLinMap, collarRadUnit]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_s, hγ_pair]
      apply Prod.ext
      · change ((1 - Λ * (1 - (‖(euc4ToEuc2Prod z).1‖ + s))) * (‖(euc4ToEuc2Prod z).1‖ + s)⁻¹) •
            (((‖(euc4ToEuc2Prod z).1‖ + s) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1) =
          ((1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖)) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1 +
            (Λ * s) • (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
        rw [smul_smul, smul_smul, ← add_smul]; congr 1
        have hs_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ + s := hs
        field_simp [hs_pos.ne', hrz_pos.ne']; ring
      · simp
    have hd1 : HasDerivAt (collarLinMap Λ ∘ γ) (fderiv ℝ (collarLinMap Λ) z (collarRadUnit z)) 0 := by
      have hfd : HasFDerivAt (collarLinMap Λ) (fderiv ℝ (collarLinMap Λ) z) (γ 0) := by
        rw [hγ0]; exact hL_fd.differentiableAt.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγd
    have hd2 : HasDerivAt (fun s : ℝ => collarLinMap Λ z + (Λ * s) • collarRadUnit z) (Λ • collarRadUnit z) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul Λ).smul_const (collarRadUnit z)).const_add (collarLinMap Λ z)
    exact hd1.unique (hd2.congr_of_eventuallyEq hLγ_ev)
  have hL_tang : ∀ w : Euc4, inner ℝ w (collarRadUnit z) = 0 →
      fderiv ℝ (collarLinMap Λ) z w = euc2ProdToEuc4 (gsc z • (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2) := by
    intro w hw
    rw [hL_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [show inner ℝ (collarRadUnit z) w = 0 by rw [real_inner_comm]; exact hw, smul_zero, zero_smul, add_zero]
    rfl
  have hT_diff : DifferentiableAt ℝ T z := (hT_cd.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hTb_fd_eq : fderiv ℝ (collarBlendMap Λ δ T) z =
      collarCut δ z • fderiv ℝ T z + (1 - collarCut δ z) • fderiv ℝ (collarLinMap Λ) z +
        (dφ_val • innerSL ℝ (collarRadUnit z)).smulRight (T z - collarLinMap Λ z) := by
    have h1 := hφ_fd.smul hT_diff.hasFDerivAt
    have h2 := (hφ_fd.const_sub (1 : ℝ)).smul hL_fd.differentiableAt.hasFDerivAt
    have h3 : HasFDerivAt (collarBlendMap Λ δ T) _ z := h1.add h2
    rw [h3.fderiv]; ext w; simp [smul_sub]; abel
  obtain ⟨_, _, hTL_sub, hTL_rad, hfd_er_bd, hfd_tang_bd⟩ :=
    collarBlend_radial_estimates hU hρ0 hη_pos hη_le hc_pos hc_le1 hM1_ge1 hM2_ge1 hS_sub hT_cd hT_id
      hS_rad hM1_le hM2_le (by linarith) hz_hi hz_v
  have hφ0 : 0 ≤ collarCut δ z := Real.smoothTransition.nonneg _
  have hφ1 : collarCut δ z ≤ 1 := Real.smoothTransition.le_one _
  have hT_rad_ge : c / 2 ≤ inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z) :=
    hS_rad z (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [hTb_fd_eq]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, her_z_norm, one_pow, hL_er, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hterm3 : 0 ≤ dφ_val * inner ℝ (T z - collarLinMap Λ z) (collarRadUnit z) :=
      mul_nonneg_of_nonpos_of_nonpos hdφ_nonpos (by dsimp [Λ]; nlinarith)
    have hmul : (dφ_val • (1 : ℝ)) = dφ_val := by simp
    rw [hmul]; dsimp only [Λ]; nlinarith
  · rw [hTb_fd_eq]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, her_z_norm, one_pow, hL_er]
    have h1 : ‖collarCut δ z • fderiv ℝ T z (collarRadUnit z)‖ ≤ M_1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hφ0]; nlinarith [norm_nonneg (fderiv ℝ T z (collarRadUnit z))]
    have h2 : ‖(1 - collarCut δ z) • (Λ • collarRadUnit z)‖ ≤ 1 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        abs_of_pos hΛ_pos, her_z_norm, mul_one]; dsimp [Λ]; nlinarith
    have h3 : ‖(dφ_val • (1 : ℝ)) • (T z - collarLinMap Λ z)‖ ≤ 2 * M_st * (M_1 + 2) := by
      simp only [smul_eq_mul, mul_one]
      by_cases hbig : 1 - ‖(euc4ToEuc2Prod z).1‖ > δ
      · have ht1 : 1 < t_z := by
          dsimp only [t_z]
          have : 1 < (1 - ‖(euc4ToEuc2Prod z).1‖) / δ := (one_lt_div hδ_pos).mpr hbig
          linarith
        have hd0 : deriv Real.smoothTransition t_z = 0 := by
          have hev : Real.smoothTransition =ᶠ[𝓝 t_z] fun _ : ℝ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s hs => Real.smoothTransition.one_of_one_le hs.le
          rw [hev.deriv_eq, deriv_const]
        simp only [dφ_val, hd0, mul_zero, zero_smul, norm_zero]; positivity
      · push Not at hbig
        rw [norm_smul, Real.norm_eq_abs]
        have hTL_δ : ‖T z - collarLinMap Λ z‖ ≤ (M_1 + 2) * δ := by dsimp [Λ]; nlinarith
        calc |dφ_val| * ‖T z - collarLinMap Λ z‖ ≤ (2 * M_st / δ) * ((M_1 + 2) * δ) :=
              mul_le_mul hdφ_abs hTL_δ (norm_nonneg _) (by positivity)
          _ = 2 * M_st * (M_1 + 2) := by field_simp [hδ_pos.ne']
    have htri := (norm_add_le (collarCut δ z • fderiv ℝ T z (collarRadUnit z) +
        (1 - collarCut δ z) • (Λ • collarRadUnit z)) ((dφ_val • (1 : ℝ)) • (T z - collarLinMap Λ z))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    nlinarith
  · intro w hw
    rw [hTb_fd_eq]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [show inner ℝ (collarRadUnit z) w = 0 by rw [real_inner_comm]; exact hw, smul_zero, zero_smul, add_zero]
    have hsplit : collarCut δ z • fderiv ℝ T z w + (1 - collarCut δ z) • fderiv ℝ (collarLinMap Λ) z w - w =
        collarCut δ z • (fderiv ℝ T z w - w) + (1 - collarCut δ z) • (fderiv ℝ (collarLinMap Λ) z w - w) := by
      rw [smul_sub, smul_sub]; module
    rw [hsplit]
    have h1 : ‖fderiv ℝ T z w - w‖ ≤ 2 * M_2 * δ * ‖w‖ := by
      have h0 := hfd_tang_bd w hw
      have hle : 1 - ‖(euc4ToEuc2Prod z).1‖ ≤ 2 * δ := by linarith only [hz_lo]
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg w)) (show 0 ≤ M_2 by linarith only [hM2_ge1])
      linarith only [h0, hmul]
    have h2 : ‖fderiv ℝ (collarLinMap Λ) z w - w‖ ≤ 8 * δ * ‖w‖ := by
      rw [hL_tang w hw]
      have hsc_sub : gsc z - 1 = (1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹ := by
        dsimp only [gsc]; field_simp [hrz_pos.ne']; ring
      have hvec_sub : euc2ProdToEuc4 (gsc z • (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2) - w =
          euc2ProdToEuc4 (((1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod w).1, 0) := by
        ext i; fin_cases i
        · change gsc z * w 0 - w 0 = ((1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) * w 0
          rw [← sub_one_mul, hsc_sub]
        · change gsc z * w 1 - w 1 = ((1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) * w 1
          rw [← sub_one_mul, hsc_sub]
        · change w 2 - w 2 = 0; ring
        · change w 3 - w 3 = 0; ring
      rw [hvec_sub]
      have hcoef_le : |(1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹| ≤ 8 * δ := by
        have h1mΛ : 0 < 1 - Λ := by dsimp only [Λ]; linarith only [hc_le1]
        have h1mr : 0 ≤ 1 - ‖(euc4ToEuc2Prod z).1‖ := by linarith only [hz_hi]
        have hnn : 0 ≤ (1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹ :=
          mul_nonneg (mul_nonneg h1mΛ.le h1mr) (inv_nonneg.mpr hrz_pos.le)
        rw [abs_of_nonneg hnn]
        have hinv_le : ‖(euc4ToEuc2Prod z).1‖⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hrz_pos (by norm_num)]; linarith only [hz_lo, hδ_le8]
        have h1mΛ_le : 1 - Λ ≤ 1 := by dsimp only [Λ]; linarith only [hc_pos]
        have h1mr_le : 1 - ‖(euc4ToEuc2Prod z).1‖ ≤ 2 * δ := by linarith only [hz_lo]
        have hprod1 : (1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) ≤ 2 * δ := by
          nlinarith only [h1mΛ, h1mΛ_le, h1mr, h1mr_le]
        have hmul := mul_le_mul hprod1 hinv_le (inv_nonneg.mpr hrz_pos.le) (by linarith only [hδ_pos])
        linarith only [hmul, hδ_pos]
      have hnorm_euc : ‖euc2ProdToEuc4 (((1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) •
          (euc4ToEuc2Prod w).1, 0)‖ ≤ |(1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹| * ‖w‖ := by
        have hsq : ‖euc2ProdToEuc4 (((1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) •
            (euc4ToEuc2Prod w).1, 0)‖ ^ 2 ≤
            (|(1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹| * ‖w‖) ^ 2 := by
          rw [mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
            mkEuc2_apply_0, mkEuc2_apply_1, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
            Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0), add_zero]
          nlinarith only [sq_nonneg ((1 - Λ) * (1 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹),
            sq_nonneg (w 2), sq_nonneg (w 3)]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp hsq
      exact hnorm_euc.trans (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg w))
    calc ‖collarCut δ z • (fderiv ℝ T z w - w) + (1 - collarCut δ z) • (fderiv ℝ (collarLinMap Λ) z w - w)‖
        ≤ ‖collarCut δ z • (fderiv ℝ T z w - w)‖ + ‖(1 - collarCut δ z) • (fderiv ℝ (collarLinMap Λ) z w - w)‖ :=
          norm_add_le _ _
      _ = collarCut δ z * ‖fderiv ℝ T z w - w‖ + (1 - collarCut δ z) * ‖fderiv ℝ (collarLinMap Λ) z w - w‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hφ0,
            abs_of_nonneg (by linarith only [hφ1])]
      _ ≤ collarCut δ z * (2 * M_2 * δ * ‖w‖) + (1 - collarCut δ z) * (8 * δ * ‖w‖) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hφ0) (mul_le_mul_of_nonneg_left h2 (by linarith only [hφ1]))
      _ ≤ (8 * M_2 + 16 * M_1 + 48) * δ * ‖w‖ := by
          have ht1 : collarCut δ z * (2 * M_2 * δ * ‖w‖) ≤ 2 * M_2 * δ * ‖w‖ :=
            mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by linarith only [hM2_ge1]) hδ_pos.le) (norm_nonneg w)) hφ1
          have ht2 : (1 - collarCut δ z) * (8 * δ * ‖w‖) ≤ 8 * δ * ‖w‖ :=
            mul_le_of_le_one_left (mul_nonneg (by linarith only [hδ_pos]) (norm_nonneg w)) (by linarith only [hφ0])
          have hM12 : 0 ≤ (6 * M_2 + 16 * M_1 + 40) * δ * ‖w‖ :=
            mul_nonneg (mul_nonneg (by linarith only [hM1_ge1, hM2_ge1]) hδ_pos.le) (norm_nonneg w)
          linarith only [ht1, ht2, hM12]

set_option maxHeartbeats 400000 in
private lemma collarBlend_injOn
    {T : Euc4 → Euc4} {ρ c δ C_1 K_lip M_1 : ℝ}
    (hδ_pos : 0 < δ) (hδ_le8 : δ ≤ 1 / 8) (hc_pos : 0 < c) (hc_le1 : c ≤ 1)
    (hC1_pos : 0 < C_1) (hKlip_pos : 0 < K_lip) (hM1_ge1 : 1 ≤ M_1)
    (hδ_CK : 512 * (C_1 + 4) ^ 2 * K_lip * δ ≤ c)
    (hδ_K : 64 * (C_1 + 4) * K_lip * δ ≤ 1)
    (hδ_M1sq : 64 * (M_1 + 2) ^ 2 * δ ≤ c)
    {W₀ : Set Euc4} (hW₀_open : IsOpen W₀)
    (hA2_sub_W₀ : {z : Euc4 | 1 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ W₀)
    (hTb_cd : ContDiffOn ℝ ∞ (collarBlendMap (c / 4) δ T) W₀)
    (hTb_deriv_est : ∀ z ∈ {z : Euc4 | 1 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ},
      c / 4 ≤ inner ℝ (fderiv ℝ (collarBlendMap (c / 4) δ T) z (collarRadUnit z)) (collarRadUnit z) ∧
      ‖fderiv ℝ (collarBlendMap (c / 4) δ T) z (collarRadUnit z)‖ ≤ C_1 ∧
      (∀ w : Euc4, inner ℝ w (collarRadUnit z) = 0 →
        ‖fderiv ℝ (collarBlendMap (c / 4) δ T) z w - w‖ ≤ K_lip * δ * ‖w‖))
    (hA2_est : ∀ z ∈ {z : Euc4 | 1 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ},
      ‖T z - z‖ ≤ (M_1 + 1) * (1 - ‖(euc4ToEuc2Prod z).1‖) ∧
      ‖collarLinMap (c / 4) z - z‖ ≤ 1 - ‖(euc4ToEuc2Prod z).1‖)
    (hKlip_ge : 16 * (M_1 + 2) ≤ K_lip) :
    Set.InjOn (collarBlendMap (c / 4) δ T)
      {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
  let Λ : ℝ := c / 4
  let T_blend := collarBlendMap Λ δ T
  let A : Set Euc4 := {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  let A2 : Set Euc4 := {z : Euc4 | 1 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  have hA_sub_A2 : A ⊆ A2 := fun z ⟨h1, h2, h3⟩ => ⟨by linarith, h2, h3⟩
  intro z₁ hz₁ z₂ hz₂ hEq
  have hclose : ∀ z ∈ A, ‖T_blend z - z‖ ≤ (M_1 + 2) * δ := fun z hz => by
    obtain ⟨hTz, hLz⟩ := hA2_est z (hA_sub_A2 hz)
    have hφ0 : 0 ≤ collarCut δ z := Real.smoothTransition.nonneg _
    have hφ1 : collarCut δ z ≤ 1 := Real.smoothTransition.le_one _
    have hsplit : T_blend z - z = collarCut δ z • (T z - z) + (1 - collarCut δ z) • (collarLinMap Λ z - z) := by
      dsimp only [T_blend, collarBlendMap]; rw [smul_sub, smul_sub]; module
    rw [hsplit]
    calc ‖collarCut δ z • (T z - z) + (1 - collarCut δ z) • (collarLinMap Λ z - z)‖
        ≤ ‖collarCut δ z • (T z - z)‖ + ‖(1 - collarCut δ z) • (collarLinMap Λ z - z)‖ := norm_add_le _ _
      _ = collarCut δ z * ‖T z - z‖ + (1 - collarCut δ z) * ‖collarLinMap Λ z - z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hφ0,
            abs_of_nonneg (by linarith)]
      _ ≤ collarCut δ z * ((M_1 + 1) * δ) + (1 - collarCut δ z) * δ :=
          add_le_add (mul_le_mul_of_nonneg_left (by nlinarith only [hTz, hz.1, hM1_ge1]) hφ0)
            (mul_le_mul_of_nonneg_left (by linarith only [hLz, hz.1]) (by linarith only [hφ1]))
      _ ≤ (M_1 + 2) * δ := by
          have ht1 : collarCut δ z * ((M_1 + 1) * δ) ≤ (M_1 + 1) * δ :=
            mul_le_of_le_one_left (by positivity) hφ1
          have ht2 : (1 - collarCut δ z) * δ ≤ δ :=
            mul_le_of_le_one_left hδ_pos.le (by linarith only [hφ0])
          linarith only [ht1, ht2]
  have hdist12 : ‖z₂ - z₁‖ ≤ 2 * (M_1 + 2) * δ := by
    rw [show z₂ - z₁ = (T_blend z₁ - z₁) - (T_blend z₂ - z₂) by dsimp only [T_blend, Λ]; rw [hEq]; abel]
    exact (norm_sub_le _ _).trans (by linarith only [hclose z₁ hz₁, hclose z₂ hz₂])
  let w : Euc4 := z₂ - z₁
  let γ : ℝ → Euc4 := fun s => z₁ + s • w
  have hγ_A2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ A2 := fun s hs => by
    have hγ_u : (euc4ToEuc2Prod (γ s)).1 = (1 - s) • (euc4ToEuc2Prod z₁).1 + s • (euc4ToEuc2Prod z₂).1 := by
      ext i; fin_cases i <;> (simp [γ, w, euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1]; ring)
    have hγ_v : (euc4ToEuc2Prod (γ s)).2 = (1 - s) • (euc4ToEuc2Prod z₁).2 + s • (euc4ToEuc2Prod z₂).2 := by
      ext i; fin_cases i <;> (simp [γ, w, euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1]; ring)
    refine ⟨?_, ?_, ?_⟩
    · have hu12 : ‖(euc4ToEuc2Prod z₂).1 - (euc4ToEuc2Prod z₁).1‖ ≤ 2 * (M_1 + 2) * δ := by
        have hsq : ‖(euc4ToEuc2Prod z₂).1 - (euc4ToEuc2Prod z₁).1‖ ^ 2 ≤ ‖z₂ - z₁‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [PiLp.sub_apply, euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (z₂ 2 - z₁ 2), sq_nonneg (z₂ 3 - z₁ 3)]
        exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hdist12
      have hpar : ‖(euc4ToEuc2Prod (γ s)).1‖ ^ 2 =
          (1 - s) * ‖(euc4ToEuc2Prod z₁).1‖ ^ 2 + s * ‖(euc4ToEuc2Prod z₂).1‖ ^ 2 -
          s * (1 - s) * ‖(euc4ToEuc2Prod z₂).1 - (euc4ToEuc2Prod z₁).1‖ ^ 2 := by
        rw [hγ_u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring
      have hlo1 := (sq_le_sq₀ (by linarith) (norm_nonneg _)).mpr hz₁.1
      have hlo2 := (sq_le_sq₀ (by linarith) (norm_nonneg _)).mpr hz₂.1
      have hdiff_sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hu12
      have hs1ms : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have hsq_ge : (1 - 2 * δ) ^ 2 ≤ ‖(euc4ToEuc2Prod (γ s)).1‖ ^ 2 := by
        rw [hpar]
        have hlin : (1 - δ) ^ 2 ≤ (1 - s) * ‖(euc4ToEuc2Prod z₁).1‖ ^ 2 + s * ‖(euc4ToEuc2Prod z₂).1‖ ^ 2 := by
          nlinarith [hs.1, hs.2]
        have hsub_le : s * (1 - s) * ‖(euc4ToEuc2Prod z₂).1 - (euc4ToEuc2Prod z₁).1‖ ^ 2 ≤ (M_1 + 2) ^ 2 * δ ^ 2 := by
          nlinarith [hs.1, hs.2, sq_nonneg ‖(euc4ToEuc2Prod z₂).1 - (euc4ToEuc2Prod z₁).1‖]
        nlinarith [hδ_M1sq]
      exact (sq_le_sq₀ (by linarith) (norm_nonneg _)).mp hsq_ge
    · rw [hγ_u]
      calc ‖(1 - s) • (euc4ToEuc2Prod z₁).1 + s • (euc4ToEuc2Prod z₂).1‖
          ≤ ‖(1 - s) • (euc4ToEuc2Prod z₁).1‖ + ‖s • (euc4ToEuc2Prod z₂).1‖ := norm_add_le _ _
        _ = (1 - s) * ‖(euc4ToEuc2Prod z₁).1‖ + s * ‖(euc4ToEuc2Prod z₂).1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
        _ ≤ 1 := by nlinarith [hz₁.2.1, hz₂.2.1, hs.1, hs.2]
    · rw [hγ_v]
      calc ‖(1 - s) • (euc4ToEuc2Prod z₁).2 + s • (euc4ToEuc2Prod z₂).2‖
          ≤ ‖(1 - s) • (euc4ToEuc2Prod z₁).2‖ + ‖s • (euc4ToEuc2Prod z₂).2‖ := norm_add_le _ _
        _ = (1 - s) * ‖(euc4ToEuc2Prod z₁).2‖ + s * ‖(euc4ToEuc2Prod z₂).2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
        _ ≤ ρ := by nlinarith [hz₁.2.2, hz₂.2.2, hs.1, hs.2]
  have her_diff_K : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖collarRadUnit (γ s) - collarRadUnit z₁‖ ≤ (K_lip / 2) * δ := fun s hs => by
    have hA2s := hγ_A2 s hs
    have hu1_pos : 0 < ‖(euc4ToEuc2Prod z₁).1‖ := by linarith [hz₁.1]
    have hus_pos : 0 < ‖(euc4ToEuc2Prod (γ s)).1‖ := by linarith [hA2s.1]
    have hdu : ‖(euc4ToEuc2Prod (γ s)).1 - (euc4ToEuc2Prod z₁).1‖ ≤ 2 * (M_1 + 2) * δ := by
      have hsq : ‖(euc4ToEuc2Prod (γ s)).1 - (euc4ToEuc2Prod z₁).1‖ ^ 2 ≤ ‖γ s - z₁‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg ((γ s) 2 - z₁ 2), sq_nonneg ((γ s) 3 - z₁ 3)]
      have hγd : ‖γ s - z₁‖ ≤ 2 * (M_1 + 2) * δ := by
        rw [show γ s - z₁ = s • w by simp [γ], norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        nlinarith [hs.2, norm_nonneg w]
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hγd
    let us := (euc4ToEuc2Prod (γ s)).1
    let u1 := (euc4ToEuc2Prod z₁).1
    have hunit_d : ‖‖us‖⁻¹ • us - ‖u1‖⁻¹ • u1‖ ≤ 4 * ‖us - u1‖ := by
      rw [show ‖us‖⁻¹ • us - ‖u1‖⁻¹ • u1 = ‖us‖⁻¹ • (us - u1) + (‖us‖⁻¹ - ‖u1‖⁻¹) • u1 by rw [smul_sub, sub_smul]; abel]
      have hinv : ‖us‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ hus_pos (by norm_num)]; linarith [hA2s.1]
      have h1 : ‖‖us‖⁻¹ • (us - u1)‖ ≤ 2 * ‖us - u1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hus_pos]; nlinarith [norm_nonneg (us - u1)]
      have h2 : ‖(‖us‖⁻¹ - ‖u1‖⁻¹) • u1‖ ≤ 2 * ‖us - u1‖ := by
        have hsub : ‖us‖⁻¹ - ‖u1‖⁻¹ = (‖u1‖ - ‖us‖) / (‖us‖ * ‖u1‖) := by
          rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hus_pos.ne' hu1_pos.ne']; ring
        rw [norm_smul, Real.norm_eq_abs, hsub,
          abs_div, abs_of_pos (mul_pos hus_pos hu1_pos), div_mul_eq_mul_div,
          mul_div_mul_right _ _ hu1_pos.ne', div_eq_mul_inv]
        have htri : |‖u1‖ - ‖us‖| ≤ ‖us - u1‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le u1 us
        change |‖u1‖ - ‖us‖| * ‖us‖⁻¹ ≤ 2 * ‖us - u1‖
        nlinarith only [hinv, htri, abs_nonneg (‖u1‖ - ‖us‖), norm_nonneg (us - u1)]
      exact (norm_add_le _ _).trans (by linarith only [h1, h2])
    have hsq_eq : ‖collarRadUnit (γ s) - collarRadUnit z₁‖ = ‖‖us‖⁻¹ • us - ‖u1‖⁻¹ • u1‖ := by
      have hsq : ‖collarRadUnit (γ s) - collarRadUnit z₁‖ ^ 2 = ‖‖us‖⁻¹ • us - ‖u1‖⁻¹ • u1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [collarRadUnit, us, u1, euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3, Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg (collarRadUnit (γ s) - collarRadUnit z₁), norm_nonneg (‖us‖⁻¹ • us - ‖u1‖⁻¹ • u1)]
    rw [hsq_eq]
    have hdu' : ‖us - u1‖ ≤ 2 * (M_1 + 2) * δ := hdu
    nlinarith only [hunit_d, hdu', hKlip_ge, hδ_pos, hM1_ge1]
  have her1_norm : ‖collarRadUnit z₁‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by linarith [hz₁.1]))
  let t : ℝ := inner ℝ w (collarRadUnit z₁)
  let wT : Euc4 := w - t • collarRadUnit z₁
  have hwT_perp : inner ℝ wT (collarRadUnit z₁) = 0 := by
    dsimp only [wT, t]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, her1_norm]; simp
  have hw_eq : w = t • collarRadUnit z₁ + wT := by dsimp only [wT]; abel
  have hL_op_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc4, ‖fderiv ℝ T_blend (γ s) x‖ ≤ (C_1 + 2) * ‖x‖ := fun s hs x => by
    obtain ⟨_, her_bd, htang⟩ := hTb_deriv_est (γ s) (hγ_A2 s hs)
    have hes_norm : ‖collarRadUnit (γ s)‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by linarith [(hγ_A2 s hs).1]))
    let α : ℝ := inner ℝ x (collarRadUnit (γ s))
    let xT : Euc4 := x - α • collarRadUnit (γ s)
    have hxT_perp : inner ℝ xT (collarRadUnit (γ s)) = 0 := by
      dsimp only [xT, α]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hes_norm]; simp
    have hα_le : |α| ≤ ‖x‖ := (abs_real_inner_le_norm _ _).trans (by rw [hes_norm, mul_one])
    have hxT_le : ‖xT‖ ≤ ‖x‖ := by
      have hsq : ‖x‖ ^ 2 = α ^ 2 + ‖xT‖ ^ 2 := by
        conv_lhs => rw [show x = α • collarRadUnit (γ s) + xT by dsimp [xT]; abel]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hes_norm, mul_one, sq_abs,
          inner_smul_left, real_inner_comm xT (collarRadUnit (γ s)), hxT_perp]; ring
      nlinarith only [hsq, norm_nonneg x, norm_nonneg xT, sq_nonneg α]
    conv_lhs => rw [show x = α • collarRadUnit (γ s) + xT by dsimp [xT]; abel]
    rw [map_add, map_smul]
    have h1 : ‖α • fderiv ℝ T_blend (γ s) (collarRadUnit (γ s))‖ ≤ C_1 * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hα_le her_bd (norm_nonneg _) (norm_nonneg _)).trans (by rw [mul_comm])
    have h2 : ‖fderiv ℝ T_blend (γ s) xT‖ ≤ 2 * ‖x‖ := by
      have ht := htang xT hxT_perp
      have htri : ‖fderiv ℝ T_blend (γ s) xT‖ ≤ ‖xT‖ + ‖fderiv ℝ T_blend (γ s) xT - xT‖ := by
        simpa using norm_add_le xT (fderiv ℝ T_blend (γ s) xT - xT)
      have hKd : K_lip * δ ≤ 1 := by nlinarith only [hδ_K, hC1_pos, hKlip_pos, hδ_pos]
      have hmul : K_lip * δ * ‖xT‖ ≤ ‖xT‖ := by nlinarith only [hKd, norm_nonneg xT]
      linarith only [htri, ht, hmul, hxT_le]
    exact (norm_add_le _ _).trans (by linarith only [h1, h2])
  have hshift_rad : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      c / 8 ≤ inner ℝ (fderiv ℝ T_blend (γ s) (collarRadUnit z₁)) (collarRadUnit z₁) := fun s hs => by
    obtain ⟨hrad, _, _⟩ := hTb_deriv_est (γ s) (hγ_A2 s hs)
    let d_e := collarRadUnit (γ s) - collarRadUnit z₁
    have hde_le := her_diff_K s hs
    have hes_norm : ‖collarRadUnit (γ s)‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by linarith only [(hγ_A2 s hs).1, hδ_le8]))
    have hsplit : inner ℝ (fderiv ℝ T_blend (γ s) (collarRadUnit (γ s))) (collarRadUnit (γ s)) -
        inner ℝ (fderiv ℝ T_blend (γ s) (collarRadUnit z₁)) (collarRadUnit z₁) =
        inner ℝ (fderiv ℝ T_blend (γ s) d_e) (collarRadUnit (γ s)) +
        inner ℝ (fderiv ℝ T_blend (γ s) (collarRadUnit z₁)) d_e := by
      have h1 : collarRadUnit (γ s) = collarRadUnit z₁ + d_e := by dsimp [d_e]; abel
      conv_lhs => rw [h1, map_add, inner_add_left, inner_add_right]
      rw [← h1]; ring
    have ht1 : |inner ℝ (fderiv ℝ T_blend (γ s) d_e) (collarRadUnit (γ s))| ≤ (C_1 + 2) * ((K_lip / 2) * δ) :=
      (abs_real_inner_le_norm _ _).trans (by rw [hes_norm, mul_one]; exact (hL_op_bd s hs d_e).trans (mul_le_mul_of_nonneg_left hde_le (by linarith only [hC1_pos])))
    have ht2 : |inner ℝ (fderiv ℝ T_blend (γ s) (collarRadUnit z₁)) d_e| ≤ (C_1 + 2) * ((K_lip / 2) * δ) :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hL_op_bd s hs (collarRadUnit z₁)) hde_le (norm_nonneg _) (by positivity)).trans (by rw [her1_norm, mul_one]))
    have hsum : (C_1 + 2) * K_lip * δ ≤ c / 8 := by
      have hsq : C_1 + 2 ≤ (C_1 + 4) ^ 2 := by nlinarith only [hC1_pos]
      have hmul := mul_le_mul_of_nonneg_right hsq (mul_nonneg hKlip_pos.le hδ_pos.le)
      have hCK' : 512 * ((C_1 + 4) ^ 2 * (K_lip * δ)) ≤ c := by
        rw [show 512 * ((C_1 + 4) ^ 2 * (K_lip * δ)) = 512 * (C_1 + 4) ^ 2 * K_lip * δ by ring]; exact hδ_CK
      rw [show (C_1 + 2) * K_lip * δ = (C_1 + 2) * (K_lip * δ) by ring]
      linarith only [hmul, hCK', hc_pos]
    linarith only [hsplit, hrad, (abs_le.mp ht1).2, (abs_le.mp ht2).2, hsum]
  have hshift_wT : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ T_blend (γ s) wT - wT‖ ≤ ((C_1 + 4) * K_lip * δ) * ‖wT‖ := fun s hs => by
    obtain ⟨_, _, htang⟩ := hTb_deriv_est (γ s) (hγ_A2 s hs)
    have hes_norm : ‖collarRadUnit (γ s)‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by linarith only [(hγ_A2 s hs).1, hδ_le8]))
    let β : ℝ := inner ℝ wT (collarRadUnit (γ s))
    let wT' : Euc4 := wT - β • collarRadUnit (γ s)
    have hwT'_perp : inner ℝ wT' (collarRadUnit (γ s)) = 0 := by
      dsimp only [wT', β]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hes_norm]; simp
    have hβ_bd : |β| ≤ (K_lip / 2) * δ * ‖wT‖ := by
      rw [show β = inner ℝ wT (collarRadUnit (γ s) - collarRadUnit z₁) by dsimp [β]; rw [inner_sub_right, hwT_perp, sub_zero]]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (her_diff_K s hs) (norm_nonneg _)).trans (by linarith only []))
    have hwT'_le : ‖wT'‖ ≤ ‖wT‖ := by
      have hsq : ‖wT‖ ^ 2 = β ^ 2 + ‖wT'‖ ^ 2 := by
        conv_lhs => rw [show wT = β • collarRadUnit (γ s) + wT' by dsimp [wT']; abel]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hes_norm, mul_one, sq_abs,
          inner_smul_left, real_inner_comm wT' (collarRadUnit (γ s)), hwT'_perp]; ring
      nlinarith only [hsq, norm_nonneg wT, norm_nonneg wT', sq_nonneg β]
    have hsplit : fderiv ℝ T_blend (γ s) wT - wT =
        (fderiv ℝ T_blend (γ s) wT' - wT') + β • (fderiv ℝ T_blend (γ s) (collarRadUnit (γ s)) - collarRadUnit (γ s)) := by
      conv_lhs => rw [show wT = wT' + β • collarRadUnit (γ s) by dsimp [wT']; abel, map_add, map_smul]
      rw [smul_sub]; abel
    rw [hsplit]
    have h1 : ‖fderiv ℝ T_blend (γ s) wT' - wT'‖ ≤ K_lip * δ * ‖wT‖ :=
      (htang wT' hwT'_perp).trans (mul_le_mul_of_nonneg_left hwT'_le (mul_nonneg hKlip_pos.le hδ_pos.le))
    have h2 : ‖β • (fderiv ℝ T_blend (γ s) (collarRadUnit (γ s)) - collarRadUnit (γ s))‖ ≤ (C_1 + 3) * ((K_lip / 2) * δ * ‖wT‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hnd : ‖fderiv ℝ T_blend (γ s) (collarRadUnit (γ s)) - collarRadUnit (γ s)‖ ≤ C_1 + 3 :=
        (norm_sub_le _ _).trans (by have := hL_op_bd s hs (collarRadUnit (γ s)); rw [hes_norm, mul_one] at this; linarith only [this, hes_norm])
      have hmul := mul_le_mul hβ_bd hnd (norm_nonneg _) (mul_nonneg (mul_nonneg (by linarith only [hKlip_pos]) hδ_pos.le) (norm_nonneg _))
      linarith only [hmul]
    have h3 : (1 + (C_1 + 3) / 2) * (K_lip * δ * ‖wT‖) ≤ ((C_1 + 4) * K_lip * δ) * ‖wT‖ := by
      have hnn : 0 ≤ K_lip * δ * ‖wT‖ := mul_nonneg (mul_nonneg hKlip_pos.le hδ_pos.le) (norm_nonneg _)
      have hle : 1 + (C_1 + 3) / 2 ≤ C_1 + 4 := by linarith only [hC1_pos]
      have hmul := mul_le_mul_of_nonneg_right hle hnn
      linarith only [hmul]
    exact (norm_add_le _ _).trans (by linarith only [h1, h2, h3])
  have hmvt : ∀ v : Euc4, ∃ s ∈ Set.Ioo (0 : ℝ) 1, inner ℝ (fderiv ℝ T_blend (γ s) w) v = 0 := fun v => by
    let g : ℝ → ℝ := fun s => inner ℝ (T_blend (γ s)) v
    have hgd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (inner ℝ (fderiv ℝ T_blend (γ s) w) v) s := fun s hs => by
      have hγd : HasDerivAt γ w s := by simpa [γ] using ((hasDerivAt_id s).smul_const w).const_add z₁
      have hTd := ((hTb_cd.contDiffAt (hW₀_open.mem_nhds (hA2_sub_W₀ (hγ_A2 s hs)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hγd
      have hgEq : ((innerSL ℝ v) ∘ (T_blend ∘ γ)) = g := funext fun r => by simp [g, real_inner_comm]
      have hcomp := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s hTd
      rw [hgEq] at hcomp
      exact hcomp.congr_deriv (by simp [innerSL_apply_apply]; exact real_inner_comm _ _)
    obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope g zero_lt_one
      (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hgd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
    rw [(hgd s ⟨hs.1.le, hs.2.le⟩).deriv] at hslope
    have hg01 : g 1 = g 0 := by dsimp [g, γ, w, T_blend, Λ]; rw [one_smul, zero_smul, add_sub_cancel, add_zero, hEq]
    rw [hg01, sub_self, zero_div] at hslope; exact ⟨s, hs, hslope⟩
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := hmvt (collarRadUnit z₁)
  have ht_bd : (c / 8) * |t| ≤ ((C_1 + 4) * K_lip * δ) * ‖wT‖ := by
    rw [hw_eq, map_add, map_smul, inner_add_left, inner_smul_left] at hs₁_eq
    simp only [RCLike.conj_to_real] at hs₁_eq
    have hrad₁ := hshift_rad s₁ ⟨hs₁.1.le, hs₁.2.le⟩
    have hwT₁ : |inner ℝ (fderiv ℝ T_blend (γ s₁) wT) (collarRadUnit z₁)| ≤ ((C_1 + 4) * K_lip * δ) * ‖wT‖ := by
      rw [show inner ℝ (fderiv ℝ T_blend (γ s₁) wT) (collarRadUnit z₁) =
          inner ℝ (fderiv ℝ T_blend (γ s₁) wT - wT) (collarRadUnit z₁) by rw [inner_sub_left, hwT_perp, sub_zero]]
      exact (abs_real_inner_le_norm _ _).trans (by rw [her1_norm, mul_one]; exact hshift_wT s₁ ⟨hs₁.1.le, hs₁.2.le⟩)
    have hEq' : t * inner ℝ (fderiv ℝ T_blend (γ s₁) (collarRadUnit z₁)) (collarRadUnit z₁) =
        -inner ℝ (fderiv ℝ T_blend (γ s₁) wT) (collarRadUnit z₁) := by linarith only [hs₁_eq]
    have hAbs := congrArg abs hEq'
    rw [abs_mul, abs_neg,
      abs_of_pos (show 0 < inner ℝ (fderiv ℝ T_blend (γ s₁) (collarRadUnit z₁)) (collarRadUnit z₁) by linarith only [hrad₁, hc_pos])] at hAbs
    nlinarith only [hAbs, hrad₁, hwT₁, abs_nonneg t]
  have hwT_zero : wT = 0 := by
    by_contra hwT_ne
    have hwT_pos : 0 < ‖wT‖ := norm_pos_iff.mpr hwT_ne
    obtain ⟨s₂, hs₂, hs₂_eq⟩ := hmvt wT
    rw [hw_eq, map_add, map_smul, inner_add_left, inner_smul_left] at hs₂_eq
    simp only [RCLike.conj_to_real] at hs₂_eq
    have hterm_t : |t * inner ℝ (fderiv ℝ T_blend (γ s₂) (collarRadUnit z₁)) wT| ≤ (C_1 + 2) * |t| * ‖wT‖ := by
      rw [abs_mul]
      have hin : |inner ℝ (fderiv ℝ T_blend (γ s₂) (collarRadUnit z₁)) wT| ≤ (C_1 + 2) * ‖wT‖ :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right (hL_op_bd s₂ ⟨hs₂.1.le, hs₂.2.le⟩ _) (norm_nonneg _)).trans (by rw [her1_norm, mul_one]))
      have := mul_le_mul_of_nonneg_left hin (abs_nonneg t); linarith only [this]
    have hterm_wT : (1 - (C_1 + 4) * K_lip * δ) * ‖wT‖ ^ 2 ≤ inner ℝ (fderiv ℝ T_blend (γ s₂) wT) wT := by
      have hsub : inner ℝ (fderiv ℝ T_blend (γ s₂) wT) wT = ‖wT‖ ^ 2 + inner ℝ (fderiv ℝ T_blend (γ s₂) wT - wT) wT := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
      have hdiff : |inner ℝ (fderiv ℝ T_blend (γ s₂) wT - wT) wT| ≤ ((C_1 + 4) * K_lip * δ) * ‖wT‖ ^ 2 :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right (hshift_wT s₂ ⟨hs₂.1.le, hs₂.2.le⟩) (norm_nonneg _)).trans
            (le_of_eq (by rw [mul_assoc, sq])))
      linarith only [hsub, (abs_le.mp hdiff).1]
    have hdiv : (1 - (C_1 + 4) * K_lip * δ) * ‖wT‖ ≤ (C_1 + 2) * |t| := by
      have hsq : (1 - (C_1 + 4) * K_lip * δ) * ‖wT‖ ^ 2 ≤ (C_1 + 2) * |t| * ‖wT‖ := by
        linarith only [hs₂_eq, hterm_wT, (abs_le.mp hterm_t).1, (abs_le.mp hterm_t).2]
      nlinarith only [hsq, hwT_pos]
    have hprod : (c / 8) * ((1 - (C_1 + 4) * K_lip * δ) * ‖wT‖) ≤
        (C_1 + 2) * (((C_1 + 4) * K_lip * δ) * ‖wT‖) :=
      (mul_le_mul_of_nonneg_left hdiv (by linarith only [hc_pos])).trans
        (by rw [show (c / 8) * ((C_1 + 2) * |t|) = (C_1 + 2) * ((c / 8) * |t|) by ring]; exact mul_le_mul_of_nonneg_left ht_bd (by linarith only [hC1_pos]))
    have hcoeff : (C_1 + 2) * ((C_1 + 4) * K_lip * δ) < (c / 8) * (1 - (C_1 + 4) * K_lip * δ) := by
      have h1 : (C_1 + 4) * K_lip * δ ≤ 1 / 64 := by linarith only [hδ_K]
      have h2 : (C_1 + 2) * ((C_1 + 4) * K_lip * δ) ≤ c / 512 := by
        have hle : C_1 + 2 ≤ C_1 + 4 := by linarith only []
        have hnn : 0 ≤ (C_1 + 4) * K_lip * δ := by positivity
        have hmul := mul_le_mul_of_nonneg_right hle hnn
        nlinarith only [hmul, hδ_CK]
      nlinarith only [h1, h2, hc_pos]
    nlinarith only [hprod, hcoeff, hwT_pos]
  have ht_zero : t = 0 := by
    rw [hwT_zero, norm_zero, mul_zero] at ht_bd
    exact abs_eq_zero.mp (le_antisymm (by nlinarith only [ht_bd, hc_pos]) (abs_nonneg t))
  exact (sub_eq_zero.mp (show z₂ - z₁ = 0 by change w = 0; rw [hw_eq, ht_zero, zero_smul, zero_add, hwT_zero])).symm

set_option maxHeartbeats 600000 in
/-- **Universal 4D `S¹ × D²` Collar-Transition Blending Lemma**:
Given a `C^∞` map `T : Euc4 → Euc4` on an open `U ⊇ K_ρ := {‖u‖ = 1 ∧ ‖v‖ ≤ ρ}` (`0 < ρ ≤ 1`)
with `T = id` on `K_ρ` and positive outward radial derivative on `K_ρ`, produces `δ ∈ (0, 1/8]`
and `Λ ∈ (0, 1/2]` such that `collarBlendMap Λ δ T` blends `T` (inner) smoothly with pure radial
linear `collarLinMap Λ` (outer) while being a `C^∞` diffeomorphism on an open neighborhood of `A`,
globally injective on `A`, mapping `A` into `U`, and sending `{‖u‖ < 1}` into `{‖u‖ < 1}`. -/
theorem exists_smooth_collar_blend_4d
    {U : Set Euc4} {T : Euc4 → Euc4} {ρ : ℝ}
    (hU : IsOpen U) (hρ0 : 0 < ρ) (_hρ1 : ρ ≤ 1)
    (hK_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ U)
    (hT_cd : ContDiffOn ℝ ∞ T U)
    (hT_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T z = z)
    (hT_rad_pos : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      0 < inner ℝ (fderiv ℝ T z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0))) :
    ∃ (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      let T_blend := collarBlendMap Λ δ T
      let A : Set Euc4 := {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
      (∀ z, 1 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 3 * δ / 4 →
        T_blend z = T z) ∧
      (∀ z, 1 - δ / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ / 4 →
        T_blend z = collarLinMap Λ z) ∧
      (∃ V_open : Set Euc4, IsOpen V_open ∧ A ⊆ V_open ∧ V_open ⊆ U ∧
        ContDiffOn ℝ ∞ T_blend V_open ∧
        (∀ z ∈ V_open, Function.Bijective (fderiv ℝ T_blend z))) ∧
      Set.InjOn T_blend A ∧
      (∀ z ∈ A, T_blend z ∈ U) ∧
      (∀ z ∈ A, ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod (T_blend z)).1‖ < 1) := by
  classical
  let K : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  have hK_cpt : IsCompact K := by
    let g : BoundaryS1 × ClosedD2 → Euc4 := fun p => euc2ProdToEuc4 (p.1.1, ρ • p.2.1)
    have hK_eq : K = Set.range g := by
      ext z; constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(⟨(euc4ToEuc2Prod z).1, mem_sphere_zero_iff_norm.mpr h1⟩,
          ⟨ρ⁻¹ • (euc4ToEuc2Prod z).2, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ0]
            exact (inv_mul_le_iff₀ hρ0).mpr (by linarith)⟩), ?_⟩
        dsimp only [g]
        rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
      · rintro ⟨⟨θ, v⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · dsimp only [g]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp θ.2
        · dsimp only [g]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
          nlinarith [mem_closedBall_zero_iff.mp v.2]
    rw [hK_eq]
    exact isCompact_range (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_const (y := ρ)).smul (continuous_subtype_val.comp continuous_snd))))
  have hK_ne : K.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0), by
    simp [K, euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0, hρ0.le]⟩
  have hfdT_cont : ContinuousOn (fderiv ℝ T) U := hT_cd.continuousOn_fderiv_of_isOpen hU (by simp)
  have hrad_cont : ContinuousOn (fun z => inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z))
      (U ∩ {z | (euc4ToEuc2Prod z).1 ≠ 0}) := by
    have her_cont : ContinuousOn collarRadUnit {z | (euc4ToEuc2Prod z).1 ≠ 0} := by
      refine (euc2ProdToEuc4CLM.continuous.continuousOn (s := Set.univ)).comp ?_ (Set.mapsTo_univ _ _)
      exact (((continuous_norm.comp euc4FstCLM.continuous).continuousOn.inv₀
        (fun z hz => norm_ne_zero_iff.mpr hz)).smul euc4FstCLM.continuous.continuousOn).prodMk continuousOn_const
    exact (ContinuousOn.clm_apply (hfdT_cont.mono Set.inter_subset_left)
      (her_cont.mono Set.inter_subset_right)).inner (her_cont.mono Set.inter_subset_right)
  have hK_sub_nz : K ⊆ U ∩ {z | (euc4ToEuc2Prod z).1 ≠ 0} := fun z hz =>
    ⟨hK_sub hz, norm_ne_zero_iff.mp (by rw [hz.1]; norm_num)⟩
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_cpt.exists_isMinOn hK_ne (hrad_cont.mono hK_sub_nz)
  let c : ℝ := min (inner ℝ (fderiv ℝ T z₀ (collarRadUnit z₀)) (collarRadUnit z₀)) 1
  have hc_pos : 0 < c := by
    refine lt_min ?_ zero_lt_one
    have her0 : collarRadUnit z₀ = euc2ProdToEuc4 ((euc4ToEuc2Prod z₀).1, 0) := by simp [collarRadUnit, hz₀K.1]
    rw [her0]; exact hT_rad_pos z₀ hz₀K.1 hz₀K.2
  have hc_le1 : c ≤ 1 := min_le_right _ _
  have hc_K : ∀ z ∈ K, c ≤ inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z) := fun z hz =>
    (min_le_left _ _).trans (hz₀_min hz)
  -- Compact tube `S_η ⊆ U` where `T z ∈ U` and `⟪fderiv T z (er z), er z⟫ ≥ c / 2`:
  let V_good : Set Euc4 := ((U ∩ {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}) ∩
      {z | c / 2 < inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z)}) ∩ (U ∩ T ⁻¹' U)
  have hV_good_open : IsOpen V_good :=
    (hrad_cont.isOpen_inter_preimage (hU.inter (isOpen_ne.preimage euc4FstCLM.continuous)) isOpen_Ioi).inter
      (hT_cd.continuousOn.isOpen_inter_preimage hU hU)
  have hK_Vgood : K ⊆ V_good := fun z hz =>
    ⟨⟨⟨hK_sub hz, norm_ne_zero_iff.mp (by rw [hz.1]; norm_num)⟩,
      show c / 2 < inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z) by linarith [hc_K z hz, hc_pos]⟩,
      ⟨hK_sub hz, by rw [mem_preimage, hT_id z hz.1 hz.2]; exact hK_sub hz⟩⟩
  obtain ⟨r, hr_pos, hr_sub⟩ : ∃ r > 0, Metric.thickening r K ⊆ V_good := by
    by_cases hVc : V_goodᶜ.Nonempty
    · obtain ⟨x₀, hx₀K, hmin⟩ := hK_cpt.exists_isMinOn hK_ne (Metric.continuous_infDist_pt V_goodᶜ).continuousOn
      have hpos : 0 < Metric.infDist x₀ V_goodᶜ :=
        (hV_good_open.isClosed_compl.notMem_iff_infDist_pos hVc).mp (fun h => h (hK_Vgood hx₀K))
      refine ⟨Metric.infDist x₀ V_goodᶜ, hpos, fun z hz => ?_⟩
      rcases Metric.mem_thickening_iff.mp hz with ⟨x, hxK, hzx⟩
      have hle : Metric.infDist x₀ V_goodᶜ ≤ Metric.infDist x V_goodᶜ := hmin hxK
      by_contra hzV
      have hinf := Metric.infDist_le_dist_of_mem (x := x) (show z ∈ V_goodᶜ from hzV)
      rw [dist_comm] at hzx; linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hVc
      exact ⟨1, zero_lt_one, by simp [hVc]⟩
  let η : ℝ := min (r / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  let S_η : Set Euc4 := {z : Euc4 | |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η}
  have hS_Vgood : S_η ⊆ V_good := fun z ⟨h1, h2⟩ => by
    apply hr_sub; rw [Metric.mem_thickening_iff]
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [(abs_le.mp h1).1]
    let u₀ : Euc 2 := ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    let v₀ : Euc 2 := if ‖(euc4ToEuc2Prod z).2‖ ≤ ρ then (euc4ToEuc2Prod z).2
      else (ρ * ‖(euc4ToEuc2Prod z).2‖⁻¹) • (euc4ToEuc2Prod z).2
    have hv₀ : ‖v₀‖ ≤ ρ := by
      dsimp only [v₀]; split_ifs with h
      · exact h
      · have hvpos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hρ0 (inv_pos.mpr hvpos)),
          mul_assoc, inv_mul_cancel₀ hvpos.ne', mul_one]
    refine ⟨euc2ProdToEuc4 (u₀, v₀), by simp [K, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀, hv₀], ?_⟩
    have hdu : ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ η := by
      have hsub : (euc4ToEuc2Prod z).1 - u₀ = ((‖(euc4ToEuc2Prod z).1‖ - 1) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1 := by
        dsimp only [u₀]; rw [sub_mul, one_mul, mul_inv_cancel₀ hu_pos.ne', sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hu_pos,
        mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]; exact h1
    have hdv : ‖(euc4ToEuc2Prod z).2 - v₀‖ ≤ η := by
      dsimp only [v₀]; split_ifs with h
      · simp [hη_pos.le]
      · have hvpos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith
        have hsub : (euc4ToEuc2Prod z).2 - (ρ * ‖(euc4ToEuc2Prod z).2‖⁻¹) • (euc4ToEuc2Prod z).2 =
            ((‖(euc4ToEuc2Prod z).2‖ - ρ) * ‖(euc4ToEuc2Prod z).2‖⁻¹) • (euc4ToEuc2Prod z).2 := by
          rw [sub_mul, mul_inv_cancel₀ hvpos.ne', sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hvpos,
          mul_assoc, inv_mul_cancel₀ hvpos.ne', mul_one, abs_of_pos (by linarith)]
        linarith
    have hsq : dist z (euc2ProdToEuc4 (u₀, v₀)) ^ 2 =
        ‖(euc4ToEuc2Prod z).1 - u₀‖ ^ 2 + ‖(euc4ToEuc2Prod z).2 - v₀‖ ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
        mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]; ring
    have hle : dist z (euc2ProdToEuc4 (u₀, v₀)) ≤ 2 * η := by
      have := (sq_le_sq₀ (norm_nonneg _) hη_pos.le).mpr hdu
      have := (sq_le_sq₀ (norm_nonneg _) hη_pos.le).mpr hdv
      nlinarith [dist_nonneg (x := z) (y := euc2ProdToEuc4 (u₀, v₀))]
    linarith [min_le_left (r / 4) (1 / 4)]
  have hS_sub : S_η ⊆ U := fun z hz => (hS_Vgood hz).1.1.1
  have hS_rad : ∀ z : Euc4, |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η →
      c / 2 ≤ inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z) := fun z h1 h2 => (hS_Vgood ⟨h1, h2⟩).1.2.le
  have hS_cpt : IsCompact S_η := by
    have hcl : IsClosed S_η :=
      (isClosed_le ((continuous_norm.comp euc4FstCLM.continuous).sub continuous_const).abs continuous_const).inter
        (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    have hbd : Bornology.IsBounded S_η := (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3 + ρ)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 2 := by linarith [(abs_le.mp hz.1).2]
      have h2 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + ρ := by linarith [hz.2]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  -- Uniform `C¹`/`C²` bounds `M_st, M_1, M_2`:
  have hst_bound : ∃ M_st : ℝ, 1 ≤ M_st ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st := by
    have hcont : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv (by simp)
    obtain ⟨t₀, _, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ (continuous_abs.comp hcont).continuousOn
    refine ⟨max |deriv Real.smoothTransition t₀| 1, le_max_right _ _, fun t => ?_⟩
    by_cases ht0 : t < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ : ℝ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const]; simp
    · by_cases ht1 : 1 < t
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ : ℝ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s hs => Real.smoothTransition.one_of_one_le hs.le
        rw [hev.deriv_eq, deriv_const]; simp
      · exact (hmax ⟨le_of_not_gt ht0, le_of_not_gt ht1⟩).trans (le_max_left _ _)
  obtain ⟨M_st, hMst_ge1, hMst_bound⟩ := hst_bound
  have hS_ne : S_η.Nonempty := hK_ne.mono fun z hz => ⟨by simp [hz.1, hη_pos.le], by linarith [hz.2]⟩
  obtain ⟨z1, _, hz1_max⟩ := hS_cpt.exists_isMaxOn hS_ne (hfdT_cont.mono hS_sub).norm
  let M_1 : ℝ := max ‖fderiv ℝ T z1‖ 1
  have hM1_ge1 : 1 ≤ M_1 := le_max_right _ _
  have hM1_le : ∀ z : Euc4, |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η →
      ‖fderiv ℝ T z‖ ≤ M_1 := fun z h1 h2 => (hz1_max ⟨h1, h2⟩).trans (le_max_left _ _)
  have hfd1T_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ T) U := hT_cd.fderiv_of_isOpen hU (by simp)
  have hfd2T_norm_cont : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ T) z‖) U :=
    (hfd1T_cd.continuousOn_fderiv_of_isOpen hU (by simp)).norm
  obtain ⟨z2, _, hz2_max⟩ := hS_cpt.exists_isMaxOn hS_ne (hfd2T_norm_cont.mono hS_sub)
  let M_2 : ℝ := max ‖fderiv ℝ (fderiv ℝ T) z2‖ 1
  have hM2_ge1 : 1 ≤ M_2 := le_max_right _ _
  have hM2_le : ∀ z : Euc4, |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ η → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ + η →
      ‖fderiv ℝ (fderiv ℝ T) z‖ ≤ M_2 := fun z h1 h2 => (hz2_max ⟨h1, h2⟩).trans (le_max_left _ _)
  let Λ : ℝ := c / 4
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; linarith
  have hΛ_le : Λ ≤ 1 / 2 := by dsimp [Λ]; linarith
  let C_1 : ℝ := (2 * M_st + 2) * (M_1 + 4)
  let K_lip : ℝ := 8 * M_2 + 16 * M_1 + 48
  let δ : ℝ := min (min (η / 8) (1 / 8))
    (min (min (c / (512 * (C_1 + 4) ^ 2 * K_lip)) (1 / (64 * (C_1 + 4) * K_lip)))
      (min (η / (16 * (M_1 + 2))) (c / (64 * (M_1 + 2) ^ 2))))
  have hC1_pos : 0 < C_1 := by dsimp [C_1]; positivity
  have hKlip_pos : 0 < K_lip := by dsimp [K_lip]; positivity
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact lt_min (lt_min (by positivity) (by norm_num))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hδ_le8 : δ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_leη : 8 * δ ≤ η := by
    have h : δ ≤ η / 8 := (min_le_left _ _).trans (min_le_left _ _); linarith only [h]
  have hδ_CK : 512 * (C_1 + 4) ^ 2 * K_lip * δ ≤ c := by
    have h : δ ≤ c / (512 * (C_1 + 4) ^ 2 * K_lip) :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have := (le_div_iff₀ (show 0 < 512 * (C_1 + 4) ^ 2 * K_lip by positivity)).mp h; linarith
  have hδ_K : 64 * (C_1 + 4) * K_lip * δ ≤ 1 := by
    have h : δ ≤ 1 / (64 * (C_1 + 4) * K_lip) :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have := (le_div_iff₀ (show 0 < 64 * (C_1 + 4) * K_lip by positivity)).mp h; linarith
  have hδ_M1 : 16 * (M_1 + 2) * δ ≤ η := by
    have h : δ ≤ η / (16 * (M_1 + 2)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have := (le_div_iff₀ (show 0 < 16 * (M_1 + 2) by positivity)).mp h; linarith
  have hδ_M1sq : 64 * (M_1 + 2) ^ 2 * δ ≤ c := by
    have h : δ ≤ c / (64 * (M_1 + 2) ^ 2) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have := (le_div_iff₀ (show 0 < 64 * (M_1 + 2) ^ 2 by positivity)).mp h; linarith
  let T_blend := collarBlendMap Λ δ T
  let A : Set Euc4 := {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  let A2 : Set Euc4 := {z : Euc4 | 1 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  let W₀ : Set Euc4 := {z : Euc4 | 1 - 3 * δ < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 1 + δ / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < ρ + δ}
  have hW₀_open : IsOpen W₀ :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  have hA_sub_A2 : A ⊆ A2 := fun z ⟨h1, h2, h3⟩ => ⟨by linarith, h2, h3⟩
  have hA2_sub_W₀ : A2 ⊆ W₀ := fun z ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩
  have hW₀_sub_U : W₀ ⊆ U := fun z ⟨h1, h2, h3⟩ => hS_sub ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  have hnormu_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) W₀ := fun z hz =>
    ((contDiffAt_norm ℝ (norm_ne_zero_iff.mp (show ‖(euc4ToEuc2Prod z).1‖ ≠ 0 by linarith [hz.1]))).comp z
      euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hφ_cd : ContDiffOn ℝ ∞ (collarCut δ) W₀ :=
    Real.smoothTransition.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul ((contDiffOn_const.sub hnormu_cd).div_const δ)).sub contDiffOn_const)
  have hL_cd : ContDiffOn ℝ ∞ (collarLinMap Λ) W₀ :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((((contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_const.sub hnormu_cd))).mul
        (hnormu_cd.inv fun z hz => by linarith [hz.1])).smul euc4FstCLM.contDiff.contDiffOn).prodMk
        euc4SndCLM.contDiff.contDiffOn)
  have hTb_cd : ContDiffOn ℝ ∞ T_blend W₀ :=
    (hφ_cd.smul (hT_cd.mono hW₀_sub_U)).add ((contDiffOn_const.sub hφ_cd).smul hL_cd)
  have hTb_deriv_est : ∀ z ∈ A2,
      c / 4 ≤ inner ℝ (fderiv ℝ T_blend z (collarRadUnit z)) (collarRadUnit z) ∧
      ‖fderiv ℝ T_blend z (collarRadUnit z)‖ ≤ C_1 ∧
      (∀ w : Euc4, inner ℝ w (collarRadUnit z) = 0 → ‖fderiv ℝ T_blend z w - w‖ ≤ K_lip * δ * ‖w‖) :=
    fun z hz => collarBlend_fderiv_estimates hU hρ0 hη_pos hη_le hc_pos hc_le1 hδ_pos hδ_le8 hδ_leη
      hMst_ge1 hMst_bound hM1_ge1 hM2_ge1 hS_sub hT_cd hT_id hS_rad hM1_le hM2_le hz.1 hz.2.1 hz.2.2
  have hA2_est : ∀ z ∈ A2,
      let r_z := ‖(euc4ToEuc2Prod z).1‖
      ‖T z - z‖ ≤ (M_1 + 1) * (1 - r_z) ∧
      ‖collarLinMap Λ z - z‖ ≤ 1 - r_z ∧
      ‖T z - collarLinMap Λ z‖ ≤ (M_1 + 2) * (1 - r_z) ∧
      inner ℝ (T z - collarLinMap Λ z) (collarRadUnit z) ≤ -(c / 4) * (1 - r_z) := fun z hz => by
    have h := collarBlend_radial_estimates hU hρ0 hη_pos hη_le hc_pos hc_le1 hM1_ge1 hM2_ge1
      hS_sub hT_cd hT_id hS_rad hM1_le hM2_le (by linarith [hz.1]) hz.2.1 hz.2.2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hTb_bij_A : ∀ z ∈ A, Function.Bijective (fderiv ℝ T_blend z) := by
    intro z hz
    suffices hinj : Function.Injective (fderiv ℝ T_blend z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    obtain ⟨hrad, her_bd, htang⟩ := hTb_deriv_est z (hA_sub_A2 hz)
    have her_z_norm : ‖collarRadUnit z‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by linarith [hz.1]))
    rw [injective_iff_map_eq_zero]
    intro w hLw
    let t : ℝ := inner ℝ w (collarRadUnit z)
    let wT : Euc4 := w - t • collarRadUnit z
    have hwT_perp : inner ℝ wT (collarRadUnit z) = 0 := by
      dsimp only [wT, t]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, her_z_norm]; simp
    have hw_eq : w = t • collarRadUnit z + wT := by dsimp only [wT]; abel
    have hLw_eq : t • fderiv ℝ T_blend z (collarRadUnit z) + fderiv ℝ T_blend z wT = 0 := by
      rw [← map_smul, ← map_add, ← hw_eq, hLw]
    have ht_bd : (c / 4) * |t| ≤ K_lip * δ * ‖wT‖ := by
      have h0 : t * inner ℝ (fderiv ℝ T_blend z (collarRadUnit z)) (collarRadUnit z) +
          inner ℝ (fderiv ℝ T_blend z wT) (collarRadUnit z) = 0 := by
        simpa [inner_add_left, inner_smul_left] using congrArg (fun x => inner ℝ x (collarRadUnit z)) hLw_eq
      have h1 : |inner ℝ (fderiv ℝ T_blend z wT) (collarRadUnit z)| ≤ K_lip * δ * ‖wT‖ := by
        rw [show inner ℝ (fderiv ℝ T_blend z wT) (collarRadUnit z) =
            inner ℝ (fderiv ℝ T_blend z wT - wT) (collarRadUnit z) by rw [inner_sub_left, hwT_perp, sub_zero]]
        exact (abs_real_inner_le_norm _ _).trans (by rw [her_z_norm, mul_one]; exact htang wT hwT_perp)
      have hEq' : t * inner ℝ (fderiv ℝ T_blend z (collarRadUnit z)) (collarRadUnit z) =
          -inner ℝ (fderiv ℝ T_blend z wT) (collarRadUnit z) := by linarith
      have := congrArg abs hEq'
      rw [abs_mul, abs_neg,
        abs_of_pos (show 0 < inner ℝ (fderiv ℝ T_blend z (collarRadUnit z)) (collarRadUnit z) by linarith)] at this
      nlinarith [abs_nonneg t]
    have hwT_bd : (1 - K_lip * δ) * ‖wT‖ ≤ C_1 * |t| := by
      have hLwT_norm : ‖fderiv ℝ T_blend z wT‖ ≤ C_1 * |t| := by
        rw [eq_neg_of_add_eq_zero_right hLw_eq, norm_neg, norm_smul, Real.norm_eq_abs]
        nlinarith only [her_bd, abs_nonneg t]
      have hrev : ‖wT‖ - ‖fderiv ℝ T_blend z wT‖ ≤ ‖fderiv ℝ T_blend z wT - wT‖ := by
        rw [norm_sub_rev (fderiv ℝ T_blend z wT) wT]; exact norm_sub_norm_le wT (fderiv ℝ T_blend z wT)
      have ht := htang wT hwT_perp
      nlinarith only [hLwT_norm, hrev, ht]
    have hwT_zero : ‖wT‖ = 0 := by
      have hprod : (c / 4) * ((1 - K_lip * δ) * ‖wT‖) ≤ C_1 * (K_lip * δ * ‖wT‖) :=
        (mul_le_mul_of_nonneg_left hwT_bd (by linarith only [hc_pos])).trans
          (by rw [show (c / 4) * (C_1 * |t|) = C_1 * ((c / 4) * |t|) by ring]; exact mul_le_mul_of_nonneg_left ht_bd hC1_pos.le)
      have hcoeff : C_1 * (K_lip * δ) < (c / 4) * (1 - K_lip * δ) := by
        have h1 : K_lip * δ ≤ 1 / 64 := by nlinarith only [hδ_K, hC1_pos, hKlip_pos, hδ_pos]
        have h2 : C_1 * (K_lip * δ) ≤ c / 512 := by
          have hC : C_1 ≤ (C_1 + 4) ^ 2 := by nlinarith only [hC1_pos]
          have hmul := mul_le_mul_of_nonneg_right hC (mul_nonneg hKlip_pos.le hδ_pos.le)
          linarith only [hmul, hδ_CK]
        nlinarith only [h1, h2, hc_pos]
      nlinarith only [hprod, hcoeff, norm_nonneg wT]
    have ht_zero : t = 0 := by
      rw [hwT_zero, mul_zero] at ht_bd
      exact abs_eq_zero.mp (le_antisymm (by nlinarith only [ht_bd, hc_pos]) (abs_nonneg t))
    rw [hw_eq, ht_zero, zero_smul, zero_add, norm_eq_zero.mp hwT_zero]
  refine ⟨δ, Λ, hδ_pos, hδ_le8, hΛ_pos, hΛ_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _ hhi
    have h1 : 1 ≤ 2 * ((1 - ‖(euc4ToEuc2Prod z).1‖) / δ) - 1 / 2 := by
      have : 3 / 4 ≤ (1 - ‖(euc4ToEuc2Prod z).1‖) / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
      linarith
    simp only [collarBlendMap, collarCut, Real.smoothTransition.one_of_one_le h1, one_smul, sub_self, zero_smul, add_zero]
  · intro z hlo _
    have h0 : 2 * ((1 - ‖(euc4ToEuc2Prod z).1‖) / δ) - 1 / 2 ≤ 0 := by
      have : (1 - ‖(euc4ToEuc2Prod z).1‖) / δ ≤ 1 / 4 := (div_le_iff₀ hδ_pos).mpr (by linarith)
      linarith
    simp only [collarBlendMap, collarCut, Real.smoothTransition.zero_of_nonpos h0, zero_smul, sub_zero, one_smul, zero_add]
  · let V_open : Set Euc4 := W₀ ∩ {z | LinearMap.det (fderiv ℝ T_blend z).toLinearMap ≠ 0}
    have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ T_blend z).toLinearMap) W₀ := by
      have hfd_cont : ContinuousOn (fderiv ℝ T_blend) W₀ := hTb_cd.continuousOn_fderiv_of_isOpen hW₀_open (by simp)
      have hmat : Continuous (fun L : Euc4 →L[ℝ] Euc4 =>
          Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap)) := by
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have heval : Continuous (fun L : Euc4 →L[ℝ] Euc4 =>
            (L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
        simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
      have hEq : (fun z => LinearMap.det (fderiv ℝ T_blend z).toLinearMap) =
          (fun L : Euc4 →L[ℝ] Euc4 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap)) ∘ (fderiv ℝ T_blend) := by
        funext z; exact (LinearMap.det_toMatrix _ _).symm
      rw [hEq]; exact hmat.comp_continuousOn hfd_cont
    refine ⟨V_open, hdet_cont.isOpen_inter_preimage hW₀_open isOpen_ne, fun z hz => ⟨hA2_sub_W₀ (hA_sub_A2 hz), ?_⟩,
      Set.inter_subset_left.trans hW₀_sub_U, hTb_cd.mono Set.inter_subset_left, fun z hz => ?_⟩
    · let e := LinearEquiv.ofBijective (fderiv ℝ T_blend z).toLinearMap (hTb_bij_A z hz)
      have hunit : IsUnit (fderiv ℝ T_blend z).toLinearMap :=
        ⟨⟨e.toLinearMap, e.symm.toLinearMap,
          LinearMap.ext fun x => e.apply_symm_apply x,
          LinearMap.ext fun x => e.symm_apply_apply x⟩, rfl⟩
      exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    · obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2)
      have hinj : Function.Injective (fderiv ℝ T_blend z).toLinearMap := fun x y hxy => by
        have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hxy
        change ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ T_blend z).toLinearMap) x =
            ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ T_blend z).toLinearMap) y at h1
        have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ T_blend z).toLinearMap = 1 := by
          rw [← hu]; exact Units.inv_mul u
        simpa [hinv] using h1
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  · -- Goal 4: `Set.InjOn T_blend A`!
    exact collarBlend_injOn hδ_pos hδ_le8 hc_pos hc_le1 hC1_pos hKlip_pos hM1_ge1
      hδ_CK hδ_K hδ_M1sq hW₀_open hA2_sub_W₀ hTb_cd hTb_deriv_est
      (fun z hz => ⟨(hA2_est z hz).1, (hA2_est z hz).2.1⟩)
      (by dsimp only [K_lip]; linarith)
  · -- Goal 5: `∀ z ∈ A, T_blend z ∈ U`:
    intro z hz
    apply hS_sub
    obtain ⟨hTz, hLz, _, _⟩ := hA2_est z (hA_sub_A2 hz)
    have hφ0 : 0 ≤ collarCut δ z := Real.smoothTransition.nonneg _
    have hφ1 : collarCut δ z ≤ 1 := Real.smoothTransition.le_one _
    have hclose : ‖T_blend z - z‖ ≤ (M_1 + 2) * δ := by
      rw [show T_blend z - z = collarCut δ z • (T z - z) + (1 - collarCut δ z) • (collarLinMap Λ z - z) by
        dsimp [T_blend, collarBlendMap]; rw [smul_sub, smul_sub]; module]
      calc ‖collarCut δ z • (T z - z) + (1 - collarCut δ z) • (collarLinMap Λ z - z)‖
          ≤ ‖collarCut δ z • (T z - z)‖ + ‖(1 - collarCut δ z) • (collarLinMap Λ z - z)‖ := norm_add_le _ _
        _ = collarCut δ z * ‖T z - z‖ + (1 - collarCut δ z) * ‖collarLinMap Λ z - z‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hφ0,
              abs_of_nonneg (by linarith)]
        _ ≤ collarCut δ z * ((M_1 + 1) * δ) + (1 - collarCut δ z) * δ :=
            add_le_add (mul_le_mul_of_nonneg_left (by nlinarith only [hTz, hz.1, hM1_ge1]) hφ0)
              (mul_le_mul_of_nonneg_left (by linarith only [hLz, hz.1]) (by linarith only [hφ1]))
        _ ≤ (M_1 + 2) * δ := by
            have ht1 : collarCut δ z * ((M_1 + 1) * δ) ≤ (M_1 + 1) * δ :=
              mul_le_of_le_one_left (by positivity) hφ1
            have ht2 : (1 - collarCut δ z) * δ ≤ δ :=
              mul_le_of_le_one_left hδ_pos.le (by linarith only [hφ0])
            linarith only [ht1, ht2]
    have hdu : ‖(euc4ToEuc2Prod (T_blend z)).1 - (euc4ToEuc2Prod z).1‖ ≤ (M_1 + 2) * δ := by
      have hsq : ‖(euc4ToEuc2Prod (T_blend z)).1 - (euc4ToEuc2Prod z).1‖ ^ 2 ≤ ‖T_blend z - z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]
        nlinarith only [sq_nonneg (T_blend z 2 - z 2), sq_nonneg (T_blend z 3 - z 3)]
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hclose
    have hdv : ‖(euc4ToEuc2Prod (T_blend z)).2 - (euc4ToEuc2Prod z).2‖ ≤ (M_1 + 2) * δ := by
      have hsq : ‖(euc4ToEuc2Prod (T_blend z)).2 - (euc4ToEuc2Prod z).2‖ ^ 2 ≤ ‖T_blend z - z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]
        nlinarith only [sq_nonneg (T_blend z 0 - z 0), sq_nonneg (T_blend z 1 - z 1)]
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hclose
    refine ⟨?_, ?_⟩
    · change |‖(euc4ToEuc2Prod (T_blend z)).1‖ - 1| ≤ η
      have h1 := abs_norm_sub_norm_le (euc4ToEuc2Prod (T_blend z)).1 (euc4ToEuc2Prod z).1
      rw [abs_le] at h1 ⊢; constructor <;> linarith only [h1.1, h1.2, hdu, hz.1, hz.2.1, hδ_M1, hδ_leη, hδ_pos, hM1_ge1]
    · change ‖(euc4ToEuc2Prod (T_blend z)).2‖ ≤ ρ + η
      have h1 := norm_add_le (euc4ToEuc2Prod z).2 ((euc4ToEuc2Prod (T_blend z)).2 - (euc4ToEuc2Prod z).2)
      simp only [add_sub_cancel] at h1
      have hnn : 0 ≤ (M_1 + 2) * δ := mul_nonneg (by linarith only [hM1_ge1]) hδ_pos.le
      linarith only [h1, hdv, hz.2.2, hδ_M1, hnn]
  · -- Goal 6: `∀ z ∈ A, ‖z.1‖ < 1 → ‖(T_blend z).1‖ < 1`!
    intro z hz hlt
    let r_z : ℝ := ‖(euc4ToEuc2Prod z).1‖
    have hrz_pos : 0 < r_z := by dsimp [r_z]; linarith only [hz.1, hδ_le8]
    have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp hrz_pos.ne'
    have h1mr_pos : 0 < 1 - r_z := by linarith only [hlt]
    obtain ⟨hTz, hLz, _, hTL_rad⟩ := hA2_est z (hA_sub_A2 hz)
    have hφ0 : 0 ≤ collarCut δ z := Real.smoothTransition.nonneg _
    have hφ1 : collarCut δ z ≤ 1 := Real.smoothTransition.le_one _
    let u₀ : Euc 2 := r_z⁻¹ • (euc4ToEuc2Prod z).1
    have hu₀_norm : ‖u₀‖ = 1 := by
      dsimp [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrz_pos, inv_mul_cancel₀ hrz_pos.ne']
    let uTb : Euc 2 := (euc4ToEuc2Prod (T_blend z)).1
    let a : ℝ := inner ℝ uTb u₀
    have ha_eq : a = inner ℝ (T_blend z) (collarRadUnit z) := (inner_collarRadUnit z (T_blend z)).symm
    have ha_le : a ≤ 1 - Λ * (1 - r_z) := by
      rw [ha_eq, show T_blend z = collarLinMap Λ z + collarCut δ z • (T z - collarLinMap Λ z) by
        dsimp [T_blend, collarBlendMap]; rw [smul_sub]; module, inner_add_left, inner_smul_left]
      have hL_in : inner ℝ (collarLinMap Λ z) (collarRadUnit z) = 1 - Λ * (1 - r_z) := by
        rw [inner_collarRadUnit z (collarLinMap Λ z)]
        dsimp only [collarLinMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change inner ℝ (((1 - Λ * (1 - r_z)) * r_z⁻¹) • (euc4ToEuc2Prod z).1) u₀ = _
        rw [show ((1 - Λ * (1 - r_z)) * r_z⁻¹) • (euc4ToEuc2Prod z).1 = (1 - Λ * (1 - r_z)) • u₀ by
          dsimp [u₀]; rw [smul_smul], inner_smul_left, real_inner_self_eq_norm_sq, hu₀_norm]; simp
      have hterm2 : collarCut δ z * inner ℝ (T z - collarLinMap Λ z) (collarRadUnit z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hφ0 (by nlinarith only [hTL_rad, hc_pos, h1mr_pos])
      simp only [RCLike.conj_to_real]; linarith only [hL_in, hterm2]
    let u_perp : Euc 2 := uTb - a • u₀
    have hu_perp_orth : inner ℝ u_perp u₀ = 0 := by
      dsimp only [u_perp, a]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu₀_norm]; simp
    have hclose_r : ‖T_blend z - z‖ ≤ (M_1 + 2) * (1 - r_z) := by
      rw [show T_blend z - z = collarCut δ z • (T z - z) + (1 - collarCut δ z) • (collarLinMap Λ z - z) by
        dsimp [T_blend, collarBlendMap]; rw [smul_sub, smul_sub]; module]
      calc ‖collarCut δ z • (T z - z) + (1 - collarCut δ z) • (collarLinMap Λ z - z)‖
          ≤ ‖collarCut δ z • (T z - z)‖ + ‖(1 - collarCut δ z) • (collarLinMap Λ z - z)‖ := norm_add_le _ _
        _ = collarCut δ z * ‖T z - z‖ + (1 - collarCut δ z) * ‖collarLinMap Λ z - z‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hφ0,
              abs_of_nonneg (by linarith only [hφ1])]
        _ ≤ collarCut δ z * ((M_1 + 1) * (1 - r_z)) + (1 - collarCut δ z) * (1 - r_z) :=
            add_le_add (mul_le_mul_of_nonneg_left hTz hφ0) (mul_le_mul_of_nonneg_left hLz (by linarith only [hφ1]))
        _ ≤ (M_1 + 2) * (1 - r_z) := by
            have ht1 : collarCut δ z * ((M_1 + 1) * (1 - r_z)) ≤ (M_1 + 1) * (1 - r_z) :=
              mul_le_of_le_one_left (by positivity) hφ1
            have ht2 : (1 - collarCut δ z) * (1 - r_z) ≤ 1 - r_z :=
              mul_le_of_le_one_left h1mr_pos.le (by linarith only [hφ0])
            linarith only [ht1, ht2]
    have hu_perp_le : ‖u_perp‖ ≤ (M_1 + 2) * (1 - r_z) := by
      have hdiff_split : uTb - (euc4ToEuc2Prod z).1 = u_perp + (a - r_z) • u₀ := by
        have hz_eq : (euc4ToEuc2Prod z).1 = r_z • u₀ := by dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ hrz_pos.ne', one_smul]
        dsimp only [u_perp]; rw [hz_eq, sub_smul]; abel
      have hsq : ‖uTb - (euc4ToEuc2Prod z).1‖ ^ 2 = ‖u_perp‖ ^ 2 + (a - r_z) ^ 2 := by
        rw [hdiff_split, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one, sq_abs,
          inner_smul_right, hu_perp_orth]; ring
      have hle_diff : ‖u_perp‖ ≤ ‖uTb - (euc4ToEuc2Prod z).1‖ := by
        nlinarith only [hsq, norm_nonneg u_perp, norm_nonneg (uTb - (euc4ToEuc2Prod z).1), sq_nonneg (a - r_z)]
      have hdiff_4 : ‖uTb - (euc4ToEuc2Prod z).1‖ ≤ ‖T_blend z - z‖ := by
        have hsq' : ‖uTb - (euc4ToEuc2Prod z).1‖ ^ 2 ≤ ‖T_blend z - z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [PiLp.sub_apply, uTb, euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]
          nlinarith only [sq_nonneg (T_blend z 2 - z 2), sq_nonneg (T_blend z 3 - z 3)]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq'
      exact hle_diff.trans (hdiff_4.trans hclose_r)
    have ha_nn : 0 ≤ a := by
      have hdiff_a : |a - r_z| ≤ (M_1 + 2) * δ := by
        have hsub : a - r_z = inner ℝ (T_blend z - z) (collarRadUnit z) := by
          rw [ha_eq, inner_sub_left]
          have hzr : inner ℝ z (collarRadUnit z) = r_z := by
            rw [inner_collarRadUnit z z]
            change inner ℝ (euc4ToEuc2Prod z).1 u₀ = r_z
            rw [show (euc4ToEuc2Prod z).1 = r_z • u₀ by dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ hrz_pos.ne', one_smul],
              inner_smul_left, real_inner_self_eq_norm_sq, hu₀_norm]; simp
          linarith only [hzr]
        rw [hsub]
        exact (abs_real_inner_le_norm _ _).trans (by
          rw [norm_collarRadUnit hu_ne, mul_one]
          exact hclose_r.trans (by nlinarith only [hz.1, hM1_ge1]))
      linarith only [(abs_le.mp hdiff_a).1, hz.1, hδ_M1, hη_le, hδ_le8]
    have hnorm_sq : ‖uTb‖ ^ 2 < 1 := by
      have hdecomp : ‖uTb‖ ^ 2 = a ^ 2 + ‖u_perp‖ ^ 2 := by
        conv_lhs => rw [show uTb = a • u₀ + u_perp by dsimp [u_perp]; abel]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one, sq_abs,
          inner_smul_left, real_inner_comm u_perp u₀, hu_perp_orth]; ring
      rw [hdecomp]
      have ha_sq : a ^ 2 ≤ (1 - Λ * (1 - r_z)) ^ 2 :=
        (sq_le_sq₀ ha_nn (by nlinarith only [hz.1, hΛ_le, hδ_le8, hΛ_pos, h1mr_pos])).mpr ha_le
      have hp_sq : ‖u_perp‖ ^ 2 ≤ ((M_1 + 2) * (1 - r_z)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith only [hM1_ge1]) h1mr_pos.le)).mpr hu_perp_le
      have hquad : (Λ ^ 2 + (M_1 + 2) ^ 2) * (1 - r_z) < 2 * Λ := by
        have h1 : (M_1 + 2) ^ 2 * (1 - r_z) ≤ c / 64 := by
          have : 1 - r_z ≤ δ := by linarith only [hz.1]
          nlinarith only [hδ_M1sq, this, sq_nonneg (M_1 + 2)]
        have h2 : Λ ^ 2 * (1 - r_z) ≤ Λ * (1 / 8) := by
          have : 1 - r_z ≤ 1 / 8 := by linarith only [hz.1, hδ_le8]
          nlinarith only [hΛ_pos, hΛ_le, this]
        dsimp only [Λ] at h2 ⊢; linarith only [h1, h2, hc_pos]
      nlinarith only [ha_sq, hp_sq, hquad, h1mr_pos]
    change ‖uTb‖ < 1; nlinarith only [hnorm_sq, norm_nonneg uTb]

end Smooth4DSeamGluingAndTMinus

end Poincare4DModern.Core
