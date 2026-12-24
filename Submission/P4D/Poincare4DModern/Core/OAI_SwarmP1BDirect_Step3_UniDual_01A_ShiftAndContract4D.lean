import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_01A_CoreAvoidLift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_SingleStage6Disk4D
import Submission.P4D.OAI.DifferentialTopology.Handles.TrimBoundary

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — UniDual Part 1A: Obstruction Certificates, Diagonal Normal Shift & Embedded Shifted Surface Contraction
(`OAI_SwarmP1BDirect_Step3_UniDual_01A_ShiftAndContract4D`)

Provides the self-contained algebraic and model-space foundations for `UniDual_01_Stage6Lift4D`:
1. **Formal Algebraic Obstruction Certificates**:
   - `p1bStep3_uniDual_twisted_stage6_matrix_obstruction`: exact `4 × 4` unit upper-triangular
     `ℤ`-matrix representation proving `[[b, μ], μ] = 1` and `[[b, μ]^{-k}, b] ≠ 1` for every
     nonzero `.first`-cap twist `k : ℤ`, `k ≠ 0` (proving Stage-6 Mode-I lift inside
     `U_box \ r₆.support` is impossible unless `k = 0`).
   - `p1bStep3_uniDual_engine_A5_obstruction`: exact 6-level genus-1 `A₅` (`Equiv.Perm (Fin 5)`)
     representation of a twisted (`k = +1`) 6-level tower with balanced 2-DP Stage-7 disk `G`,
     satisfying all Van Kampen relations with `μ_G ≠ 1` (proving literal
     `P1BStep3ClearCapOffSideCapEngine` is false over unconstrained twisted `C1` and arbitrary `K_prot`).
2. **Diagonal-Then-Horizontal Normal Shift (`uniDual_diagShift`)**:
   - Smooth curve `t ↦ ⟨s * φ₁(t) * (1 - φ₂(t)), s * φ₁(t)⟩` from `0` (`t ≤ 0`) to `Complex.I * s`
     (`t ≥ 1`), moving along the `45°` diagonal on `t ≤ 1/2` and horizontally at `im = s` on `t ≥ 1/2`.
   - `uniDual_diagShift_add_ne_zero`, `uniDual_polarCollar_unrot_cone`, `uniDual_polarCollar_rot_cone`:
     certifies `pc.2 + uniDual_diagShift s t ≠ 0` for BOTH unrotated `subCap` AND rotated
     `rotNegPiDivTwo.subCap` (on `‖p.1‖ ≥ 7 / 8`) across ALL `t : ℝ` and ALL `‖u‖ ∈ [0, 1]`.
3. **Unified Embedded `FramedSurface` Contraction (`p1bStep3_uniDual_framedSurface_embedded_modelDisk`)**:
   - Contracts ANY `S : FramedSurface` along either `fac = .first` (`p1bStep3_asymContract_embedded_4d`)
     or `fac = .second` (`p1bStep3_asymContractB_embedded_4d`) using pairwise-disjoint embedded outlet
     disks `D_o` (and handles `S.sites.sites = ∅` directly) into a globally embedded model disk
     `D_parent : ambientSelfMap` (`DiffeoOn`, `SameBoundaryGerm`, `D_parent '' zeroSlice (ball 0 1) ⊆ U_priv`).
4. **Trimmed `+i*s`-Shifted `FramedSurface` (`p1bStep3_uniDual_shiftedTrimmed_framedSurface`)**:
   - Trims `r₆.surface` to radius `r_0 < 1` (via `HandleSites.exists_rescaled_handleSites`) and shifts
     by `+ Complex.I * s` in the normal fiber, preserving `HasNullFrameLoop` via explicit linear homotopy
     in `isomorphismLocus` and matching `g_s_r0 (z, w) = r₆.surface.attachingBoundary.chart (r_0 • z, w + i * s)`
     on the boundary and `(r₆.surface.outgoingBoundary ...).chart (z, w + i * s)` on untwisted outlets!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Formal Algebraic Obstruction Certificates -/

section AlgebraicObstructions

private def uniDual_cPow (k : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, k, -k; 0, 1, 0, -k; 0, 0, 1, 0; 0, 0, 0, 1]

private lemma uniDual_cPow_add (k l : ℤ) :
    uniDual_cPow k * uniDual_cPow l = uniDual_cPow (k + l) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [uniDual_cPow, Matrix.mul_apply, Fin.sum_univ_four]; try ring)

private lemma uniDual_cPow_zero : uniDual_cPow 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [uniDual_cPow]

/-- **Exact `4 × 4` Unit Upper-Triangular `ℤ`-Matrix Obstruction for Twisted Stage 6 (`k ≠ 0`)**:
In `π₁(U_box \ r₆.support) = ⟨b, μ | [[b, μ], μ] = 1⟩`, the pushed-off attaching boundary is
`[a, b] = [[b, μ]^{-k}, b]` when the `.first` cap has relative Euler number `k ∈ ℤ`.
This concrete `GL₄(ℤ)` representation satisfies `[[b, μ], μ] = 1` and `[[b, μ]^{-k}, b] ≠ 1`
for every `k ≠ 0` (its `(0, 3)` entry is `-2 * k`), proving that no Stage-6 Mode-I cap spanning
`∂(r₆.surface) × {+i}` can exist inside `U_box \ r₆.support` unless `k = 0`. -/
theorem p1bStep3_uniDual_twisted_stage6_matrix_obstruction :
    ∃ (b μ : (Matrix (Fin 4) (Fin 4) ℤ)ˣ),
      let c := b * μ * b⁻¹ * μ⁻¹
      c * μ * c⁻¹ * μ⁻¹ = 1 ∧
      ∀ k : ℤ, k ≠ 0 → c ^ (-k) * b * c ^ k * b⁻¹ ≠ 1 := by
  let bm : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1]
  let bim : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, 0, 0; 0, 1, 0, 0; 0, 0, 1, -1; 0, 0, 0, 1]
  let μm : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  let μim : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, -1, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  let b : (Matrix (Fin 4) (Fin 4) ℤ)ˣ := ⟨bm, bim, by decide, by decide⟩
  let μ : (Matrix (Fin 4) (Fin 4) ℤ)ˣ := ⟨μm, μim, by decide, by decide⟩
  let c : (Matrix (Fin 4) (Fin 4) ℤ)ˣ := b * μ * b⁻¹ * μ⁻¹
  have hc_one : c.val = uniDual_cPow 1 := by decide
  have hc_inv : c⁻¹.val = uniDual_cPow (-1) := by decide
  have hc_npow : ∀ n : ℕ, (c ^ n).val = uniDual_cPow (n : ℤ) := by
    intro n; induction n with
    | zero => exact uniDual_cPow_zero.symm
    | succ n ih =>
        rw [pow_succ, Units.val_mul, ih, hc_one, uniDual_cPow_add]
        push_cast; rfl
  have hc_zpow : ∀ k : ℤ, (c ^ k).val = uniDual_cPow k := by
    intro k
    cases k with
    | ofNat n => simpa using hc_npow n
    | negSucc n =>
        rw [zpow_negSucc]
        have hmul : (c ^ (n + 1)).val * (c ^ (n + 1))⁻¹.val = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have hmul2 : uniDual_cPow ((n + 1 : ℕ) : ℤ) * uniDual_cPow (Int.negSucc n) = 1 := by
          rw [uniDual_cPow_add]
          have h0 : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
          rw [h0, uniDual_cPow_zero]
        rw [hc_npow (n + 1)] at hmul
        calc (c ^ (n + 1))⁻¹.val
            = 1 * (c ^ (n + 1))⁻¹.val := (one_mul _).symm
          _ = (uniDual_cPow (Int.negSucc n) * uniDual_cPow ((n + 1 : ℕ) : ℤ)) *
                (c ^ (n + 1))⁻¹.val := by
              rw [uniDual_cPow_add, show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega,
                uniDual_cPow_zero]
          _ = uniDual_cPow (Int.negSucc n) *
                (uniDual_cPow ((n + 1 : ℕ) : ℤ) * (c ^ (n + 1))⁻¹.val) := mul_assoc _ _ _
          _ = uniDual_cPow (Int.negSucc n) := by rw [hmul, mul_one]
  refine ⟨b, μ, Units.ext (by decide), fun k hk hEq => ?_⟩
  have hEq' : c ^ (-k) * b * c ^ k * b⁻¹ = 1 := hEq
  have hval := congrArg (fun u : (Matrix (Fin 4) (Fin 4) ℤ)ˣ => u.val 0 3) hEq'
  simp only [Units.val_mul, Units.val_one, hc_zpow] at hval
  have hcalc : (uniDual_cPow (-k) * b.val * uniDual_cPow k * b⁻¹.val) 0 3 = -2 * k := by
    change (uniDual_cPow (-k) * bm * uniDual_cPow k * bim) 0 3 = -2 * k
    simp [uniDual_cPow, bm, bim, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  rw [hcalc] at hval
  have h10 : (1 : Matrix (Fin 4) (Fin 4) ℤ) 0 3 = 0 := by decide
  rw [h10] at hval
  omega

private def uniDual_perm5 (f g : Fin 5 → Fin 5) (hfg : ∀ i, f (g i) = i) (hgf : ∀ i, g (f i) = i) :
    Equiv.Perm (Fin 5) := ⟨f, g, hgf, hfg⟩

/-- **Exact 6-Level Genus-1 `A₅` Obstruction to Literal `P1BStep3ClearCapOffSideCapEngine`**:
Exhibits an explicit representation into `A₅ ≤ Equiv.Perm (Fin 5)` of the complement of a 6-level
genus-1 tower with `k = +1` twisted `.first` cap at Stage 6 and a balanced 2-double-point immersed
Stage-7 disk `G` (`b₆ = (g₁ μ_G g₁⁻¹) * μ_G⁻¹`), satisfying every Van Kampen surface and meridian
relation across Stages `1..6` while keeping `μ_G ≠ 1`. -/
theorem p1bStep3_uniDual_engine_A5_obstruction :
    ∃ (μ₆ μ_G a₆ b₆ g₁ a₅ b₅ μ₅ a₄ b₄ μ₄ a₃ b₃ μ₃ a₂ b₂ μ₂ a₁ b₁ μ₁ : Equiv.Perm (Fin 5)),
      let comm := fun x y : Equiv.Perm (Fin 5) => x * y * x⁻¹ * y⁻¹
      μ_G ≠ 1 ∧
      a₆ * comm b₆ μ₆ = 1 ∧
      comm a₆ μ₆ = μ_G ∧
      b₆ = (g₁ * μ_G * g₁⁻¹) * μ_G⁻¹ ∧
      comm a₆ b₆ = a₅ ∧
      comm a₅ b₅ = a₄ ∧ comm b₅ μ₅ = μ₆ ∧
      comm a₄ b₄ = a₃ ∧ comm b₄ μ₄ = μ₅ ∧
      comm a₃ b₃ = a₂ ∧ comm b₃ μ₃ = μ₄ ∧
      comm a₂ b₂ = a₁ ∧ comm b₂ μ₂ = μ₃ ∧
      comm b₁ μ₁ = μ₂ := by
  let μ₆ := uniDual_perm5 ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3] (by decide) (by decide)
  let μ_G := uniDual_perm5 ![2, 4, 3, 1, 0] ![4, 3, 0, 2, 1] (by decide) (by decide)
  let a₆ := uniDual_perm5 ![0, 4, 2, 1, 3] ![0, 3, 2, 4, 1] (by decide) (by decide)
  let b₆ := uniDual_perm5 ![1, 2, 4, 0, 3] ![3, 0, 1, 4, 2] (by decide) (by decide)
  let g₁ := uniDual_perm5 ![0, 3, 4, 1, 2] ![0, 3, 4, 1, 2] (by decide) (by decide)
  let a₅ := uniDual_perm5 ![1, 4, 0, 2, 3] ![2, 0, 3, 4, 1] (by decide) (by decide)
  let b₅ := uniDual_perm5 ![4, 3, 2, 1, 0] ![4, 3, 2, 1, 0] (by decide) (by decide)
  let μ₅ := uniDual_perm5 ![0, 1, 4, 2, 3] ![0, 1, 3, 4, 2] (by decide) (by decide)
  let a₄ := uniDual_perm5 ![2, 1, 4, 3, 0] ![4, 1, 0, 3, 2] (by decide) (by decide)
  let b₄ := uniDual_perm5 ![1, 0, 3, 2, 4] ![1, 0, 3, 2, 4] (by decide) (by decide)
  let μ₄ := μ₅
  let a₃ := uniDual_perm5 ![2, 0, 4, 1, 3] ![1, 3, 0, 4, 2] (by decide) (by decide)
  let b₃ := b₄
  let μ₃ := μ₅
  let a₂ := uniDual_perm5 ![4, 2, 3, 0, 1] ![3, 4, 1, 2, 0] (by decide) (by decide)
  let b₂ := b₄
  let μ₂ := μ₅
  let a₁ := uniDual_perm5 ![1, 3, 0, 4, 2] ![2, 0, 4, 1, 3] (by decide) (by decide)
  let b₁ := b₄
  let μ₁ := μ₅
  exact ⟨μ₆, μ_G, a₆, b₆, g₁, a₅, b₅, μ₅, a₄, b₄, μ₄, a₃, b₃, μ₃, a₂, b₂, μ₂, a₁, b₁, μ₁, by decide⟩

end AlgebraicObstructions

/-! ## Section 2 — Diagonal-Then-Horizontal Normal Shift (`uniDual_diagShift`) & Cone Avoidance -/

section DiagShift

/-- Smooth normal-shift curve in `ℂ` from `0` (`t ≤ 0`) to `Complex.I * s` (`t ≥ 1`):
moves along the `45°` diagonal `{re = im ≥ 0}` on `t ≤ 1/2`, then horizontally along `{im = s}`
from `(s, s)` to `(0, s)` on `t ∈ [1/2, 1]`. -/
def uniDual_diagShift (s t : ℝ) : ℂ :=
  ⟨s * Real.smoothTransition (2 * t) * (1 - Real.smoothTransition (2 * t - 1)),
   s * Real.smoothTransition (2 * t)⟩

lemma uniDual_diagShift_zero {s t : ℝ} (ht : t ≤ 0) : uniDual_diagShift s t = 0 := by
  have h1 : Real.smoothTransition (2 * t) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  apply Complex.ext <;> simp [uniDual_diagShift, h1]

lemma uniDual_diagShift_one {s t : ℝ} (ht : 1 ≤ t) :
    uniDual_diagShift s t = Complex.I * (s : ℂ) := by
  have h1 : Real.smoothTransition (2 * t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : Real.smoothTransition (2 * t - 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  apply Complex.ext <;> simp [uniDual_diagShift, h1, h2]

lemma uniDual_diagShift_contDiff (s : ℝ) : ContDiff ℝ ∞ (uniDual_diagShift s) := by
  have hφ1 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (2 * t)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hφ2 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (2 * t - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hre : ContDiff ℝ ∞ (fun t : ℝ => s * Real.smoothTransition (2 * t) * (1 - Real.smoothTransition (2 * t - 1))) :=
    (contDiff_const.mul hφ1).mul (contDiff_const.sub hφ2)
  have him : ContDiff ℝ ∞ (fun t : ℝ => s * Real.smoothTransition (2 * t)) :=
    contDiff_const.mul hφ1
  have heq : uniDual_diagShift s = fun t =>
      Complex.equivRealProdCLM.symm (s * Real.smoothTransition (2 * t) * (1 - Real.smoothTransition (2 * t - 1)),
        s * Real.smoothTransition (2 * t)) := by
    funext t; apply Complex.ext <;> rfl
  rw [heq]
  exact Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk him)

lemma uniDual_diagShift_norm_le {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : ‖uniDual_diagShift s t‖ ≤ 2 * s := by
  have h10 : 0 ≤ Real.smoothTransition (2 * t) := Real.smoothTransition.nonneg _
  have h11 : Real.smoothTransition (2 * t) ≤ 1 := Real.smoothTransition.le_one _
  have h20 : 0 ≤ Real.smoothTransition (2 * t - 1) := Real.smoothTransition.nonneg _
  have h21 : Real.smoothTransition (2 * t - 1) ≤ 1 := Real.smoothTransition.le_one _
  have hre_nn : 0 ≤ (uniDual_diagShift s t).re := by
    dsimp [uniDual_diagShift]; exact mul_nonneg (mul_nonneg hs h10) (by linarith)
  have hre_le : (uniDual_diagShift s t).re ≤ s := by
    dsimp [uniDual_diagShift]
    have h1 : s * Real.smoothTransition (2 * t) ≤ s := by nlinarith
    nlinarith [mul_nonneg hs h10]
  have him_nn : 0 ≤ (uniDual_diagShift s t).im := mul_nonneg hs h10
  have him_le : (uniDual_diagShift s t).im ≤ s := by dsimp [uniDual_diagShift]; nlinarith
  have hsq : ‖uniDual_diagShift s t‖ ^ 2 ≤ (2 * s) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg (uniDual_diagShift s t)]

/-- **Diagonal-Shift Cone Avoidance**: for ANY `w ∈ ℂ` with `|w.im| ≤ s / 2` and `|w.re| ≠ |w.im|`,
`w + uniDual_diagShift s t ≠ 0` for EVERY `t : ℝ`! -/
lemma uniDual_diagShift_add_ne_zero {s t : ℝ} {w : ℂ}
    (hs : 0 < s) (hw_im : |w.im| ≤ s / 2) (hcone : |w.re| ≠ |w.im|) :
    w + uniDual_diagShift s t ≠ 0 := by
  intro h0
  by_cases ht : 1 / 2 < t
  · have h1 : Real.smoothTransition (2 * t) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.zero_im, uniDual_diagShift, h1, mul_one] at him
    linarith [(abs_le.mp hw_im).1]
  · push Not at ht
    have h2 : Real.smoothTransition (2 * t - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im,
      uniDual_diagShift, h2, sub_zero, mul_one] at hre him
    have heq : w.re = w.im := by linarith
    exact hcone (congrArg abs heq)

private lemma uniDual_abs_sin_ge_half {x : ℝ} (hx : |x| ≤ 1) : |x| / 2 ≤ |Real.sin x| := by
  have hpos : ∀ y : ℝ, 0 < y → y ≤ 1 → y / 2 ≤ Real.sin y := by
    intro y hy0 hy1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hy0
      Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
    rw [Real.sin_zero, sub_zero, sub_zero] at hslope
    have hcos : 1 / 2 ≤ Real.cos c := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := c)
      have hc2 : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
      linarith
    have hsin : Real.sin y = Real.cos c * y := by
      have := (eq_div_iff hy0.ne').mp hslope
      linarith
    nlinarith
  rcases lt_trichotomy x 0 with hneg | rfl | hgt
  · have h1 := hpos (-x) (by linarith) (by rw [abs_of_neg hneg] at hx; exact hx)
    rw [Real.sin_neg] at h1
    rw [abs_of_neg hneg]
    have hsn : Real.sin x ≤ 0 := by linarith
    rw [abs_of_nonpos hsn]; linarith
  · simp
  · have h1 := hpos x hgt (by rw [abs_of_pos hgt] at hx; exact hx)
    rw [abs_of_pos hgt, abs_of_nonneg (by linarith)]; exact h1

set_option maxHeartbeats 600000 in
/-- **Unrotated `subCap` Cone Bound**: for `v' = (ρ v₀, sin α + ρ v₁)` (`0 < |α| ≤ 1/16`,
`0 < ρ ≤ |sin α|/4`, `‖v‖ ≤ 1`), `pc = p1bStep3_polarCollarMap η ρ_base sgn z` lies strictly
inside the vertical cone `|pc.2.re| < |pc.2.im|` (with `|pc.2.im| ≤ 2 * ρ_base`). -/
lemma uniDual_polarCollar_unrot_cone {η ρ_base sgn α ρ : ℝ}
    (hρb0 : 0 < ρ_base) (hsgn : |sgn| = 1)
    (hα0 : 0 < |α|) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin α| / 4)
    {z : Euc4} {v : Euc 2} (hv : ‖v‖ ≤ 1)
    (hz2 : (euc4ToEuc2Prod z).2 = WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1]) :
    let pc := p1bStep3_polarCollarMap η ρ_base sgn z
    |pc.2.re| < |pc.2.im| ∧ |pc.2.im| ≤ 2 * ρ_base := by
  intro pc
  have hsin_pos : 0 < |Real.sin α| := fplus_abs_sin_pos hα0 hα
  have hsin_le : |Real.sin α| ≤ 1 / 16 := (Real.abs_sin_le_abs).trans hα
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv
  have hz2_0 : (euc4ToEuc2Prod z).2 0 = ρ * v 0 := by rw [hz2]; rfl
  have hz2_1 : (euc4ToEuc2Prod z).2 1 = Real.sin α + ρ * v 1 := by rw [hz2]; rfl
  have hv1_lo : (3 / 4 : ℝ) * |Real.sin α| ≤ |(euc4ToEuc2Prod z).2 1| := by
    rw [hz2_1]
    have hmul : |ρ * v 1| ≤ |Real.sin α| / 4 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith
    have htri := abs_sub_abs_le_abs_sub (Real.sin α) (-(ρ * v 1))
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith
  have hv1_hi : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
    rw [hz2_1]
    have hmul : |ρ * v 1| ≤ |Real.sin α| / 4 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  have hz2_norm : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
    rw [hz2]
    have := normalStripBlendMap_maps_closedD2 hα hρ0 (fplus_rho_le_32 hα hρ) (u := torusBaseE0) hv
    rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this
  have him_le : |pc.2.im| ≤ 2 * ρ_base :=
    (Complex.abs_im_le_norm pc.2).trans (fplus_polarCollarMap_snd_norm_le hρb0 hsgn hz2_norm)
  have hre_le : |pc.2.re| ≤ (ρ_base / 8) * (|Real.sin α| / 4) := by
    dsimp only [pc]
    rw [fplus_polarCollarMap_re_eq, hz2_0, abs_mul, abs_of_pos (by positivity : 0 < ρ_base / 8),
      abs_mul, abs_of_pos hρ0]
    have hmul : ρ * |v 0| ≤ |Real.sin α| / 4 := by nlinarith
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  have him_ge : (ρ_base / 16) * ((3 / 4 : ℝ) * |Real.sin α|) ≤ |pc.2.im| := by
    dsimp only [pc]
    set w1 : ℝ := (euc4ToEuc2Prod z).2 1
    by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
    · rw [p1bStep3_polarCollarMap_eq_inner hle]
      change |sgn * ((ρ_base / 8) * w1)| ≥ _
      rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos (by positivity : 0 < ρ_base / 8)]
      nlinarith
    · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]
      set χ := p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖
      have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
      have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
      change |sgn * ((1 - χ) * (ρ_base / 8) * w1 + χ * ρ_base * Real.sin (w1 / 8))| ≥ _
      rw [abs_mul, hsgn, one_mul]
      have hsin_ge : |w1 / 8| / 2 ≤ |Real.sin (w1 / 8)| :=
        uniDual_abs_sin_ge_half (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hsin_ge
      have hpi : (1 / 8 : ℝ) < Real.pi := by have := Real.two_le_pi; linarith
      have hw1_ne : w1 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hv1_lo; linarith
      rcases lt_or_gt_of_ne hw1_ne with hneg | hpos
      · have hsn : Real.sin (w1 / 8) < 0 := by
          have h1 : 0 < Real.sin (-(w1 / 8)) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_le.mp hv1_hi).1])
          rw [Real.sin_neg] at h1; linarith
        have hsum_neg : (1 - χ) * (ρ_base / 8) * w1 + χ * ρ_base * Real.sin (w1 / 8) ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by positivity)) hneg.le)
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hχ0 hρb0.le) hsn.le)
        rw [abs_of_nonpos hsum_neg]
        rw [abs_of_neg hneg] at hsin_ge hv1_lo
        rw [abs_of_neg hsn] at hsin_ge
        have ht1 : (1 - χ) * (ρ_base / 16) * (-w1) ≤ -((1 - χ) * (ρ_base / 8) * w1) := by
          have : (1 - χ) * (ρ_base / 16) ≤ (1 - χ) * (ρ_base / 8) := by nlinarith
          nlinarith
        have ht2 : χ * (ρ_base / 16) * (-w1) ≤ -(χ * ρ_base * Real.sin (w1 / 8)) := by
          have : ρ_base * ((-w1) / 8 / 2) ≤ ρ_base * (-Real.sin (w1 / 8)) :=
            mul_le_mul_of_nonneg_left hsin_ge hρb0.le
          have h3 := mul_le_mul_of_nonneg_left this hχ0
          linarith
        have htot : (ρ_base / 16) * (-w1) ≤ -((1 - χ) * (ρ_base / 8) * w1 + χ * ρ_base * Real.sin (w1 / 8)) := by
          linarith
        nlinarith
      · have hsp : 0 < Real.sin (w1 / 8) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_le.mp hv1_hi).2])
        have hsum_pos : 0 ≤ (1 - χ) * (ρ_base / 8) * w1 + χ * ρ_base * Real.sin (w1 / 8) :=
          add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hpos.le)
            (mul_nonneg (mul_nonneg hχ0 hρb0.le) hsp.le)
        rw [abs_of_nonneg hsum_pos]
        rw [abs_of_pos hpos] at hsin_ge hv1_lo
        rw [abs_of_pos hsp] at hsin_ge
        have ht1 : (1 - χ) * (ρ_base / 16) * w1 ≤ (1 - χ) * (ρ_base / 8) * w1 := by
          have : (1 - χ) * (ρ_base / 16) ≤ (1 - χ) * (ρ_base / 8) := by nlinarith
          nlinarith
        have ht2 : χ * (ρ_base / 16) * w1 ≤ χ * ρ_base * Real.sin (w1 / 8) := by
          have : ρ_base * (w1 / 8 / 2) ≤ ρ_base * Real.sin (w1 / 8) :=
            mul_le_mul_of_nonneg_left hsin_ge hρb0.le
          have h3 := mul_le_mul_of_nonneg_left this hχ0
          linarith
        have htot : (ρ_base / 16) * w1 ≤ (1 - χ) * (ρ_base / 8) * w1 + χ * ρ_base * Real.sin (w1 / 8) := by
          linarith
        nlinarith
  exact ⟨by nlinarith, him_le⟩

/-- **Rotated `rotNegPiDivTwo.subCap` Cone Bound** (on `‖u‖ ≥ 7 / 8`, where `collarRotMap (-π/2)`
equals exact `rotAngle2D (-π/2)`): `pc = p1bStep3_polarCollarMap η ρ_base sgn z` lies strictly
inside the horizontal cone `|pc.2.im| < |pc.2.re|` (with `|pc.2.im| ≤ 2 * ρ_base`). -/
lemma uniDual_polarCollar_rot_cone {η ρ_base sgn α ρ : ℝ}
    (hρb0 : 0 < ρ_base) (hsgn : |sgn| = 1)
    (hα0 : 0 < |α|) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin α| / 4)
    {z : Euc4} {u0 v : Euc 2} (hu0 : 7 / 8 ≤ ‖u0‖) (hv : ‖v‖ ≤ 1)
    (hz2 : (euc4ToEuc2Prod z).2 =
      (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2))
        (euc2ProdToEuc4 (u0, WithLp.toLp 2 ![ρ * v 0, Real.sin α + ρ * v 1])))).2) :
    let pc := p1bStep3_polarCollarMap η ρ_base sgn z
    |pc.2.im| < |pc.2.re| ∧ |pc.2.im| ≤ 2 * ρ_base := by
  intro pc
  have hsin_pos : 0 < |Real.sin α| := fplus_abs_sin_pos hα0 hα
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv
  have htr : Real.smoothTransition (16 * (‖u0‖ ^ 2 - 9 / 16)) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith)
  have hrot_eq : (euc4ToEuc2Prod z).2 = WithLp.toLp 2 ![Real.sin α + ρ * v 1, -(ρ * v 0)] := by
    rw [hz2]
    simp only [collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4, htr, mul_one]
    ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hz2_0 : (euc4ToEuc2Prod z).2 0 = Real.sin α + ρ * v 1 := by rw [hrot_eq]; rfl
  have hz2_1 : (euc4ToEuc2Prod z).2 1 = -(ρ * v 0) := by rw [hrot_eq]; rfl
  have hz2_norm : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
    rw [hz2]
    simp only [collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
    have := normalStripBlendMap_maps_closedD2 hα hρ0 (fplus_rho_le_32 hα hρ) (u := torusBaseE0) hv
    rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this
  have him_le_2ρ : |pc.2.im| ≤ 2 * ρ_base :=
    (Complex.abs_im_le_norm pc.2).trans (fplus_polarCollarMap_snd_norm_le hρb0 hsgn hz2_norm)
  have hre_ge : (ρ_base / 8) * ((3 / 4 : ℝ) * |Real.sin α|) ≤ |pc.2.re| := by
    dsimp only [pc]
    rw [fplus_polarCollarMap_re_eq, hz2_0, abs_mul, abs_of_pos (by positivity : 0 < ρ_base / 8)]
    have hmul : |ρ * v 1| ≤ |Real.sin α| / 4 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith
    have htri := abs_sub_abs_le_abs_sub (Real.sin α) (-(ρ * v 1))
    rw [sub_neg_eq_add, abs_neg] at htri
    nlinarith
  have hw1_le : |(euc4ToEuc2Prod z).2 1| ≤ |Real.sin α| / 4 := by
    rw [hz2_1, abs_neg, abs_mul, abs_of_pos hρ0]; nlinarith
  have him_le : |pc.2.im| ≤ (ρ_base / 8) * (|Real.sin α| / 4) := by
    dsimp only [pc]
    set w1 : ℝ := (euc4ToEuc2Prod z).2 1
    by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
    · rw [p1bStep3_polarCollarMap_eq_inner hle]
      change |sgn * ((ρ_base / 8) * w1)| ≤ _
      rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos (by positivity : 0 < ρ_base / 8)]
      nlinarith
    · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]
      set χ := p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖
      have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
      have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
      change |sgn * ((1 - χ) * (ρ_base / 8) * w1 + χ * ρ_base * Real.sin (w1 / 8))| ≤ _
      rw [abs_mul, hsgn, one_mul]
      have hsin_le : |Real.sin (w1 / 8)| ≤ |w1| / 8 := by
        simpa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] using Real.abs_sin_le_abs (x := w1 / 8)
      calc |(1 - χ) * (ρ_base / 8) * w1 + χ * ρ_base * Real.sin (w1 / 8)|
          ≤ |(1 - χ) * (ρ_base / 8) * w1| + |χ * ρ_base * Real.sin (w1 / 8)| := abs_add_le _ _
        _ = (1 - χ) * (ρ_base / 8) * |w1| + χ * ρ_base * |Real.sin (w1 / 8)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos (by positivity : 0 < ρ_base / 8),
              abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_pos hρb0]
        _ ≤ (1 - χ) * (ρ_base / 8) * |w1| + χ * ρ_base * (|w1| / 8) := by
            nlinarith [mul_nonneg hχ0 hρb0.le]
        _ = (ρ_base / 8) * |w1| := by ring
        _ ≤ (ρ_base / 8) * (|Real.sin α| / 4) := by nlinarith
  exact ⟨by nlinarith, him_le_2ρ⟩

end DiagShift

/-! ## Section 3 — Unified Embedded `FramedSurface` Contraction (`.first` OR `.second`) -/

section UnifiedEmbeddedSurfaceContract

private lemma uniDual_annulus_mem_image_disj_innerCore
    (r : FramedSurface) {η : ℝ} (hη0 : 0 < η) (_hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η) :
    let K_s0 : Set complexTwoSpace := r.chart '' ((r.sites.planeInclusion ''
          (r.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
    let R_half : Set complexTwoSpace := r.attachingBoundary.chart '' (closedUnitAnnulus (1 - η / 16) ×ˢ ({(0 : ℂ)} : Set ℂ))
    R_half ⊆ r.image ∧ Disjoint K_s0 R_half := by
  intro K_s0 R_half
  have hmem_pd : ∀ z : ℂ, 1 - η / 16 ≤ ‖z‖ → ‖z‖ ≤ 1 → z ∈ r.sites.puncturedDisk := fun z hlo hhi => by
    refine ⟨mem_closedUnitDisk_iff.mpr hhi, fun hmem => ?_⟩
    rcases mem_iUnion₂.mp hmem with ⟨p, hp, x, hx, hzx⟩
    have h1 := hη_sites p hp
    have hdist : ‖z - p.center‖ < p.radius := by
      rw [← hzx]; change ‖(p.center + p.radius • x) - p.center‖ < p.radius
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le]
      nlinarith [mem_ball_zero_iff.mp hx, p.radius_pos]
    have htri : ‖z‖ ≤ ‖z - p.center‖ + ‖p.center‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - p.center) p.center
    linarith [p.radius_pos]
  have hR_sub : R_half ⊆ r.image := by
    rintro _ ⟨⟨z, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨r.sites.planeInclusion z, r.sites.plane_mem_surface (hmem_pd z hlo hhi), rfl⟩
  refine ⟨hR_sub, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨⟨s, w₁⟩, ⟨hs, hw₁⟩, rfl⟩ ⟨⟨z, w₂⟩, ⟨⟨hlo, hhi⟩, hw₂⟩, hEq⟩
  have hw1 : w₁ = 0 := hw₁; subst hw1
  have hw2 : w₂ = 0 := hw₂; subst hw2
  have hz_pd : z ∈ r.sites.puncturedDisk := hmem_pd z hlo hhi
  have hs_mem : s ∈ r.sites.surface := by
    rcases hs with ⟨z', ⟨hz'_pd, -⟩, rfl⟩ | htor
    · exact r.sites.plane_mem_surface hz'_pd
    · rcases mem_iUnion₂.mp htor with ⟨p, hp, t, ht, rfl⟩
      exact r.sites.torus_mem_surface hp t ht
  have heq_s : r.sites.planeInclusion z = s :=
    congrArg Prod.fst (r.diffeoOn.injOn (x₁ := (r.sites.planeInclusion z, 0)) (x₂ := (s, 0))
      ⟨r.sites.plane_mem_surface hz_pd, rfl⟩ ⟨hs_mem, rfl⟩ hEq)
  rcases hs with ⟨z', ⟨hz'_pd, hz'_le⟩, rfl⟩ | htor
  · have hzz' : z = z' := r.sites.diffeoOn_planeInclusion.injOn
      (r.sites.puncturedDisk_subset_chart hz_pd) (r.sites.puncturedDisk_subset_chart hz'_pd) heq_s
    subst hzz'
    have : ‖z‖ ≤ 1 - η / 8 := mem_closedBall_zero_iff.mp hz'_le
    linarith
  · rcases mem_iUnion₂.mp htor with ⟨p, hp, t, ht, rfl⟩
    obtain ⟨x, hx_circ, hzx, -⟩ := r.sites.exists_circle_coordinates hp hz_pd.2 ht heq_s
    have hnorm_x : ‖x‖ = 1 := mem_unitCircleSet.mp hx_circ
    have hdist : ‖z - p.center‖ = p.radius := by
      rw [hzx]; change ‖(p.center + p.radius • x) - p.center‖ = p.radius
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le, hnorm_x, mul_one]
    have htri : ‖z‖ ≤ ‖z - p.center‖ + ‖p.center‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - p.center) p.center
    linarith [hη_sites p hp, p.radius_pos]

set_option maxHeartbeats 1800000 in
/-- **Unified Embedded `FramedSurface` Contraction (`.first` OR `.second`)**:
Given ANY `S : FramedSurface`, a chosen factor `fac : TorusFactor` (`.first` or `.second`) whose
outlets are untwisted (`∀ p, S.outletRotation (p, fac) = 1`), and pairwise-disjoint embedded outlet
disks `D_o p` inside open rooms `U_mod p` avoiding `S.image`, contracts `S` via
`p1bStep3_asymContract_embedded_4d` (when `fac = .first`) or `p1bStep3_asymContractB_embedded_4d`
(when `fac = .second`) and glues via `p1bStep3_polarCollar_rightInv_glue` into a globally embedded
model disk `D_parent` spanning `g.chart` inside `U_priv`! Handles `S.sites.sites = ∅` directly. -/
theorem p1bStep3_uniDual_framedSurface_embedded_modelDisk
    (S : FramedSurface) (fac : TorusFactor)
    (hUntwisted : ∀ p : S.sites.sites, S.outletRotation (p, fac) = 1)
    (g : FramedCircle)
    (hg_germ : SameBoundaryGerm S.attachingBoundary.chart g.chart)
    (D_o : S.sites.sites → ambientSelfMap)
    (U_mod : S.sites.sites → Set complexTwoSpace)
    (hD_dif : ∀ p, DiffeoOn (D_o p) (zeroSlice closedUnitDisk))
    (hD_germ : ∀ p, SameBoundaryGerm (D_o p) (S.outgoingBoundary (p, fac)).chart)
    (hU_open : ∀ p, IsOpen (U_mod p))
    (hU_disk : ∀ p, D_o p '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod p)
    (hU_avoid : ∀ p, Disjoint (U_mod p) S.image)
    (hU_pair : Pairwise fun p₁ p₂ => Disjoint (U_mod p₁) (U_mod p₂))
    {U_priv : Set complexTwoSpace} (hUpriv_open : IsOpen U_priv)
    (hS_in_priv : S.interiorImage ⊆ U_priv)
    (hD_in_priv : ∀ p, D_o p '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv)
    {δ_col : ℝ} (hδcol_pos : 0 < δ_col)
    (hcol_in_priv : g.chart '' ({z : ℂ | 1 - δ_col ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ball (0 : ℂ) δ_col) ⊆ U_priv) :
    ∃ D_parent : ambientSelfMap,
      DiffeoOn D_parent (zeroSlice closedUnitDisk) ∧
      SameBoundaryGerm D_parent g.chart ∧
      D_parent '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv := by
  classical
  by_cases hne : S.sites.sites.Nonempty
  · obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta S.sites
    obtain ⟨O_g0, hOg0_open, hatt_Og0, hOg0_emb⟩ := g.diffeoOn.embeddingOn.extends_to_open isCompact_attachingCircle
    let O_g : Set complexTwoSpace := {x ∈ O_g0 | LocalDiffeoAt g.chart x}
    have hOg_open : IsOpen O_g := by
      rw [isOpen_iff_mem_nhds]; intro x hx
      filter_upwards [hOg0_open.mem_nhds hx.1, hx.2.near] with y hy hld
      exact ⟨hy, hld⟩
    have hatt_Og : attachingCircle ⊆ O_g := fun x hx => ⟨hatt_Og0 hx, g.diffeoOn.localDiffeoAt x hx⟩
    have hOg_inj : InjOn g.chart O_g := hOg0_emb.injOn.mono fun _ h => h.1
    obtain ⟨V_eq, hVeq_open, hatt_Veq, hVeq⟩ := _root_.mem_nhdsSet_iff_exists.mp hg_germ
    obtain ⟨ε_g, hεg_pos, hεg_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open
      (hOg_open.inter hVeq_open) (subset_inter hatt_Og hatt_Veq)
    let δ_g : ℝ := min (δ_col / 8) (min (ε_g / 8) (1 / 16))
    have hδg_pos : 0 < δ_g := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hAnn_sub : closedUnitAnnulus (1 - 4 * δ_g) ×ˢ closedBall (0 : ℂ) (4 * δ_g) ⊆ O_g ∩ V_eq := by
      rintro ⟨z, w⟩ ⟨⟨hlo, hhi⟩, hw⟩
      have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
      have hdist1 : dist z (radialDirection z).val = |‖z‖ - 1| := by
        rw [dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
      refine hεg_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection z).val, 0),
        attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
      rw [Prod.dist_eq, hdist1, dist_zero_right, abs_of_nonpos (by linarith)]
      have hδ_ε : δ_g ≤ ε_g / 8 := (min_le_right _ _).trans (min_le_left _ _)
      exact max_lt (by linarith) (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) (by linarith))
    have hg_ann_eq : ∀ p ∈ closedUnitAnnulus (1 - 4 * δ_g) ×ˢ closedBall (0 : ℂ) (4 * δ_g),
        S.attachingBoundary.chart p = g.chart p := fun p hp => hVeq (hAnn_sub hp).2
    let η : ℝ := min (η₀ / 2) (2 * δ_g)
    have hη0 : 0 < η := lt_min (by positivity) (by positivity)
    have hη1 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hη_sites : ∀ p ∈ S.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
      fun p hp => by have : η ≤ η₀ / 2 := min_le_left _ _; linarith [hη₀_sites p hp]
    have hη_δg : η ≤ 2 * δ_g := min_le_right _ _
    have hδg_col : δ_g ≤ δ_col / 8 := min_le_left _ _
    let K_s0 : Set complexTwoSpace := S.chart '' ((S.sites.planeInclusion ''
          (S.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ S.sites.sites, S.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
    let R_half : Set complexTwoSpace := g.chart '' (closedUnitAnnulus (1 - η / 16) ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hRhalf_eq : R_half = S.attachingBoundary.chart '' (closedUnitAnnulus (1 - η / 16) ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
      ext y; constructor <;> rintro ⟨⟨z, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩
      · have hw0 : w = 0 := hw; subst hw0
        refine ⟨(z, 0), ⟨⟨hlo, hhi⟩, rfl⟩, hg_ann_eq (z, 0) ⟨⟨by linarith, hhi⟩, by simp [hδg_pos.le]⟩⟩
      · have hw0 : w = 0 := hw; subst hw0
        refine ⟨(z, 0), ⟨⟨hlo, hhi⟩, rfl⟩, (hg_ann_eq (z, 0) ⟨⟨by linarith, hhi⟩, by simp [hδg_pos.le]⟩).symm⟩
    obtain ⟨hRhalf_sub_img, hKs0_disj_R⟩ := uniDual_annulus_mem_image_disj_innerCore S hη0 hη1 hη_sites
    rw [← hRhalf_eq] at hRhalf_sub_img hKs0_disj_R
    have hRhalf_cpt : IsCompact R_half := by
      have hcl : IsCompact (closedUnitAnnulus (1 - η / 16) ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
        (IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1)
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          (fun z hz => mem_closedBall_zero_iff.mpr hz.2)).prod isCompact_singleton
      refine hcl.image_of_continuousOn fun p hp => ?_
      exact (hAnn_sub ⟨⟨by linarith [hp.1.1], hp.1.2⟩, by rw [show p.2 = 0 from hp.2]; simp [hδg_pos.le]⟩).1.2.smoothAt.continuousAt.continuousWithinAt
    obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
      p1bStep3_oai_surface_innerCore_compact S hη0 hη1 hη_sites
    let O_v : Set complexTwoSpace := U_priv \ R_half
    have hOv_open : IsOpen O_v := hUpriv_open.sdiff hRhalf_cpt.isClosed
    have hKs0_sub_Ov : K_s0 ⊆ O_v := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hnot_bdy : S.chart (s, 0) ∉ S.attachingBoundary.support :=
        Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩
      exact ⟨hS_in_priv ⟨⟨s, hKs_sub hs, rfl⟩, hnot_bdy⟩,
        Set.disjoint_left.mp hKs0_disj_R ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩
    have hCLE_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (⇑complexTwoToEuc4CLE_A8) univ :=
      complexTwoToEuc4CLE_A8.contDiff.contMDiff.contMDiffOn
    have hCLE_bij : ∀ y ∈ (univ : Set complexTwoSpace),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (complexTwoToEuc4CLE_A8 y) ∘ ⇑complexTwoToEuc4CLE_A8) y) := fun y _ => by
      change Function.Bijective (fderiv ℝ (⇑complexTwoToEuc4CLE_A8.toContinuousLinearMap) y)
      rw [complexTwoToEuc4CLE_A8.toContinuousLinearMap.fderiv]
      exact complexTwoToEuc4CLE_A8.bijective
    obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
      p1bStep3_oaiStage_to_smoothModelSurface (K := (∅ : Set Euc4)) S hne
        isOpen_univ hCLE_cd hCLE_bij complexTwoToEuc4CLE_A8.injective.injOn (subset_univ _)
        (disjoint_empty _) hη0 hη1 hη_sites
    obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
    obtain ⟨ρ_V, hρV_pos, hρV_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube S isOpen_univ (subset_univ _)
        hKs_cpt hKs_sub hOv_open hKs0_sub_Ov
    let η_c : ℝ := min (1 / 4 : ℝ) (min (ρ_tube / 2) (4 * ρ_V))
    have hηc0 : 0 < η_c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hηc1 : η_c < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hηc_tube : η_c ≤ ρ_tube / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hηc_V : η_c ≤ 4 * ρ_V := (min_le_right _ _).trans (min_le_right _ _)
    let K_cl : S.sites.sites → Set complexTwoSpace := fun p => D_o p '' zeroSlice closedUnitDisk
    have hOut_in_Ks0 : ∀ p : S.sites.sites, (S.outgoingBoundary (p, fac)).support ⊆ K_s0 := by
      rintro p _ ⟨w, hw, rfl⟩
      obtain ⟨hw1, hw2⟩ := attachingCircle_iff.mp hw
      rw [S.outgoingBoundary_eq, hUntwisted p]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
      let θw : unitCircle := ⟨w.1, mem_sphere_zero_iff_norm.mpr hw1⟩
      have hrad_eq : radialDirection w.1 = θw := by
        apply Subtype.ext; have hsc := scale_radialDirection w.1; rw [hw1, one_smul] at hsc; exact hsc
      refine ⟨(S.sites.torusInclusion p.1 (fac.coordinateCircle θw), 0),
        ⟨Or.inr (mem_iUnion₂.mpr ⟨p.1, p.2, _, axes_subset_puncturedTorus (coordinateCircle_axes fac θw), rfl⟩), rfl⟩, ?_⟩
      congr 1; apply Prod.ext
      · simp only [TorusFactor.outletCoordinates, TorusFactor.coordinateCircle, hrad_eq, hw2,
          Complex.zero_re, circleParam_zero, Prod.map_apply]
      · simp only [TorusFactor.outletCoordinates, hw1, sub_self, hw2, Complex.zero_im, Prod.map_apply, id_eq]
        cases fac <;> simp only [TorusFactor.signedDistance, neg_zero, toComplex] <;>
          exact (show Complex.equivRealProdCLM.symm (0 : ℝ × ℝ) = 0 from map_zero _).symm
    have hOut_in_img : ∀ p : S.sites.sites, (S.outgoingBoundary (p, fac)).support ⊆ S.image := fun p =>
      (S.outgoingBoundary_subset_interior (p, fac)).trans sdiff_subset
    have hKcl_split : ∀ p : S.sites.sites, K_cl p ⊆ U_mod p ∪ (S.outgoingBoundary (p, fac)).support := by
      rintro p _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
      · exact Or.inl (hU_disk p ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩)
      · exact Or.inr ⟨(z, 0), attachingCircle_iff.mpr ⟨heq, rfl⟩,
          (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (hD_germ p) (z, 0) (attachingCircle_iff.mpr ⟨heq, rfl⟩))).symm⟩
    have hOut_pw : Pairwise fun p₁ p₂ : S.sites.sites =>
        Disjoint (S.outgoingBoundary (p₁, fac)).support (S.outgoingBoundary (p₂, fac)).support := by
      intro p₁ p₂ hne'
      rw [Set.disjoint_left]
      rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
      obtain ⟨h11, h12⟩ := attachingCircle_iff.mp hw₁
      obtain ⟨h21, h22⟩ := attachingCircle_iff.mp hw₂
      rw [S.outgoingBoundary_eq, hUntwisted p₂, S.outgoingBoundary_eq, hUntwisted p₁] at hEq
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hEq
      have hrad1 : radialDirection w₁.1 = ⟨w₁.1, mem_sphere_zero_iff_norm.mpr h11⟩ := by
        apply Subtype.ext; have hsc := scale_radialDirection w₁.1; rw [h11, one_smul] at hsc; exact hsc
      have hrad2 : radialDirection w₂.1 = ⟨w₂.1, mem_sphere_zero_iff_norm.mpr h21⟩ := by
        apply Subtype.ext; have hsc := scale_radialDirection w₂.1; rw [h21, one_smul] at hsc; exact hsc
      have ht1_pt : (fac.outletCoordinates w₁).1 ∈ puncturedTorus := by
        simpa [TorusFactor.outletCoordinates, h12, TorusFactor.coordinateCircle, hrad1] using
          axes_subset_puncturedTorus (coordinateCircle_axes fac ⟨w₁.1, mem_sphere_zero_iff_norm.mpr h11⟩)
      have ht2_pt : (fac.outletCoordinates w₂).1 ∈ puncturedTorus := by
        simpa [TorusFactor.outletCoordinates, h22, TorusFactor.coordinateCircle, hrad2] using
          axes_subset_puncturedTorus (coordinateCircle_axes fac ⟨w₂.1, mem_sphere_zero_iff_norm.mpr h21⟩)
      have hzero1 : (S.sites.torusInclusion p₁.1 (fac.outletCoordinates w₁).1,
          (fac.outletCoordinates w₁).2) ∈ S.sites.zeroSection := by
        refine ⟨S.sites.torus_mem_surface p₁.2 _ ht1_pt, ?_⟩
        simp only [TorusFactor.outletCoordinates, h11, sub_self, h12, Complex.zero_im]
        cases fac <;> simp only [TorusFactor.signedDistance, neg_zero, toComplex] <;> exact map_zero _
      have hzero2 : (S.sites.torusInclusion p₂.1 (fac.outletCoordinates w₂).1,
          (fac.outletCoordinates w₂).2) ∈ S.sites.zeroSection := by
        refine ⟨S.sites.torus_mem_surface p₂.2 _ ht2_pt, ?_⟩
        simp only [TorusFactor.outletCoordinates, h21, sub_self, h22, Complex.zero_im]
        cases fac <;> simp only [TorusFactor.signedDistance, neg_zero, toComplex] <;> exact map_zero _
      have hpeq := (S.sites.torusInclusion_eq p₂.2 p₁.2
        (puncturedTorus_subset_chart ht2_pt) (puncturedTorus_subset_chart ht1_pt)
        (congrArg Prod.fst (S.diffeoOn.injOn hzero2 hzero1 hEq))).1
      exact hne' (Subtype.ext hpeq.symm)
    have hKcl_cpt : ∀ p : S.sites.sites, IsCompact (K_cl p) := fun p =>
      (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn (hD_dif p).cont
    have hKcl_disj_R : ∀ p : S.sites.sites, Disjoint (K_cl p) R_half := fun p =>
      (Disjoint.union_left ((hU_avoid p).mono_right hRhalf_sub_img)
        (hKs0_disj_R.mono_left (hOut_in_Ks0 p))).mono_left (hKcl_split p)
    have hKcl_pw : Pairwise fun p₁ p₂ : S.sites.sites => Disjoint (K_cl p₁) (K_cl p₂) := fun p₁ p₂ hne' =>
      (Disjoint.union_left
        (Disjoint.union_right (hU_pair hne') ((hU_avoid p₁).mono_right (hOut_in_img p₂)))
        (Disjoint.union_right ((hU_avoid p₂).mono_right (hOut_in_img p₁)).symm
          (hOut_pw hne'))).mono (hKcl_split p₁) (hKcl_split p₂)
    obtain ⟨O_D, hOD_open, hKcl_OD, hOD_disj_R, hOD_pw⟩ :=
      exists_separated_open_nbhds_of_closure_disjoint_A8 hRhalf_cpt.isClosed K_cl hKcl_disj_R
        (fun p₁ p₂ hne' => by rw [(hKcl_cpt p₁).isClosed.closure_eq]; exact hKcl_pw hne')
    have hOut_prep : ∀ p : S.sites.sites, ∃ (ρ_o ρ_sep_o : ℝ) (O_in_o : Set complexTwoSpace),
        0 < ρ_o ∧ 0 < ρ_sep_o ∧ IsOpen O_in_o ∧ O_in_o ⊆ U_priv ∧
        Disjoint O_in_o (S.chart '' (S.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o))) ∧
        (∀ q : complexTwoSpace, ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 2 * ρ_o → D_o p q ∈ O_D p) ∧
        (∀ (ρ_c : ℝ), 0 < ρ_c → ρ_c < ρ_o →
          ∀ {b_c : FramedDiskBoundary Euc4 (∅ : Set Euc4)} {TW_c : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW_c) (_hTW_bij : ∀ z, Function.Bijective (fderiv ℝ TW_c z))
            (_hTW_inj : Function.Injective TW_c)
            (_hTW_norm : ∀ z, ‖(euc4ToEuc2Prod (TW_c z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z, (euc4ToEuc2Prod (TW_c z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η_c / 2 → TW_c z = z)
            {sgn_c : ℝ} (_hsgn : |sgn_c| = 1),
            (∀ q : attachingRegion,
              b_c.map q = complexTwoToEuc4CLE_A8 ((S.outgoingBoundary (p, fac)).chart
                (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 q.1))))) →
            ∃ CC : SmoothCap4D b_c,
              Function.Injective CC.disc.framing ∧
              (∀ q : StandardHandle, CC.disc.framing q =
                complexTwoToEuc4CLE_A8 (D_o p (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 q))))) ∧
              (∀ q : StandardHandle, (q.1 : Euc2) ∈ OpenD2 →
                D_o p (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 q))) ∈ O_in_o ∨
                (1 - η_c / 8 ≤ ‖(q.1 : Euc2)‖ ∧
                  D_o p (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 q))) =
                    (S.outgoingBoundary (p, fac)).chart (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 q)))))) := by
      intro p
      obtain ⟨V_do, hVdo_open, hatt_Vdo, hVdo_eq⟩ := _root_.mem_nhdsSet_iff_exists.mp (hD_germ p)
      obtain ⟨ε_do, hεdo_pos, hεdo_thick⟩ :=
        isCompact_attachingCircle.exists_thickening_subset_open hVdo_open hatt_Vdo
      let δ_do : ℝ := min (η_c / 16) (ε_do / 8)
      have hδdo_pos : 0 < δ_do := lt_min (by positivity) (by positivity)
      let K_in_o : Set complexTwoSpace := D_o p '' (closedBall (0 : ℂ) (1 - δ_do) ×ˢ ({(0 : ℂ)} : Set ℂ))
      have hKino_cpt : IsCompact K_in_o :=
        ((isCompact_closedBall _ _).prod isCompact_singleton).image_of_continuousOn
          ((hD_dif p).cont.mono fun ⟨z, w⟩ ⟨hz, hw⟩ =>
            ⟨mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)), hw⟩)
      have hKino_sub : K_in_o ⊆ U_priv ∩ U_mod p := by
        rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        have hlt : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
        exact ⟨hD_in_priv p ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩,
          hU_disk p ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩⟩
      obtain ⟨O_in_o, hOino_open, hKino_Oin, hOino_cl_cpt, hOino_cl_sub⟩ :=
        p1bStep3_compact_sub_open_closure hKino_cpt (hUpriv_open.inter (hU_open p)) hKino_sub
      have hDisj_surf : Disjoint (closure O_in_o) S.image :=
        (hU_avoid p).mono_left (hOino_cl_sub.trans inter_subset_right)
      obtain ⟨ρ_sep_o, hρsep_pos, hsep_sub⟩ :=
        p1bStep3_oai_open_contains_surfaceSliceTube S isOpen_univ (subset_univ _)
          S.sites.isCompact_surface Subset.rfl hOino_cl_cpt.isClosed.isOpen_compl
          (fun x hx => Set.disjoint_right.mp hDisj_surf (by
            rcases hx with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact ⟨s, hs, rfl⟩))
      obtain ⟨O_d0, hOd0_open, hKd_Od0, _⟩ := (hD_dif p).embeddingOn.extends_to_open
        (isCompact_closedUnitDisk.prod isCompact_singleton)
      let O_ds : Set complexTwoSpace := {x ∈ O_d0 | LocalDiffeoAt (D_o p) x}
      have hOds_open : IsOpen O_ds := by
        rw [isOpen_iff_mem_nhds]; intro x hx
        filter_upwards [hOd0_open.mem_nhds hx.1, hx.2.near] with y hy hld; exact ⟨hy, hld⟩
      have hD_cont : ContinuousOn (D_o p) O_ds := fun x hx => hx.2.smoothAt.continuousAt.continuousWithinAt
      have hKd_sub_OD : zeroSlice closedUnitDisk ⊆ O_ds ∩ D_o p ⁻¹' O_D p := fun x hx =>
        ⟨⟨hKd_Od0 hx, (hD_dif p).localDiffeoAt x hx⟩, hKcl_OD p ⟨x, hx, rfl⟩⟩
      obtain ⟨r_OD, hrOD_pos, hrOD_thick⟩ := (isCompact_closedUnitDisk.prod isCompact_singleton).exists_thickening_subset_open
        (hD_cont.isOpen_inter_preimage hOds_open (hOD_open p)) hKd_sub_OD
      have hKdo_sub_Oin : closedBall (0 : ℂ) (1 - δ_do) ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ O_ds ∩ D_o p ⁻¹' O_in_o := fun x hx => by
        have hx0 : x ∈ zeroSlice closedUnitDisk := ⟨mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hx.1).trans (by linarith)), hx.2⟩
        exact ⟨⟨hKd_Od0 hx0, (hD_dif p).localDiffeoAt x hx0⟩, hKino_Oin ⟨x, hx, rfl⟩⟩
      obtain ⟨r_in, hrin_pos, hrin_thick⟩ := ((isCompact_closedBall (0 : ℂ) (1 - δ_do)).prod isCompact_singleton).exists_thickening_subset_open
        (hD_cont.isOpen_inter_preimage hOds_open hOino_open) hKdo_sub_Oin
      obtain ⟨ρ_cap, hρcap_pos, hCap⟩ := p1bStep3_embeddedDisk_to_smoothCap (S.outgoingBoundary (p, fac)) (D_o p)
        (hD_dif p) (hD_germ p) (hUpriv_open.inter (hU_open p))
        (fun x hx => ⟨hD_in_priv p hx, hU_disk p hx⟩) hηc0 hηc1
      let ρ_o : ℝ := min ρ_cap (min (r_OD / 4) (min (r_in / 4) (min (δ_do / 4) ((1 - η_c / 2) / 2))))
      have hρo_pos : 0 < ρ_o :=
        lt_min hρcap_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by linarith))))
      refine ⟨ρ_o, ρ_sep_o, O_in_o, hρo_pos, hρsep_pos, hOino_open, subset_closure.trans (hOino_cl_sub.trans inter_subset_left), ?_, ?_, ?_⟩
      · rw [Set.disjoint_left]; intro x hxO hxS; exact hsep_sub hxS (subset_closure hxO)
      · intro q hq1 hq2
        have hlt : 2 * ρ_o < r_OD := by
          have : ρ_o ≤ r_OD / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
        exact (hrOD_thick (Metric.mem_thickening_iff.mpr ⟨(q.1, 0), ⟨mem_closedUnitDisk_iff.mpr hq1, rfl⟩, by
          rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]; linarith⟩)).2
      · intro ρ_c hρc0 hρc_lt b_c TW_c hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn_c hsgn hb_c
        obtain ⟨CC, hCC_inj, hCC_eq, _⟩ := hCap ρ_c hρc0 (lt_of_lt_of_le hρc_lt (min_le_left _ _))
          hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_c
        refine ⟨CC, hCC_inj, hCC_eq, fun q _ => ?_⟩
        have hu_le : ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 q))).1‖ ≤ 1 := by
          rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2
        have hv_le : ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 q))).2‖ ≤ 1 := by
          rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2
        have hρc_rad : ρ_c < (1 - η_c / 2) / 2 := lt_of_lt_of_le hρc_lt
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        have hbd := p1bStep3_polarCollarMap_handle_bounds hηc0 (by linarith) hρc0 hsgn hρc_rad hu_le hv_le
        set w_pol := p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 q))
        have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_c sgn_c
            (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW_c (handleToEuc4 q))).1, (euc4ToEuc2Prod (TW_c (handleToEuc4 q))).2)) := by
          simp [w_pol, euc2ProdToEuc4_euc4ToEuc2Prod]
        have hw2 : ‖w_pol.2‖ ≤ 2 * ρ_c := by rw [hw_eq]; exact hbd.2.1
        by_cases hlt : ‖(q.1 : Euc2)‖ ≤ 1 - δ_do
        · left
          have hw1 : ‖w_pol.1‖ ≤ 1 - δ_do := by
            rw [hw_eq]; exact hbd.1.trans (by rw [hTW_norm]; simpa [handleToEuc4] using hlt)
          have hrin : 2 * ρ_c < r_in := by
            have : ρ_o ≤ r_in / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
          exact (hrin_thick (Metric.mem_thickening_iff.mpr ⟨(w_pol.1, 0), ⟨mem_closedBall_zero_iff.mpr hw1, rfl⟩, by
            rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]; linarith⟩)).2
        · push Not at hlt
          right
          have hδ_η : δ_do ≤ η_c / 16 := min_le_left _ _
          have hδ_ε : δ_do ≤ ε_do / 8 := min_le_right _ _
          have hρc_δ : ρ_c < δ_do / 4 := lt_of_lt_of_le hρc_lt
            ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          refine ⟨by linarith, hVdo_eq (hεdo_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w_pol.1).val, 0),
            attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, ?_⟩))⟩
          have hu_gt : 1 - η_c / 2 < ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 q))).1‖ := by
            rw [hTW_norm]; simpa [handleToEuc4] using (by linarith : 1 - η_c / 2 < ‖(q.1 : Euc2)‖)
          have hw1_ge : 1 - δ_do - ρ_c ≤ ‖w_pol.1‖ := by
            dsimp only [w_pol]; rw [p1bStep3_polarCollarMap_eq_outer hu_gt]
            have hch := p1bStep3_collarChi_mem_Icc η_c ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 q))).1‖
            have hcos := Real.cos_le_one ((euc4ToEuc2Prod (TW_c (handleToEuc4 q))).2 1 / 8)
            have hprod : p1bStep3_collarChi η_c ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 q))).1‖ *
                Real.cos ((euc4ToEuc2Prod (TW_c (handleToEuc4 q))).2 1 / 8) ≤ 1 := by
              nlinarith [hch.1, hch.2, hcos]
            have hpos_r : 0 < ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 q))).1‖ -
                ρ_c * p1bStep3_collarChi η_c ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 q))).1‖ *
                  Real.cos ((euc4ToEuc2Prod (TW_c (handleToEuc4 q))).2 1 / 8) := by nlinarith [hprod]
            dsimp only [p1bStep3_radNorm2D]
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
              LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
            have hnorm_gt : 1 - δ_do < ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 q))).1‖ := by
              rw [hTW_norm]; simpa [handleToEuc4] using hlt
            nlinarith [hprod]
          have hw1_le : ‖w_pol.1‖ ≤ 1 := by rw [hw_eq]; exact hbd.1.trans hu_le
          have hdist1 : dist w_pol.1 (radialDirection w_pol.1).val = |‖w_pol.1‖ - 1| := by
            rw [dist_eq_norm]
            have hsub : w_pol.1 - (radialDirection w_pol.1).val = (‖w_pol.1‖ - 1) • (radialDirection w_pol.1).val := by
              rw [sub_smul, one_smul, scale_radialDirection]
            rw [hsub, norm_smul, Real.norm_eq_abs, unitSphere.unit _, mul_one]
          rw [Prod.dist_eq, hdist1, dist_zero_right, abs_of_nonpos (by linarith)]
          exact max_lt (by linarith) (by linarith)
    choose ρ_o ρ_sep_o O_in_o hρo_pos hρsep_pos hOino_open hOino_priv hOino_disj hDo_OD hRep using hOut_prep
    obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
    let _instS : Fintype S.sites.sites := S.sites.finite.fintype
    let R_all : Finset ℝ :=
      insert ρ_surf (insert ρ_V (insert (4 * δ_pt) (insert (ρ_tube / 2)
        (insert (η / 32) (insert (1 / (4 * C_η)) (insert (1 / (2 * Real.pi)) (insert (4 * (1 - η_c / 8))
          ((Finset.univ.image fun p : S.sites.sites => 8 * ρ_o p) ∪
           (Finset.univ.image fun p : S.sites.sites => ρ_sep_o p)))))))))
    have hRne : R_all.Nonempty := Finset.insert_nonempty _ _
    have hmin_pos : 0 < R_all.min' hRne := by
      rw [Finset.lt_min'_iff]; intro x hx
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact hρsurf_pos
      · exact hρV_pos
      · positivity
      · positivity
      · positivity
      · positivity
      · positivity
      · linarith
      · linarith [hρo_pos p]
      · exact hρsep_pos p
    let ρ_base : ℝ := (R_all.min' hRne) / 2
    have hρ0 : 0 < ρ_base := half_pos hmin_pos
    have hρ_lt_min : ρ_base < R_all.min' hRne := half_lt_self hmin_pos
    have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_V : ρ_base < ρ_V := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_pt : ρ_base < 4 * δ_pt := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_η32 : ρ_base < η / 32 := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_Cη : ρ_base * C_η ≤ 1 / 4 := by
      have h1 : ρ_base < 1 / (4 * C_η) := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
      have h2 := mul_le_mul_of_nonneg_right h1.le hC_pos.le
      rwa [show (1 / (4 * C_η)) * C_η = 1 / 4 by field_simp [hC_pos.ne']] at h2
    have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_rad : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_o : ∀ p : S.sites.sites, ρ_base / 8 < ρ_o p := fun p => by
      have h1 : ρ_base < 8 * ρ_o p := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by
        simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))))))))))
      linarith
    have hρ_sep : ∀ p : S.sites.sites, ρ_base < ρ_sep_o p := fun p =>
      lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by
        simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, rfl⟩))))))))))
    have hPol_in_ann : ∀ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ →
        p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p) ∈
          closedUnitAnnulus (1 - 4 * δ_g) ×ˢ closedBall (0 : ℂ) (4 * δ_g) ∧
        ‖(p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p)).1‖ < 1 ∧
        ‖(p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by
      intro p hge
      have hu_gt : 1 - η / 2 < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      have hu_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by
        simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
      have hv_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
        simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      have hv1_le : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)).trans hv_le
      have hcos_ge : 1 / 2 < Real.cos ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8) := by
        have h1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8| < Real.pi / 3 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.pi_gt_three]
        have h2 : Real.cos (Real.pi / 3) < Real.cos ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8) := by
          rw [← Real.cos_abs ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8)]
          exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ h1
        rwa [Real.cos_pi_div_three] at h2
      have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 (by norm_num : |(1 : ℝ)| = 1)
        (by linarith) hu_le hv_le
      have hpol_eq : p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p) =
          p1bStep3_polarCollarMap η ρ_base 1 (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
            (euc4ToEuc2Prod (handleToEuc4 p)).2)) := by simp [euc2ProdToEuc4_euc4ToEuc2Prod]
      have hw_le : ‖(p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by
        rw [hpol_eq]; exact hbd.2.1
      have hnorm1 : ‖(p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p)).1‖ =
          ‖(p.1 : Euc2)‖ - ρ_base * Real.cos ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8) := by
        rw [p1bStep3_polarCollarMap_eq_outer hu_gt]
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_collarChi_one hη0 hge,
          mul_one, p1bStep3_radNorm2D]
        have hpos_r : 0 < ‖(p.1 : Euc2)‖ - ρ_base * Real.cos ((p.2 : Euc2) 1 / 8) := by
          nlinarith [Real.cos_le_one ((p.2 : Euc2) 1 / 8)]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
          LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
      have hcos_le1 : Real.cos ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8) ≤ 1 := Real.cos_le_one _
      refine ⟨⟨⟨by rw [hnorm1]; nlinarith, by rw [hnorm1]; nlinarith [mem_closedBall_zero_iff.mp p.1.2]⟩,
        mem_closedBall_zero_iff.mpr (by linarith)⟩, by rw [hnorm1]; nlinarith [mem_closedBall_zero_iff.mp p.1.2], hw_le⟩
    obtain ⟨_, hpol_cd, _, hpol_inj⟩ :=
      p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 (by norm_num : |(1 : ℝ)| = 1)
        hC_pos hC_bd hρ_Cη (by linarith)
    let b_fn : attachingRegion → Euc4 := fun p =>
      complexTwoToEuc4CLE_A8 (g.chart (p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1)))
    have hb_cont : Continuous b_fn := by
      refine complexTwoToEuc4CLE_A8.continuous.comp ?_
      have hcont_g : ContinuousOn g.chart O_g := fun x hx => hx.2.smoothAt.continuousAt.continuousWithinAt
      have hpol_c : Continuous (fun p : attachingRegion => p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1)) := by
        refine hpol_cd.continuousOn.comp_continuous (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p => ?_
        have h1 : |(p.1.2 : Euc2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
        show |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| < 3 / 2
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      exact hcont_g.comp_continuous hpol_c fun p =>
        (hAnn_sub (hPol_in_ann p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1).1
    have hb_inj : Function.Injective b_fn := fun p₁ p₂ hEq => by
      have h1 := hOg_inj
        (hAnn_sub (hPol_in_ann p₁.1 (by rw [mem_sphere_zero_iff_norm.mp p₁.2]; linarith)).1).1
        (hAnn_sub (hPol_in_ann p₂.1 (by rw [mem_sphere_zero_iff_norm.mp p₂.2]; linarith)).1).1
        (complexTwoToEuc4CLE_A8.injective hEq)
      have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p₁.1)).2 1| ≤ 3 / 2 := by
        have h : |(p₁.1.2 : Euc2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p₁.1.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p₁.1.2.2)
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      have hv2 : |(euc4ToEuc2Prod (handleToEuc4 p₂.1)).2 1| ≤ 3 / 2 := by
        have h : |(p₂.1.2 : Euc2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p₂.1.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p₂.1.2.2)
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      exact Subtype.ext (isEmbedding_handleToEuc4.injective (hpol_inj hv1 hv2 h1))
    have : CompactSpace attachingRegion := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact isCompact_iff_compactSpace.mp
        (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
    let b : FramedDiskBoundary Euc4 (∅ : Set Euc4) :=
      ⟨b_fn, hb_cont.isClosedEmbedding hb_inj |>.isEmbedding, disjoint_empty _⟩
    have hb_match_S : ∀ p : attachingRegion,
        b.map p = complexTwoToEuc4CLE_A8 (S.attachingBoundary.chart
          (p1bStep3_polarCollarMap η ρ_base 1 (id (handleToEuc4 p.1)))) := fun p => by
      dsimp only [b, b_fn, id_eq]
      rw [hg_ann_eq _ (hPol_in_ann p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1]
    obtain ⟨e, S₆, hG, _, hS₆_tube, hS₆_twoZone, hS₆_torSub, hS₆_torNorm, hS₆_basis, _, hS₆_col, _⟩ :=
      hSurf ρ_base hρ0 hρ_surf contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
        Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        (by norm_num : |(1 : ℝ)| = 1) hb_match_S
    let ρ_tor : ℝ := ρ_base / 8
    let lam_tor : ℝ := 2 * Real.pi * ρ_tor
    have hρtor_pos : 0 < ρ_tor := by positivity
    have hlam0 : 0 < lam_tor := by positivity
    have hlam1 : lam_tor ≤ 1 := by
      dsimp only [lam_tor, ρ_tor]
      have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      rw [show 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 by field_simp [Real.pi_ne_zero]] at h1; linarith
    obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
    let TW_next : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
    obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
      p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
    let siteOf : Fin S₆.toThickened.genus → S.sites.sites := fun j => e (j.cast hG)
    let sgn_fac : ℝ := match fac with | .first => 1 | .second => -1
    have hsgn_fac : |sgn_fac| = 1 := by cases fac <;> norm_num [sgn_fac]
    have hOutChart_eq : ∀ j : Fin S₆.toThickened.genus,
        (S.outgoingBoundary (siteOf j, fac)).chart =
          S.chart ∘ S.sites.outletChart (siteOf j).1 fac 1 := fun j => by
      rw [S.outgoingBoundary_eq, hUntwisted (siteOf j)]
    let basisOf : Fin S₆.toThickened.genus → FramedDiskBoundary Euc4 (∅ : Set Euc4) :=
      match fac with
      | .first => S₆.toThickened.basisA
      | .second => S₆.toThickened.basisB
    have hCC_ex : ∀ j : Fin S₆.toThickened.genus, ∃ CC : SmoothCap4D (basisOf j),
        Function.Injective CC.disc.framing ∧
        Set.range CC.disc.framing ⊆ complexTwoToEuc4CLE_A8 '' O_D (siteOf j) ∧
        CC.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ complexTwoToEuc4CLE_A8 '' U_priv ∧
        Disjoint (CC.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S₆.toThickened.thickening := by
      intro j
      have hb_match : ∀ p : attachingRegion,
          (basisOf j).map p =
            complexTwoToEuc4CLE_A8 ((S.outgoingBoundary (siteOf j, fac)).chart
              (p1bStep3_polarCollarMap η_c ρ_tor sgn_fac (TW_next (handleToEuc4 p.1)))) := fun p => by
        have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
        cases fac with
        | first =>
            have h1 := (hS₆_basis (j.cast hG) η_c hηc0 p).1
            rw [hcast] at h1
            dsimp only [basisOf, sgn_fac]
            rw [h1, hOutChart_eq j, Function.comp_apply]
            dsimp only [TW_next, lam_tor, ρ_tor, siteOf]
            rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]
        | second =>
            have h1 := (hS₆_basis (j.cast hG) η_c hηc0 p).2
            rw [hcast] at h1
            dsimp only [basisOf, sgn_fac]
            rw [h1, hOutChart_eq j, Function.comp_apply]
            dsimp only [TW_next, lam_tor, ρ_tor, siteOf]
            rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]
      obtain ⟨CC, hCC_inj, hCC_eq, hCC_zone⟩ :=
        hRep (siteOf j) ρ_tor hρtor_pos (hρ_o (siteOf j))
          hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_fac hb_match
      have hCC_col : ∀ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ < 1 →
          let w_pol := p1bStep3_polarCollarMap η_c ρ_tor sgn_fac (TW_next (handleToEuc4 p))
          (fac.outletCoordinates w_pol).1 ∈ puncturedTorus ∧
          ρ_tor < ‖(fac.outletCoordinates w_pol).2‖ ∧
          ‖(fac.outletCoordinates w_pol).2‖ < ρ_tube ∧
          ‖(fac.outletCoordinates w_pol).2‖ ≤ 2 * ρ_V := by
        intro p hge hplt w_pol
        set u_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).1
        set v_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).2
        have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
        have hu_lt : ‖u_t‖ < 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using hplt
        have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hv0 : |v_t 0| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTWn_snd]
          linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 0).trans hp2_le]
        have hv1 : |v_t 1| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTWn_snd]
          linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 1).trans hp2_le]
        have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos hsgn_fac
          (by dsimp [ρ_tor]; linarith) hu_lo hu_lt.le hv0 hv1 fac
        have hexit := p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos hsgn_fac
          (by dsimp [ρ_tor]; linarith) hu_lo hu_lt hv1 fac
        have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor sgn_fac (euc2ProdToEuc4 (u_t, v_t)) := by
          simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [hw_eq]
        refine ⟨hδpt fac _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith)),
          hexit, by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith [hηc_tube],
          by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith [hηc_V]⟩
      refine ⟨CC, hCC_inj, ?_, ?_, ?_⟩
      · rintro _ ⟨p, rfl⟩
        rw [hCC_eq p]
        have hu_le : ‖(euc4ToEuc2Prod (TW_next (handleToEuc4 p))).1‖ ≤ 1 := by
          rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
        have hv_le : ‖(euc4ToEuc2Prod (TW_next (handleToEuc4 p))).2‖ ≤ 1 := by
          rw [hTWn_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hbd := p1bStep3_polarCollarMap_handle_bounds hηc0 (by linarith) hρtor_pos hsgn_fac
          (by dsimp [ρ_tor]; linarith) hu_le hv_le
        have hw_eq : p1bStep3_polarCollarMap η_c ρ_tor sgn_fac (TW_next (handleToEuc4 p)) =
            p1bStep3_polarCollarMap η_c ρ_tor sgn_fac (euc2ProdToEuc4
              ((euc4ToEuc2Prod (TW_next (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).2)) := by
          simp [euc2ProdToEuc4_euc4ToEuc2Prod]
        exact mem_image_of_mem _ (hDo_OD (siteOf j) _ (by rw [hw_eq]; exact hbd.1.trans hu_le)
          (by rw [hw_eq]; have h1 := hbd.2.1; have h2 := hρ_o (siteOf j); dsimp only [ρ_tor] at h1 ⊢; linarith))
      · rintro _ ⟨p, hp, rfl⟩
        rw [hCC_eq p]
        rcases hCC_zone p hp with hOin | ⟨hge, hEq⟩
        · exact mem_image_of_mem _ (hOino_priv (siteOf j) hOin)
        · obtain ⟨ht_mem, _, _, hleV⟩ := hCC_col p hge (mem_ball_zero_iff.mp hp)
          rw [hEq, hOutChart_eq j]
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
          exact mem_image_of_mem _ (hρV_sub ⟨(S.sites.torusInclusion (siteOf j).1
            (fac.outletCoordinates _).1, (fac.outletCoordinates _).2),
            ⟨Or.inr (mem_iUnion₂.mpr ⟨(siteOf j).1, (siteOf j).2, _, ht_mem, rfl⟩),
             mem_closedBall_zero_iff.mpr hleV⟩, rfl⟩).1
      · rw [Set.disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ hSmem
        rw [hCC_eq p] at hSmem
        rcases hCC_zone p hp with hOin | ⟨hge, hEq⟩
        · have hsub_sep : S.chart '' (S.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
              S.chart '' (S.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o (siteOf j))) :=
            image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sep (siteOf j)])))
          have ⟨y, hy, hyeq⟩ := hS₆_tube hSmem
          rw [← complexTwoToEuc4CLE_A8.injective hyeq] at hOin
          exact Set.disjoint_left.mp (hOino_disj (siteOf j)) hOin (hsub_sep hy)
        · obtain ⟨ht_mem, hexit, hz_lt, _⟩ := hCC_col p hge (mem_ball_zero_iff.mp hp)
          rw [hEq, hOutChart_eq j] at hSmem
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hSmem
          have hle_tor := hS₆_torNorm (j.cast hG) (fac.outletCoordinates _).1
            (fac.outletCoordinates _).2 ht_mem hSmem hz_lt
          dsimp only [ρ_tor] at hexit; linarith
    choose C_F hCF_inj hCF_OD hCF_priv hCF_disj using hCC_ex
    have hCF_pw : Pairwise fun j l : Fin S₆.toThickened.genus =>
        Disjoint (Set.range (C_F j).disc.framing) (Set.range (C_F l).disc.framing) := fun j l hne' => by
      have hsite_ne : siteOf j ≠ siteOf l := fun h => hne' (by
        have h2 := e.injective h; exact Fin.ext (by simpa using congrArg Fin.val h2))
      exact ((hOD_pw hsite_ne).image complexTwoToEuc4CLE_A8.injective.injOn (subset_univ _) (subset_univ _)).mono (hCF_OD j) (hCF_OD l)
    have hVamb_open : IsOpen (complexTwoToEuc4CLE_A8 '' O_v) :=
      complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap O_v hOv_open
    have hVamb_tor : ∀ j : Fin S₆.toThickened.genus, S₆.torusMap j '' modelPuncturedTorus4D ⊆ complexTwoToEuc4CLE_A8 '' O_v := fun j =>
      (hS₆_torSub j).trans (image_mono (fun _ ⟨⟨s, w⟩, ⟨hs, hw⟩, hEq⟩ =>
        hEq ▸ hρV_sub ⟨(s, w), ⟨Or.inr hs, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩, rfl⟩))
    have hContract : ∃ (C : SmoothCap4D b) (r_col₁ : ℝ),
        r_col₁ < 1 ∧
        (∀ p : StandardHandle, r_col₁ ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p = S₆.baseMap (handleToEuc4 p)) ∧
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (S₆.toThickened.thickening \ Set.range b.map) ∪
            (⋃ j : Fin S₆.toThickened.genus, (C_F j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
            complexTwoToEuc4CLE_A8 '' O_v ∧
        Function.Injective C.disc.framing := by
      cases fac with
      | first =>
          obtain ⟨C, r_col₁, hrcol₁_lt, hC_base, _, hC_open_sub, hC_inj⟩ :=
            p1bStep3_asymContract_embedded_4d S₆ C_F hCF_disj hCF_pw hCF_inj
              (complexTwoToEuc4CLE_A8 '' O_v) hVamb_open hVamb_tor (disjoint_empty _)
          exact ⟨C, r_col₁, hrcol₁_lt, hC_base, hC_open_sub, hC_inj⟩
      | second =>
          obtain ⟨C, r_col₁, hrcol₁_lt, hC_base, _, hC_open_sub, hC_inj⟩ :=
            p1bStep3_asymContractB_embedded_4d S₆ C_F hCF_disj hCF_pw hCF_inj
              (complexTwoToEuc4CLE_A8 '' O_v) hVamb_open hVamb_tor (disjoint_empty _)
          exact ⟨C, r_col₁, hrcol₁_lt, hC_base, hC_open_sub, hC_inj⟩
    obtain ⟨C, r_col₁, hrcol₁_lt, hC_base, hC_open_sub, hC_inj⟩ := hContract
    obtain ⟨η_col, hηcol_pos, _, hS₆_col_eq⟩ := hS₆_col
    let r_col : ℝ := max r_col₁ (1 - min η_col (η / 8))
    have hrcol_lt : r_col < 1 := max_lt hrcol₁_lt (by linarith [lt_min hηcol_pos (by positivity : (0 : ℝ) < η / 8)])
    have hC_col : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = complexTwoToEuc4CLE_A8 (g.chart (p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p))) := by
      intro p hp
      have h1 : r_col₁ ≤ ‖(p.1 : Euc2)‖ := (le_max_left _ _).trans hp
      have h2 : 1 - η_col ≤ ‖(p.1 : Euc2)‖ := by
        have := (le_max_right r_col₁ (1 - min η_col (η / 8))).trans hp; linarith [min_le_left η_col (η / 8)]
      have h3 : 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ := by
        have := (le_max_right r_col₁ (1 - min η_col (η / 8))).trans hp; linarith [min_le_right η_col (η / 8)]
      rw [hC_base p h1, hS₆_col_eq p h2, id_eq, hg_ann_eq _ (hPol_in_ann p h3).1]
    have hS₆_thick_in_priv : complexTwoToEuc4CLE_A8.symm '' S₆.toThickened.thickening ⊆ U_priv := by
      rintro _ ⟨y, hy, rfl⟩
      rcases hS₆_twoZone y hy with ⟨x, hx, rfl⟩ | ⟨p, hge, rfl⟩
      · rw [ContinuousLinearEquiv.symm_apply_apply]
        rcases hx with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (hρV_sub ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩, rfl⟩).1
      · rw [ContinuousLinearEquiv.symm_apply_apply, id_eq, hg_ann_eq _ (hPol_in_ann p hge).1]
        obtain ⟨⟨⟨hlo, _⟩, _⟩, hlt1, hw2⟩ := hPol_in_ann p hge
        exact hcol_in_priv ⟨_, ⟨⟨by linarith, hlt1⟩, mem_ball_zero_iff.mpr (by linarith)⟩, rfl⟩
    have hC_in_priv : complexTwoToEuc4CLE_A8.symm '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ⊆ U_priv := by
      rintro _ ⟨y, hy, rfl⟩
      rcases hC_open_sub hy with (⟨hyS, _⟩ | hCF) | ⟨x, hx, rfl⟩
      · exact hS₆_thick_in_priv ⟨y, hyS, rfl⟩
      · rcases mem_iUnion.mp hCF with ⟨j, hj⟩
        rcases hCF_priv j hj with ⟨x, hx, hEq⟩
        rwa [← hEq, ContinuousLinearEquiv.symm_apply_apply]
      · rw [ContinuousLinearEquiv.symm_apply_apply]; exact hx.1
    have hC_disj_outer : Disjoint (complexTwoToEuc4CLE_A8.symm '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
        (g.chart '' ({z : ℂ | 1 - ρ_base < ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ ⟨⟨z, w⟩, ⟨⟨hz_lo, hz_hi⟩, hw⟩, hEq⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_R : g.chart (z, 0) ∈ R_half := ⟨(z, 0), ⟨⟨by linarith, hz_hi⟩, rfl⟩, rfl⟩
      have hsub_R : complexTwoToEuc4CLE_A8.symm y = g.chart (z, 0) := hEq.symm
      rcases hC_open_sub hy with (⟨hyS, _⟩ | hCF) | ⟨x, hx, rfl⟩
      · rcases hS₆_twoZone y hyS with ⟨x, hx, rfl⟩ | ⟨p, hge, rfl⟩
        · rw [ContinuousLinearEquiv.symm_apply_apply] at hsub_R
          rcases hx with ⟨⟨s, w'⟩, ⟨hs, hw'⟩, rfl⟩
          exact (hρV_sub ⟨(s, w'), ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw'])⟩, rfl⟩).2
            (hsub_R ▸ hz_R)
        · rw [ContinuousLinearEquiv.symm_apply_apply, id_eq, hg_ann_eq _ (hPol_in_ann p hge).1] at hsub_R
          have h1 := hOg_inj (hAnn_sub (hPol_in_ann p hge).1).1
            (hAnn_sub ⟨⟨by linarith, hz_hi⟩, by simp [hδg_pos.le]⟩).1 hsub_R
          have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
            simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
          have h1_fst := congrArg Prod.fst h1
          have h1_snd := congrArg Prod.snd h1
          have hnorm_eq : ‖(p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p)).1‖ = ‖z‖ := congrArg norm h1_fst
          rw [p1bStep3_polarCollarMap_eq_outer hgt] at hnorm_eq h1_snd
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_collarChi_one hη0 hge,
            mul_one, p1bStep3_radNorm2D, sub_self, zero_mul, zero_add, one_mul] at hnorm_eq h1_snd
          have hv1_sin : Real.sin ((p.2 : Euc2) 1 / 8) = 0 := by
            have him := congrArg Complex.im h1_snd
            simp only [Complex.zero_im] at him
            exact (mul_eq_zero.mp him).resolve_left hρ0.ne'
          have hv1_le : |(p.2 : Euc2) 1| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
          have hv1_zero : (p.2 : Euc2) 1 = 0 := by
            by_contra hne'
            have hpi : (1 / 8 : ℝ) < Real.pi := by have := Real.two_le_pi; linarith
            rcases lt_or_gt_of_ne hne' with hlt | hgt'
            · have hpos : 0 < Real.sin (-((p.2 : Euc2) 1 / 8)) :=
                Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_le.mp hv1_le).1])
              rw [Real.sin_neg, hv1_sin] at hpos; linarith
            · have hpos : 0 < Real.sin ((p.2 : Euc2) 1 / 8) :=
                Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_le.mp hv1_le).2])
              linarith
          rw [hv1_zero, zero_div, Real.cos_zero, mul_one] at hnorm_eq
          have hpos_r : 0 < ‖(p.1 : Euc2)‖ - ρ_base := by linarith
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)] at hnorm_eq
          linarith [mem_closedBall_zero_iff.mp p.1.2]
      · rcases mem_iUnion.mp hCF with ⟨j, hj⟩
        rcases hCF_OD j (image_subset_range _ _ hj) with ⟨x, hxOD, hEq'⟩
        rw [← hEq', ContinuousLinearEquiv.symm_apply_apply] at hsub_R
        exact Set.disjoint_left.mp (hOD_disj_R (siteOf j)) hxOD (hsub_R ▸ hz_R)
      · rw [ContinuousLinearEquiv.symm_apply_apply] at hsub_R
        exact hx.2 (hsub_R ▸ hz_R)
    have hg_ann_dif : DiffeoOn g.chart (closedUnitAnnulus (1 - 2 * ρ_base) ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
      ⟨fun x hx => (hAnn_sub ⟨⟨by linarith [hx.1.1], hx.1.2⟩, by rw [show x.2 = 0 from hx.2]; simp [hδg_pos.le]⟩).1.2,
       hOg_inj.mono fun x hx => (hAnn_sub ⟨⟨by linarith [hx.1.1], hx.1.2⟩, by rw [show x.2 = 0 from hx.2]; simp [hδg_pos.le]⟩).1⟩
    have hg_in_U : g.chart '' ({z : ℂ | 1 - 2 * ρ_base ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U_priv := by
      rintro _ ⟨⟨z, w⟩, ⟨⟨hlo, hlt⟩, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact hcol_in_priv ⟨(z, 0), ⟨⟨by linarith, hlt⟩, mem_ball_self hδcol_pos⟩, rfl⟩
    exact p1bStep3_polarCollar_rightInv_glue g hη0 hη1 hρ0 (by linarith)
      (fun _ => rfl) C hC_inj hrcol_lt hC_col hC_disj_outer hg_ann_dif hC_in_priv hg_in_U
  · -- Empty-sites case (`S.sites.sites = ∅`): `S.attachingBoundary.chart` is ALREADY an embedded disk!
    have hempty : S.sites.sites = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hpd_eq : S.sites.puncturedDisk = closedUnitDisk := by
      ext z; constructor
      · exact fun h => h.1
      · intro hz
        refine ⟨hz, ?_⟩
        rw [HandleSites.puncturedPlane, S.sites.remainingPlane_iff]
        intro p hp; rw [hempty] at hp; exact hp.elim
    have hD_dif0 : DiffeoOn S.attachingBoundary.chart (zeroSlice closedUnitDisk) := by
      rw [S.attachingBoundary_eq, ← hpd_eq]
      exact S.sites.thickenedBase_diffeoOn.join S.diffeoOn S.sites.thickenedBase_maps
    have hD_open : S.attachingBoundary.chart '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv := by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hz_pd : z ∈ S.sites.puncturedDisk := by rw [hpd_eq]; exact mem_closedUnitDisk_iff.mpr hz_lt1.le
      refine hS_in_priv ⟨⟨S.sites.planeInclusion z, S.sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩
      rintro ⟨u, hu, hEq⟩
      obtain ⟨hu1, hu2⟩ := attachingCircle_iff.mp hu
      have hu_eq : u = (u.1, 0) := Prod.ext rfl hu2
      have hEq' : S.attachingBoundary.chart (u.1, 0) = S.attachingBoundary.chart (z, 0) := by
        rw [← hu_eq]; exact hEq
      have h1 := hD_dif0.injOn (x₁ := (u.1, 0)) (x₂ := (z, 0))
        ⟨mem_closedUnitDisk_iff.mpr hu1.le, rfl⟩
        ⟨mem_closedUnitDisk_iff.mpr hz_lt1.le, rfl⟩ hEq'
      rw [congrArg Prod.fst h1] at hu1; linarith
    exact ⟨S.attachingBoundary.chart, hD_dif0, hg_germ, hD_open⟩

end UnifiedEmbeddedSurfaceContract

/-! ## Section 4 — Trimmed `+i*s`-Shifted `FramedSurface` (`p1bStep3_uniDual_shiftedTrimmed_framedSurface`) -/

section ShiftedTrimmedSurface

private lemma uniDual_localDiffeoAt_normalShift {C : HandleSites} (c : ℂ)
    (p : C.ambientSurface × ℂ) :
    LocalDiffeoAt (fun q : C.ambientSurface × ℂ => (q.1, q.2 + c)) p :=
  (show InverseGerms (fun q : C.ambientSurface × ℂ => (q.1, q.2 + c))
      (fun q : C.ambientSurface × ℂ => (q.1, q.2 - c)) p from
    ⟨⟨by fun_prop, by fun_prop, Eventually.of_forall fun q => by simp⟩,
     Eventually.of_forall fun q => by simp⟩).localDiffeoAt

/-- Shifting any null-framed boundary/outlet germ `r_chart ∘ ψ` by `+ Complex.I * s` inside the
surface tube `U_surf ×ˢ ball 0 ρ_tube ⊆ e_r.source` preserves `HasNullFrameLoop` via explicit
linear homotopy `t ↦ differential (F t)` in `isomorphismLocus`. -/
lemma uniDual_nullFrameLoop_normalShift
    {C : HandleSites} {r_chart : C.ambientSurface × ℂ → complexTwoSpace}
    (e_r : OpenPartialHomeomorph (C.ambientSurface × ℂ) complexTwoSpace)
    {U_surf : Set C.ambientSurface} {ρ_tube : ℝ}
    (he_dif : DiffeoOn (⇑e_r) e_r.source) (he_eq : ⇑e_r = r_chart)
    (htube_sub : U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source)
    {ψ : complexTwoSpace → C.ambientSurface × ℂ}
    (hψ_ld : ∀ x : unitCircle, LocalDiffeoAt ψ (circleInPlane x))
    (hψ_surf : ∀ x : unitCircle, (ψ (circleInPlane x)).1 ∈ U_surf)
    (hψ_w0 : ∀ x : unitCircle, (ψ (circleInPlane x)).2 = 0)
    (hnull : HasNullFrameLoop (r_chart ∘ ψ))
    {s : ℝ} (hs0 : 0 ≤ s) (hs_lt : s < ρ_tube) :
    HasNullFrameLoop ((fun p => r_chart (p.1, p.2 + Complex.I * (s : ℂ))) ∘ ψ) := by
  let G : ℝ × complexTwoSpace → complexTwoSpace :=
    fun p => r_chart ((ψ p.2).1, (ψ p.2).2 + Complex.I * ((p.1 * s : ℝ) : ℂ))
  have hG_sm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : unitCircle, SmoothAt G (t, circleInPlane x) := by
    intro t ht x
    have hpt_src : ((ψ (circleInPlane x)).1,
        (ψ (circleInPlane x)).2 + Complex.I * ((t * s : ℝ) : ℂ)) ∈ e_r.source := by
      refine htube_sub ⟨hψ_surf x, ?_⟩
      rw [hψ_w0 x, zero_add, mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 hs0)]
      nlinarith [ht.2]
    have h1 : SmoothAt r_chart ((ψ (circleInPlane x)).1,
        (ψ (circleInPlane x)).2 + Complex.I * ((t * s : ℝ) : ℂ)) :=
      he_eq ▸ (he_dif.localDiffeoAt _ hpt_src).smoothAt
    have hψ_s : SmoothAt ψ (circleInPlane x) := (hψ_ld x).smoothAt
    have harg : SmoothAt (fun p : ℝ × complexTwoSpace =>
        ((ψ p.2).1, (ψ p.2).2 + Complex.I * ((p.1 * s : ℝ) : ℂ))) (t, circleInPlane x) := by
      fun_prop
    exact SmoothAt.comp (g := r_chart) h1 harg
  have hG_cd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : unitCircle, ContDiffAt ℝ ∞ G (t, circleInPlane x) :=
    fun t ht x => (hG_sm t ht x).contDiffAt
  have hslice_eq : ∀ (t : ℝ) (x : unitCircle), t ∈ Icc (0 : ℝ) 1 →
      differential (fun z => G (t, z)) (circleInPlane x) =
        (fderiv ℝ G (t, circleInPlane x)).comp (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace) := by
    intro t x ht
    rw [differential_eq_fderiv]
    have hdiff := (hG_cd t ht x).differentiableAt (by simp)
    have hpair : HasFDerivAt (fun z : complexTwoSpace => (t, z))
        (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace) (circleInPlane x) :=
      (hasFDerivAt_const t (circleInPlane x)).prodMk (hasFDerivAt_id (circleInPlane x))
    exact (hdiff.hasFDerivAt.comp (circleInPlane x) hpair).fderiv
  have hslice_ld : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : unitCircle,
      LocalDiffeoAt (fun z => G (t, z)) (circleInPlane x) := by
    intro t ht x
    have hpt_src : ((ψ (circleInPlane x)).1,
        (ψ (circleInPlane x)).2 + Complex.I * ((t * s : ℝ) : ℂ)) ∈ e_r.source := by
      refine htube_sub ⟨hψ_surf x, ?_⟩
      rw [hψ_w0 x, zero_add, mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 hs0)]
      nlinarith [ht.2]
    have h1 := (hψ_ld x).join (uniDual_localDiffeoAt_normalShift (Complex.I * ((t * s : ℝ) : ℂ)) (ψ (circleInPlane x)))
    exact h1.join (he_eq ▸ he_dif.localDiffeoAt _ hpt_src)
  let H : ℝ × unitCircle → (complexTwoSpace →L[ℝ] complexTwoSpace) :=
    fun p => (fderiv ℝ G (p.1, circleInPlane p.2)).comp (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace)
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro ⟨t, x⟩ ⟨ht, _⟩
    have hcd := hG_cd t ht x
    have hfd_cont : ContinuousAt (fderiv ℝ G) (t, circleInPlane x) :=
      hcd.continuousAt_fderiv (by simp)
    have hpair_cont : ContinuousAt (fun p : ℝ × unitCircle => (p.1, circleInPlane p.2)) (t, x) :=
      continuousAt_fst.prodMk (continuous_circleInPlane.continuousAt.comp continuousAt_snd)
    have hcomp_cont : ContinuousAt H (t, x) :=
      ((ContinuousLinearMap.compL ℝ complexTwoSpace (ℝ × complexTwoSpace) complexTwoSpace).flip
        (ContinuousLinearMap.inr ℝ ℝ complexTwoSpace)).continuous.continuousAt.comp
        (ContinuousAt.comp (g := fderiv ℝ G) hfd_cont hpair_cont)
    exact hcomp_cont.continuousWithinAt
  have hhom : HomotopicOn (differential ((fun p => r_chart (p.1, p.2 + Complex.I * (s : ℂ))) ∘ ψ) ∘ circleInPlane)
      (differential (r_chart ∘ ψ) ∘ circleInPlane) univ (isomorphismLocus complexTwoSpace complexTwoSpace) := by
    refine (HomotopicOn.intro H hH_cont ?_ ?_ ?_).swap
    · rintro ⟨t, x⟩ ⟨ht, _⟩
      change (H (t, x)).IsInvertible
      rw [show H (t, x) = differential (fun z => G (t, z)) (circleInPlane x) from (hslice_eq t x ht).symm]
      exact (hslice_ld t ht x).iso
    · intro x _
      change H (0, x) = differential (r_chart ∘ ψ) (circleInPlane x)
      rw [show H (0, x) = differential (fun z => G (0, z)) (circleInPlane x) from
        (hslice_eq 0 x ⟨le_rfl, zero_le_one⟩).symm]
      congr 1; funext z; simp [G]
    · intro x _
      change H (1, x) = differential ((fun p => r_chart (p.1, p.2 + Complex.I * (s : ℂ))) ∘ ψ) (circleInPlane x)
      rw [show H (1, x) = differential (fun z => G (1, z)) (circleInPlane x) from
        (hslice_eq 1 x ⟨zero_le_one, le_rfl⟩).symm]
      congr 1; funext z; simp [G]
  exact hhom.null hnull

/-- **Trimmed `+i*s`-Shifted `FramedSurface`**:
Given any `r_surf : FramedSurface`, a radius `r₀ ∈ (0, 1)` strictly containing all doubled handle
disks (`∀ p ∈ r_surf.sites.sites, ‖p.center‖ + 2 * p.radius < r₀`), and a normal shift `0 ≤ s < ρ_tube`
inside the surface tube `e_r`, builds a genuine `FramedSurface` `S_s` whose:
- sites biject via `z0.compose` (`z0 = ScaledDisk.centered hr₀_pos`) with `r_surf.sites.sites`,
- `twists` match identically,
- image is `r_surf.chart '' (r_surf.sites.surfaceOver (closedDisk r₀) ×ˢ {Complex.I * s})`,
- attaching boundary germ is `(z, w) ↦ r_surf.attachingBoundary.chart (r₀ • z, w + Complex.I * s)`,
- outgoing boundary germ on every untwisted outlet matches `(r_surf.outgoingBoundary (q, fac)).chart (x.1, x.2 + i * s)`! -/
theorem p1bStep3_uniDual_shiftedTrimmed_framedSurface
    (r_surf : FramedSurface)
    {e_r : OpenPartialHomeomorph (r_surf.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf : Set r_surf.sites.ambientSurface} {ρ_tube : ℝ}
    (he_dif : DiffeoOn (⇑e_r) e_r.source) (he_eq : ⇑e_r = r_surf.chart)
    (hU_sub : r_surf.sites.surface ⊆ U_surf)
    (htube_sub : U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (hr₀_sites : ∀ p ∈ r_surf.sites.sites, ‖p.center‖ + 2 * p.radius < r₀)
    {s : ℝ} (hs0 : 0 ≤ s) (hs_lt : s < ρ_tube) :
    let z0 : ScaledDisk := ScaledDisk.centered hr₀_pos
    ∃ S_s : FramedSurface,
      BijOn z0.compose S_s.sites.sites r_surf.sites.sites ∧
      (∀ p ∈ S_s.sites.sites, S_s.twists p = r_surf.twists (z0.compose p)) ∧
      S_s.image = r_surf.chart '' (r_surf.sites.surfaceOver (closedDisk r₀) ×ˢ ({Complex.I * (s : ℂ)} : Set ℂ)) ∧
      SameBoundaryGerm S_s.attachingBoundary.chart
        (fun q => r_surf.attachingBoundary.chart (r₀ • q.1, q.2 + Complex.I * (s : ℂ))) ∧
      (∀ (p : S_s.sites.sites) (q : r_surf.sites.sites) (fac : TorusFactor),
        z0.compose p.1 = q.1 → r_surf.twists q.1 fac = 1 →
        SameBoundaryGerm (S_s.outgoingBoundary (p, fac)).chart
          (fun x => (r_surf.outgoingBoundary (q, fac)).chart (x.1, x.2 + Complex.I * (s : ℂ)))) := by
  intro z0
  have hFits : r_surf.sites.FitsInside z0 := by
    intro p hp y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hx_le : ‖x‖ ≤ 2 := closedDisk_mem.mp hx
    have hdist : ‖p.parametrize x - p.center‖ ≤ 2 * p.radius := by
      change ‖(p.center + p.radius • x) - p.center‖ ≤ 2 * p.radius
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le]
      nlinarith [p.radius_pos]
    have htri : ‖p.parametrize x‖ ≤ ‖p.parametrize x - p.center‖ + ‖p.center‖ := by
      simpa [sub_add_cancel] using norm_add_le (p.parametrize x - p.center) p.center
    have hy_norm : ‖p.parametrize x‖ < r₀ := by linarith [hr₀_sites p hp]
    change p.parametrize x ∈ z0.openDisk
    rw [ScaledDisk.openDisk, ScaledDisk.mem_image_iff, mem_ball_zero_iff]
    have hinv : z0.inverse.parametrize (p.parametrize x) = (r₀⁻¹ : ℝ) • p.parametrize x := by
      simp [z0, ScaledDisk.centered, ScaledDisk.inverse, ScaledDisk.parametrize, Complex.real_smul]
    rw [hinv, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr₀_pos).le]
    have : ‖p.parametrize x‖ / r₀ < 1 := (div_lt_one hr₀_pos).mpr hy_norm
    simpa [div_eq_inv_mul] using this
  obtain ⟨C, hC⟩ := r_surf.sites.exists_rescaled_handleSites z0 hFits
  have hBij : BijOn z0.compose C.sites r_surf.sites.sites := by
    rw [← hC]; exact z0.injective_compose.injOn.bijOn_image
  have g := HandleSites.CompatibleSites.compatible_of_image_eq hC
  let link : C.ambientSurface × ℂ → r_surf.sites.ambientSurface × ℂ :=
    Prod.map (C.inclusion r_surf.sites z0) id
  let shift_w : r_surf.sites.ambientSurface × ℂ → complexTwoSpace :=
    fun p => r_surf.chart (p.1, p.2 + Complex.I * (s : ℂ))
  let v : C.ambientSurface × ℂ → complexTwoSpace := shift_w ∘ link
  have hc_link : DiffeoOn link C.zeroSection := g.diffeoOn_surface.prodMap (DiffeoOn.id _)
  have hj_img : link '' C.zeroSection = r_surf.sites.zeroSectionOver z0.closedDisk := by
    rw [HandleSites.zeroSection, HandleSites.zeroSectionOver,
      ← HandleSites.image_surface_eq_surfaceOver hC,
      show link = Prod.map (C.inclusion r_surf.sites z0) id from rfl,
      prodMap_image_prod, image_id]
  have hshift_dif : DiffeoOn shift_w (r_surf.sites.zeroSectionOver z0.closedDisk) := by
    have hsub_src : (fun p : r_surf.sites.ambientSurface × ℂ => (p.1, p.2 + Complex.I * (s : ℂ))) ''
        r_surf.sites.zeroSectionOver z0.closedDisk ⊆ e_r.source := by
      rintro _ ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have ha_s : a ∈ r_surf.sites.surface := by
        have h1 := r_surf.sites.zeroSectionOver_sub hr₀_lt.le
        rw [← ScaledDisk.closedDisk_centered hr₀_pos] at h1
        exact (h1 ⟨ha, rfl⟩).1
      refine htube_sub ⟨hU_sub ha_s, ?_⟩
      dsimp only
      rw [zero_add, mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact hs_lt
    have hsh : DiffeoOn (fun p : r_surf.sites.ambientSurface × ℂ => (p.1, p.2 + Complex.I * (s : ℂ)))
        (r_surf.sites.zeroSectionOver z0.closedDisk) :=
      ⟨fun x _ => uniDual_localDiffeoAt_normalShift _ x,
       fun x₁ _ x₂ _ hEq => by
         have h1 : x₁.1 = x₂.1 := (Prod.mk.inj hEq).1
         have h2 : x₁.2 + Complex.I * (s : ℂ) = x₂.2 + Complex.I * (s : ℂ) := (Prod.mk.inj hEq).2
         exact Prod.ext h1 (add_right_cancel h2)⟩
    exact hsh.join (he_eq ▸ he_dif) (Set.mapsTo_iff_image_subset.mpr hsub_src)
  have hv_dif : DiffeoOn v C.zeroSection :=
    hc_link.join hshift_dif (Set.mapsTo_iff_image_subset.mpr hj_img.subset)
  have hE_bdy : SameBoundaryGerm (v ∘ C.thickenedBase)
      (fun q => r_surf.attachingBoundary.chart (r₀ • q.1, q.2 + Complex.I * (s : ℂ))) := by
    apply eventually_nhdsSet_iff_forall.mpr
    rintro _ ⟨x, rfl⟩
    have hm := g.inclusion_agrees_near_base (C.unitCircle_subset_puncturedDisk x.prop)
    filter_upwards [(continuousAt_fst (p := circleInPlane x)).eventually hm] with a ha
    have h1 : link (C.thickenedBase a) = (r_surf.sites.planeInclusion (z0.parametrize a.1), a.2) :=
      Prod.ext ha rfl
    change shift_w (link (C.thickenedBase a)) = _
    rw [h1]
    simp [shift_w, FramedSurface.attachingBoundary_eq, HandleSites.thickenedBase,
      z0, ScaledDisk.centered, ScaledDisk.parametrize]
  have hNull_bdy : HasNullFrameLoop (v ∘ C.thickenedBase) := by
    have hrad_null : HasNullFrameLoop (r_surf.attachingBoundary.chart ∘ radialScaling r₀) := by
      refine r_surf.boundaryFraming.nullFrameLoop_after_scaling hr₀_pos hr₀_lt.le ?_
      rintro ⟨z, w⟩ ⟨⟨hlo, hhi⟩, hw⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_pd : z ∈ r_surf.sites.puncturedDisk := by
        refine ⟨mem_closedUnitDisk_iff.mpr hhi, fun hmem => ?_⟩
        rcases mem_iUnion₂.mp hmem with ⟨p, hp, u, hu, hzu⟩
        have hdist : ‖z - p.center‖ < p.radius := by
          rw [← hzu]; change ‖(p.center + p.radius • u) - p.center‖ < p.radius
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le]
          nlinarith [mem_ball_zero_iff.mp hu, p.radius_pos]
        have htri : ‖z‖ ≤ ‖z - p.center‖ + ‖p.center‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - p.center) p.center
        linarith [hr₀_sites p hp, p.radius_pos]
      exact (r_surf.sites.thickenedBase_diffeoOn.localDiffeoAt (z, 0) ⟨hz_pd, rfl⟩).join
        (r_surf.diffeoOn.localDiffeoAt _ (r_surf.sites.thickenedBase_maps ⟨hz_pd, rfl⟩))
    have hsh_null : HasNullFrameLoop
        ((fun p => r_surf.chart (p.1, p.2 + Complex.I * (s : ℂ))) ∘
          (r_surf.sites.thickenedBase ∘ radialScaling r₀)) := by
      refine uniDual_nullFrameLoop_normalShift e_r he_dif he_eq htube_sub ?_ ?_ ?_ hrad_null hs0 hs_lt
      · intro x
        have hx_pd : r₀ • x.val ∈ r_surf.sites.puncturedDisk := by
          have hnorm : ‖r₀ • x.val‖ = r₀ := by
            rw [norm_smul, unitSphere.unit, mul_one, Real.norm_of_nonneg hr₀_pos.le]
          refine ⟨mem_closedUnitDisk_iff.mpr (by rw [hnorm]; exact hr₀_lt.le), fun hmem => ?_⟩
          rcases mem_iUnion₂.mp hmem with ⟨p, hp, u, hu, hzu⟩
          have hdist : ‖r₀ • x.val - p.center‖ < p.radius := by
            rw [← hzu]; change ‖(p.center + p.radius • u) - p.center‖ < p.radius
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le]
            nlinarith [mem_ball_zero_iff.mp hu, p.radius_pos]
          have htri : ‖r₀ • x.val‖ ≤ ‖r₀ • x.val - p.center‖ + ‖p.center‖ := by
            simpa [sub_add_cancel] using norm_add_le (r₀ • x.val - p.center) p.center
          rw [hnorm] at htri; linarith [hr₀_sites p hp, p.radius_pos]
        exact (radialScaling_localDiffeoAt hr₀_pos.ne' (circleInPlane x)).join
          (r_surf.sites.thickenedBase_diffeoOn.localDiffeoAt _ ⟨hx_pd, rfl⟩)
      · intro x
        have hnorm : ‖r₀ • x.val‖ = r₀ := by
          rw [norm_smul, unitSphere.unit, mul_one, Real.norm_of_nonneg hr₀_pos.le]
        have hx_pd : r₀ • x.val ∈ r_surf.sites.puncturedDisk := by
          refine ⟨mem_closedUnitDisk_iff.mpr (by rw [hnorm]; exact hr₀_lt.le), fun hmem => ?_⟩
          rcases mem_iUnion₂.mp hmem with ⟨p, hp, u, hu, hzu⟩
          have hdist : ‖r₀ • x.val - p.center‖ < p.radius := by
            rw [← hzu]; change ‖(p.center + p.radius • u) - p.center‖ < p.radius
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le]
            nlinarith [mem_ball_zero_iff.mp hu, p.radius_pos]
          have htri : ‖r₀ • x.val‖ ≤ ‖r₀ • x.val - p.center‖ + ‖p.center‖ := by
            simpa [sub_add_cancel] using norm_add_le (r₀ • x.val - p.center) p.center
          rw [hnorm] at htri; linarith [hr₀_sites p hp, p.radius_pos]
        exact hU_sub (r_surf.sites.plane_mem_surface hx_pd)
      · intro x; rfl
    have hEq_fun : ((fun p => r_surf.chart (p.1, p.2 + Complex.I * (s : ℂ))) ∘
        (r_surf.sites.thickenedBase ∘ radialScaling r₀)) =
        fun q => r_surf.attachingBoundary.chart (r₀ • q.1, q.2 + Complex.I * (s : ℂ)) := by
      funext q; simp [FramedSurface.attachingBoundary_eq, HandleSites.thickenedBase, radialScaling_eq]
    rw [hEq_fun] at hsh_null
    exact hsh_null.congrNear hE_bdy.symm
  let b : ScaledDisk → TorusFactor → unitCircle → unitCircle := fun p => r_surf.twists (z0.compose p)
  have hOut_germ : ∀ p ∈ C.sites, ∀ fac : TorusFactor,
      SameBoundaryGerm (v ∘ C.outletChart p fac (b p fac))
        (shift_w ∘ r_surf.sites.outletChart (z0.compose p) fac (b p fac)) := by
    intro p hp fac
    have hn := hBij.mapsTo hp
    have hsm := r_surf.smoothTwists _ hn fac
    exact (C.inclusion_outletChart g hp fac hsm).fun_comp shift_w
  have hOut_null : ∀ p ∈ C.sites, ∀ fac : TorusFactor,
      HasNullFrameLoop (v ∘ C.outletChart p fac (b p fac)) := by
    intro p hp fac
    have hn := hBij.mapsTo hp
    have hsm := r_surf.smoothTwists _ hn fac
    have hsh_null : HasNullFrameLoop
        (shift_w ∘ r_surf.sites.outletChart (z0.compose p) fac (b p fac)) := by
      refine uniDual_nullFrameLoop_normalShift e_r he_dif he_eq htube_sub ?_ ?_ ?_
        (r_surf.outletFraming _ hn fac) hs0 hs_lt
      · intro x
        exact (r_surf.sites.outletChart_diffeoOn fac hn hsm).localDiffeoAt _ (circleInPlane_attachingCircle x)
      · intro x
        exact hU_sub (r_surf.sites.outletChart_maps fac hn (circleInPlane_attachingCircle x)).1
      · intro x
        exact (r_surf.sites.outletChart_maps fac hn (circleInPlane_attachingCircle x)).2
    exact hsh_null.congrNear (hOut_germ p hp fac).symm
  let S_s : FramedSurface :=
    ⟨C, v, hv_dif, hNull_bdy, b, fun p hp => r_surf.smoothTwists _ (hBij.mapsTo hp), hOut_null⟩
  refine ⟨S_s, hBij, fun _ _ => rfl, ?_, hE_bdy, ?_⟩
  · rw [S_s.image_eq]
    change (shift_w ∘ link) '' C.zeroSection = _
    rw [image_comp, hj_img, ScaledDisk.closedDisk_centered hr₀_pos]
    ext y; constructor
    · rintro ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact ⟨(a, Complex.I * (s : ℂ)), ⟨ha, rfl⟩, by simp [shift_w]⟩
    · rintro ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩
      have hws : w = Complex.I * (s : ℂ) := hw; subst hws
      exact ⟨(a, 0), ⟨ha, rfl⟩, by simp [shift_w]⟩
  · intro p q fac hpq htw
    have h1 := hOut_germ p.1 p.2 fac
    have h2 : shift_w ∘ r_surf.sites.outletChart (z0.compose p.1) fac (b p.1 fac) =
        fun x => (r_surf.outgoingBoundary (q, fac)).chart (x.1, x.2 + Complex.I * (s : ℂ)) := by
      funext x
      have hb1 : b p.1 fac = 1 := by dsimp [b]; rw [hpq]; exact htw
      have hr1 : r_surf.outletRotation (q, fac) = 1 := htw
      rw [FramedSurface.outgoingBoundary_eq, hr1, hb1, hpq]
      simp only [Function.comp_apply, shift_w, HandleSites.outletChart, rotateNormal_one, id_eq,
        TorusFactor.outletCoordinates, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
        sub_zero, add_zero, Prod.map_apply]
      congr 1; apply Prod.ext
      · rfl
      · apply Complex.ext <;> simp [toComplex]
    exact h2 ▸ h1

end ShiftedTrimmedSurface

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_twisted_stage6_matrix_obstruction
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_engine_A5_obstruction
#print axioms Poincare4DModern.Core.uniDual_diagShift_add_ne_zero
#print axioms Poincare4DModern.Core.uniDual_polarCollar_unrot_cone
#print axioms Poincare4DModern.Core.uniDual_polarCollar_rot_cone
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_framedSurface_embedded_modelDisk
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_shiftedTrimmed_framedSurface
