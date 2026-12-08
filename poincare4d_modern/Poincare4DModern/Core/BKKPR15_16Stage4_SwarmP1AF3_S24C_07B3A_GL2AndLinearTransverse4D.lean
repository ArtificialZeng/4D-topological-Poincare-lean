/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Poincare4DModern.Core.TwoScaleProp16Interface4D

/-!
# Frontier #3 Stage-4 `Sub2.5` (Cluster A) — Module 07B3A:
# Explicit `GL⁺(2, ℝ)` Smooth Path & 4D Linear-Transverse Pole-to-Donor Regular Annuli
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_07B3A_GL2AndLinearTransverse4D`)

Provides the zero-ODE Euclidean `GL⁺(2, ℝ)` isotopy and 4D linear-transverse block regular annuli
connecting a flat vertical exterior meridian cylinder `(z_pole + ρ_pole • w, R_hi • σ)` around a
transverse intersection point `(z_pole, 0)` (as delivered by `Sub24Prot_04A`) directly to the exact
linearized transverse donor frame `dΨ₀ (c_0 • σ, δ_w • w) + (z_pole, 0)` while staying strictly in
`{‖v‖ ≥ R_hi}` (100% outside the Stage-1 retained base `{‖v‖ ≤ ρ_l}`)!

## Main Exports
1. **`s24c_gl2_pos_path`**: explicit `C^∞` QR-rotation path `γ, γInv : ℝ → (Euc 2 →L[ℝ] Euc 2)`
   connecting `id` (`t ≤ 0`) to ANY `L ∈ GL⁺(2, ℝ)` (`t ≥ 1`) with exact pointwise inverse `γInv t`
   and uniform norm bounds `0 < c_lo ≤ ‖γ t v‖ / ‖v‖ ≤ c_hi` for all `t ∈ ℝ`.
2. **`s24c_gl2_sign_and_pos`**: factors any bijective `L : Euc 2 →L[ℝ] Euc 2` via `tgReflY2D`
   into positive determinant (`0 < s24cDet2D`).
3. **`s24c_linearBlock_step1_annulus`**: smooth `Cdx25B2RegularAnnulus Euc4` isotoping
   `(z_pole + ρ_pole • w, R_hi • σ)` to `(z_pole + δ_w • K w, R_mid • (‖L σ‖⁻¹ • L σ))`
   with `‖v‖` strictly increasing in `s ∈ [0, 1]` from `R_hi` to `R_mid`.
4. **`s24c_linearBlock_step2_annulus`**: smooth `Cdx25B2RegularAnnulus Euc4` stretching along
   fixed rays `‖L σ‖⁻¹ • L σ` from `(z_pole + δ_w • K w, R_mid • (‖L σ‖⁻¹ • L σ))` to
   `(z_pole + M_u ((c_0/2) • σ) + δ_w • K w, L ((c_0/2) • σ))` with exact closed-form `C^∞` inverse!
5. **`s24c_linearBlock_step3_annulus`**: exact Schur-cancellation shear (`K = C_u - M_u L⁻¹ C_v`)
   connecting `(z_pole + M_u ((c_0/2) • σ) + δ_w • K w, L ((c_0/2) • σ))` directly to the full
   linearized transverse donor rim `(z_pole + M_u (c_0 • σ) + C_u (δ_w • w), L (c_0 • σ) + C_v (δ_w • w))`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Explicit `GL⁺(2, ℝ)` Smooth Path (`s24c_gl2_pos_path`) -/

section GL2Path

/-- Standard basis vectors `e₀ = (1, 0)` and `e₁ = (0, 1)` in `Euc 2`. -/
def s24cE0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
def s24cE1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]

lemma s24c_euc2_decomp (v : Euc 2) : v = v 0 • s24cE0 + v 1 • s24cE1 := by
  ext i; fin_cases i <;> simp [s24cE0, s24cE1]

lemma s24c_euc2_norm_sq' (v : Euc 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma s24c_euc2_abs_le (v : Euc 2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- Explicit 2×2 matrix constructor `Euc 2 →L[ℝ] Euc 2` with columns `(a, c)` and `(b, d)`. -/
def s24cMat2D (a b c d : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv : (Fin 2 → ℝ) →L[ℝ] Euc 2).comp <|
    ContinuousLinearMap.pi fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => a • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
                  b • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      | ⟨1, _⟩ => c • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
                  d • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

lemma s24cMat2D_apply0 (a b c d : ℝ) (v : Euc 2) :
    (s24cMat2D a b c d v) 0 = a * v 0 + b * v 1 := by
  simp [s24cMat2D]

lemma s24cMat2D_apply1 (a b c d : ℝ) (v : Euc 2) :
    (s24cMat2D a b c d v) 1 = c * v 0 + d * v 1 := by
  simp [s24cMat2D]

/-- Determinant of a 2D linear operator `L : Euc 2 →L[ℝ] Euc 2`. -/
def s24cDet2D (L : Euc 2 →L[ℝ] Euc 2) : ℝ :=
  (L s24cE0) 0 * (L s24cE1) 1 - (L s24cE1) 0 * (L s24cE0) 1

lemma s24c_clm2D_eq_mat (L : Euc 2 →L[ℝ] Euc 2) :
    L = s24cMat2D ((L s24cE0) 0) ((L s24cE1) 0) ((L s24cE0) 1) ((L s24cE1) 1) := by
  ext v i
  conv_lhs => rw [s24c_euc2_decomp v]
  rw [map_add, map_smul, map_smul]
  fin_cases i
  · simp [s24cMat2D_apply0]; ring
  · simp [s24cMat2D_apply1]; ring

/-- Explicit adjugate/inverse matrix for any `L : Euc 2 →L[ℝ] Euc 2` with `s24cDet2D L ≠ 0`. -/
def s24cInv2D (L : Euc 2 →L[ℝ] Euc 2) : Euc 2 →L[ℝ] Euc 2 :=
  let Δ := s24cDet2D L
  s24cMat2D ((L s24cE1) 1 / Δ) (-((L s24cE1) 0) / Δ) (-((L s24cE0) 1) / Δ) ((L s24cE0) 0 / Δ)

lemma s24cInv2D_leftInv {L : Euc 2 →L[ℝ] Euc 2} (hΔ : s24cDet2D L ≠ 0) (v : Euc 2) :
    s24cInv2D L (L v) = v := by
  conv_lhs => rw [s24c_clm2D_eq_mat L]
  unfold s24cInv2D
  set a := (L s24cE0) 0
  set b := (L s24cE1) 0
  set c := (L s24cE0) 1
  set d := (L s24cE1) 1
  set Δ := s24cDet2D L
  have hΔ_eq : Δ = a * d - b * c := rfl
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, s24cMat2D_apply0, s24cMat2D_apply1]
    field_simp [hΔ]; rw [hΔ_eq]; ring
  · simp only [Fin.mk_one, Fin.isValue, s24cMat2D_apply0, s24cMat2D_apply1]
    field_simp [hΔ]; rw [hΔ_eq]; ring

lemma s24cInv2D_rightInv {L : Euc 2 →L[ℝ] Euc 2} (hΔ : s24cDet2D L ≠ 0) (v : Euc 2) :
    L (s24cInv2D L v) = v := by
  conv_lhs => rw [s24c_clm2D_eq_mat L]
  unfold s24cInv2D
  set a := (L s24cE0) 0
  set b := (L s24cE1) 0
  set c := (L s24cE0) 1
  set d := (L s24cE1) 1
  set Δ := s24cDet2D L
  have hΔ_eq : Δ = a * d - b * c := rfl
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, s24cMat2D_apply0, s24cMat2D_apply1]
    field_simp [hΔ]; rw [hΔ_eq]; ring
  · simp only [Fin.mk_one, Fin.isValue, s24cMat2D_apply0, s24cMat2D_apply1]
    field_simp [hΔ]; rw [hΔ_eq]; ring

lemma s24cDet2D_ne_zero_of_bijective {L : Euc 2 →L[ℝ] Euc 2} (hL : Function.Bijective L) :
    s24cDet2D L ≠ 0 := by
  intro h0
  set a := (L s24cE0) 0
  set b := (L s24cE1) 0
  set c := (L s24cE0) 1
  set d := (L s24cE1) 1
  have hdet : a * d - b * c = 0 := h0
  by_cases ha : a = 0 ∧ c = 0
  · have hLe0 : L s24cE0 = 0 := by ext i; fin_cases i <;> simp [a, c, ha.1, ha.2]
    have hzero : s24cE0 = 0 := hL.1 (hLe0.trans (map_zero L).symm)
    have := congrArg (fun u : Euc 2 => u 0) hzero
    simp [s24cE0] at this
  · let w : Euc 2 := WithLp.toLp 2 ![-b, a]
    by_cases hw : b = 0 ∧ a = 0
    · let w' : Euc 2 := WithLp.toLp 2 ![-d, c]
      have hne : w' ≠ 0 := by
        intro hEq
        have h1 := congrArg (fun u : Euc 2 => u 1) hEq
        simp [w'] at h1
        exact ha ⟨hw.2, h1⟩
      have hLw' : L w' = 0 := by
        rw [s24c_clm2D_eq_mat L]
        ext i; fin_cases i
        · simp [s24cMat2D_apply0, w', a, b, hw.1, hw.2]
        · simp [s24cMat2D_apply1, w', c, d]; ring
      exact hne (hL.1 (hLw'.trans (map_zero L).symm))
    · have hne : w ≠ 0 := by
        intro hEq
        have h0' := congrArg (fun u : Euc 2 => u 0) hEq
        have h1' := congrArg (fun u : Euc 2 => u 1) hEq
        simp [w] at h0' h1'
        exact hw ⟨h0', h1'⟩
      have hLw : L w = 0 := by
        rw [s24c_clm2D_eq_mat L]
        ext i; fin_cases i
        · simp [s24cMat2D_apply0, w, a, b]; ring
        · simp [s24cMat2D_apply1, w, c, d]; linarith
      exact hne (hL.1 (hLw.trans (map_zero L).symm))

/-- Reflection across the `x`-axis `(x, y) ↦ (x, -y)` in `Euc 2`. -/
def s24cReflYCLM (flip : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  s24cMat2D 1 0 0 (if flip then -1 else 1)

lemma s24cReflYCLM_invol (flip : Bool) (v : Euc 2) :
    s24cReflYCLM flip (s24cReflYCLM flip v) = v := by
  ext i; fin_cases i <;> cases flip <;> simp [s24cReflYCLM, s24cMat2D_apply0, s24cMat2D_apply1]

lemma s24cReflYCLM_norm (flip : Bool) (v : Euc 2) :
    ‖s24cReflYCLM flip v‖ = ‖v‖ := by
  have hsq : ‖s24cReflYCLM flip v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [s24c_euc2_norm_sq', s24c_euc2_norm_sq']
    cases flip <;> simp [s24cReflYCLM, s24cMat2D_apply0, s24cMat2D_apply1]
  nlinarith [norm_nonneg (s24cReflYCLM flip v), norm_nonneg v]

lemma s24cDet2D_comp_reflY (L : Euc 2 →L[ℝ] Euc 2) (flip : Bool) :
    s24cDet2D (L.comp (s24cReflYCLM flip)) = (if flip then -1 else 1) * s24cDet2D L := by
  have he0 : s24cReflYCLM flip s24cE0 = s24cE0 := by
    ext i; fin_cases i <;> simp [s24cReflYCLM, s24cMat2D_apply0, s24cMat2D_apply1, s24cE0]
  have he1 : s24cReflYCLM flip s24cE1 = (if flip then (-1 : ℝ) else 1) • s24cE1 := by
    ext i; fin_cases i <;> simp [s24cReflYCLM, s24cMat2D_apply0, s24cMat2D_apply1, s24cE1]
  unfold s24cDet2D
  simp only [ContinuousLinearMap.comp_apply, he0, he1, map_smul, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Factor any bijective 2D operator `L` into a `Bool` reflection sign and a positive-determinant operator. -/
lemma s24c_gl2_sign_and_pos {L : Euc 2 →L[ℝ] Euc 2} (hL : Function.Bijective L) :
    ∃ flip : Bool, 0 < s24cDet2D (L.comp (s24cReflYCLM flip)) := by
  have hne := s24cDet2D_ne_zero_of_bijective hL
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨true, ?_⟩
    rw [s24cDet2D_comp_reflY]; simp; linarith
  · refine ⟨false, ?_⟩
    rw [s24cDet2D_comp_reflY]; simp; linarith

private lemma s24c_07b3a_rotAngle2D_add (a b : ℝ) (v : Euc 2) :
    rotAngle2D (a + b) v = rotAngle2D a (rotAngle2D b v) := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

/-- Explicit smooth rotation-plus-upper-triangular `GL⁺(2, ℝ)` path connecting `id` (`t ≤ 0`)
to ANY positive-determinant `L : Euc 2 →L[ℝ] Euc 2` (`t ≥ 1`), with exact closed-form `C^∞` inverse
and uniform bilipschitz bounds on all of `ℝ`! -/
theorem s24c_gl2_pos_path {L : Euc 2 →L[ℝ] Euc 2} (hdet : 0 < s24cDet2D L) :
    ∃ (γ γInv : ℝ → Euc 2 → Euc 2) (c_lo c_hi : ℝ),
      0 < c_lo ∧ 0 < c_hi ∧
      ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γInv p.1 p.2) ∧
      (∀ t (v₁ v₂ : Euc 2), γ t (v₁ + v₂) = γ t v₁ + γ t v₂) ∧
      (∀ t (c : ℝ) (v : Euc 2), γ t (c • v) = c • γ t v) ∧
      (∀ t (v₁ v₂ : Euc 2), γInv t (v₁ + v₂) = γInv t v₁ + γInv t v₂) ∧
      (∀ t (c : ℝ) (v : Euc 2), γInv t (c • v) = c • γInv t v) ∧
      (∀ t, t ≤ 0 → ∀ v, γ t v = v) ∧
      (∀ t, 1 ≤ t → ∀ v, γ t v = L v) ∧
      (∀ t v, γInv t (γ t v) = v ∧ γ t (γInv t v) = v) ∧
      (∀ t v, c_lo * ‖v‖ ≤ ‖γ t v‖ ∧ ‖γ t v‖ ≤ c_hi * ‖v‖) := by
  set a := (L s24cE0) 0
  set b := (L s24cE1) 0
  set c := (L s24cE0) 1
  set d := (L s24cE1) 1
  have hΔ : 0 < a * d - b * c := hdet
  have hr1_sq_pos : 0 < a ^ 2 + c ^ 2 := by
    by_contra hle; push Not at hle
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    rw [ha0, hc0] at hΔ; linarith
  set r₁ := Real.sqrt (a ^ 2 + c ^ 2)
  have hr1_pos : 0 < r₁ := Real.sqrt_pos.mpr hr1_sq_pos
  have hr1_sq : r₁ ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt hr1_sq_pos.le
  set r₂ := (a * d - b * c) / r₁
  have hr2_pos : 0 < r₂ := div_pos hΔ hr1_pos
  set s := (a * b + c * d) / r₁
  -- Find angle `θ` with `(cos θ, sin θ) = (a / r₁, c / r₁)`:
  have hunit_cs : (a / r₁) ^ 2 + (c / r₁) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hr1_sq, div_self (by positivity)]
  obtain ⟨θ, hcosθ, hsinθ⟩ : ∃ θ : ℝ, Real.cos θ = a / r₁ ∧ Real.sin θ = c / r₁ := by
    let z : ℂ := ⟨a / r₁, c / r₁⟩
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simpa [z] using hunit_cs
      nlinarith [norm_nonneg z]
    refine ⟨z.arg, ?_, ?_⟩
    · have h := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
      simpa [z, hz_norm] using h
    · have h := Complex.sin_arg z
      simpa [z, hz_norm] using h
  let τ : ℝ → ℝ := Real.smoothTransition
  let d₁ : ℝ → ℝ := fun t => 1 + τ t * (r₁ - 1)
  let d₂ : ℝ → ℝ := fun t => 1 + τ t * (r₂ - 1)
  let u₁₂ : ℝ → ℝ := fun t => τ t * s
  have hd1_pos : ∀ t, min 1 r₁ ≤ d₁ t := fun t => by
    have h0 : 0 ≤ τ t := Real.smoothTransition.nonneg t
    have h1 : τ t ≤ 1 := Real.smoothTransition.le_one t
    dsimp only [d₁]
    rcases le_total 1 r₁ with hle | hle
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right hle]; nlinarith
  have hd2_pos : ∀ t, min 1 r₂ ≤ d₂ t := fun t => by
    have h0 : 0 ≤ τ t := Real.smoothTransition.nonneg t
    have h1 : τ t ≤ 1 := Real.smoothTransition.le_one t
    dsimp only [d₂]
    rcases le_total 1 r₂ with hle | hle
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right hle]; nlinarith
  have hm1 : 0 < min 1 r₁ := lt_min one_pos hr1_pos
  have hm2 : 0 < min 1 r₂ := lt_min one_pos hr2_pos
  let γ : ℝ → Euc 2 → Euc 2 := fun t v =>
    rotAngle2D (τ t * θ) (s24cMat2D (d₁ t) (u₁₂ t) 0 (d₂ t) v)
  let γInv : ℝ → Euc 2 → Euc 2 := fun t v =>
    s24cMat2D ((d₁ t)⁻¹) (-(u₁₂ t) / (d₁ t * d₂ t)) 0 ((d₂ t)⁻¹) (rotAngle2D (-(τ t * θ)) v)
  have hrot_inv : ∀ α (v : Euc 2), rotAngle2D (-α) (rotAngle2D α v) = v ∧ rotAngle2D α (rotAngle2D (-α) v) = v := by
    intro α v
    constructor <;> (rw [← s24c_07b3a_rotAngle2D_add]; simp [rotAngle2D_zero])
  have hInv : ∀ t v, γInv t (γ t v) = v ∧ γ t (γInv t v) = v := fun t v => by
    have h1ne : d₁ t ≠ 0 := (lt_of_lt_of_le hm1 (hd1_pos t)).ne'
    have h2ne : d₂ t ≠ 0 := (lt_of_lt_of_le hm2 (hd2_pos t)).ne'
    constructor
    · dsimp only [γ, γInv]
      rw [(hrot_inv (τ t * θ) _).1]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, s24cMat2D_apply0, s24cMat2D_apply1, zero_mul, zero_add]
        field_simp [h1ne, h2ne]; ring
      · simp only [Fin.mk_one, Fin.isValue, s24cMat2D_apply0, s24cMat2D_apply1, zero_mul, zero_add]
        field_simp [h2ne]
    · dsimp only [γ, γInv]
      have hmat : s24cMat2D (d₁ t) (u₁₂ t) 0 (d₂ t)
          (s24cMat2D (d₁ t)⁻¹ (-(u₁₂ t) / (d₁ t * d₂ t)) 0 (d₂ t)⁻¹ (rotAngle2D (-(τ t * θ)) v)) =
          rotAngle2D (-(τ t * θ)) v := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, s24cMat2D_apply0, s24cMat2D_apply1, zero_mul, zero_add]
          field_simp [h1ne, h2ne]; ring
        · simp only [Fin.mk_one, Fin.isValue, s24cMat2D_apply0, s24cMat2D_apply1, zero_mul, zero_add]
          field_simp [h2ne]
      rw [hmat, (hrot_inv (τ t * θ) v).2]
  have hτ_cd : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hd1_cd : ContDiff ℝ ∞ d₁ := contDiff_const.add (hτ_cd.mul contDiff_const)
  have hd2_cd : ContDiff ℝ ∞ d₂ := contDiff_const.add (hτ_cd.mul contDiff_const)
  have hu12_cd : ContDiff ℝ ∞ u₁₂ := hτ_cd.mul contDiff_const
  have hγ_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ p.1 p.2) := by
    have hEq : (fun p : ℝ × Euc 2 => γ p.1 p.2) = fun p =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
          let x := d₁ p.1 * p.2 0 + u₁₂ p.1 * p.2 1
          let y := d₂ p.1 * p.2 1
          match i with
          | ⟨0, _⟩ => Real.cos (τ p.1 * θ) * x - Real.sin (τ p.1 * θ) * y
          | ⟨1, _⟩ => Real.sin (τ p.1 * θ) * x + Real.cos (τ p.1 * θ) * y) := by
      funext p; ext i; fin_cases i <;>
        simp [γ, rotAngle2D, s24cMat2D_apply0, s24cMat2D_apply1]
    rw [hEq]
    have hx : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => d₁ p.1 * p.2 0 + u₁₂ p.1 * p.2 1) :=
      ((hd1_cd.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).add
        ((hu12_cd.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
    have hy : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => d₂ p.1 * p.2 1) :=
      (hd2_cd.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)
    have hcos : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.cos (τ p.1 * θ)) :=
      Real.contDiff_cos.comp ((hτ_cd.comp contDiff_fst).mul contDiff_const)
    have hsin : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.sin (τ p.1 * θ)) :=
      Real.contDiff_sin.comp ((hτ_cd.comp contDiff_fst).mul contDiff_const)
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hcos.mul hx).sub (hsin.mul hy)
    · exact (hsin.mul hx).add (hcos.mul hy)
  have hγInv_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γInv p.1 p.2) := by
    have hEq : (fun p : ℝ × Euc 2 => γInv p.1 p.2) = fun p =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
          let rx := Real.cos (-(τ p.1 * θ)) * p.2 0 - Real.sin (-(τ p.1 * θ)) * p.2 1
          let ry := Real.sin (-(τ p.1 * θ)) * p.2 0 + Real.cos (-(τ p.1 * θ)) * p.2 1
          match i with
          | ⟨0, _⟩ => (d₁ p.1)⁻¹ * rx + (-(u₁₂ p.1) / (d₁ p.1 * d₂ p.1)) * ry
          | ⟨1, _⟩ => (d₂ p.1)⁻¹ * ry) := by
      funext p; ext i; fin_cases i <;>
        simp [γInv, rotAngle2D, s24cMat2D_apply0, s24cMat2D_apply1]
    rw [hEq]
    have hcos : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.cos (-(τ p.1 * θ))) :=
      Real.contDiff_cos.comp (((hτ_cd.comp contDiff_fst).mul contDiff_const).neg)
    have hsin : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.sin (-(τ p.1 * θ))) :=
      Real.contDiff_sin.comp (((hτ_cd.comp contDiff_fst).mul contDiff_const).neg)
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    have hrx := (hcos.mul hp0).sub (hsin.mul hp1)
    have hry := (hsin.mul hp0).add (hcos.mul hp1)
    have hd1_inv : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => (d₁ p.1)⁻¹) :=
      (hd1_cd.comp contDiff_fst).inv fun p => (lt_of_lt_of_le hm1 (hd1_pos p.1)).ne'
    have hd2_inv : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => (d₂ p.1)⁻¹) :=
      (hd2_cd.comp contDiff_fst).inv fun p => (lt_of_lt_of_le hm2 (hd2_pos p.1)).ne'
    have hoff : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => -(u₁₂ p.1) / (d₁ p.1 * d₂ p.1)) :=
      (hu12_cd.comp contDiff_fst).neg.div ((hd1_cd.comp contDiff_fst).mul (hd2_cd.comp contDiff_fst))
        fun p => (mul_pos (lt_of_lt_of_le hm1 (hd1_pos p.1)) (lt_of_lt_of_le hm2 (hd2_pos p.1))).ne'
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hd1_inv.mul hrx).add (hoff.mul hry)
    · exact hd2_inv.mul hry
  -- Uniform norm bounds:
  let M_hi : ℝ := max 1 r₁ + max 1 r₂ + |s| + 1
  let M_inv : ℝ := (min 1 r₁)⁻¹ + (min 1 r₂)⁻¹ + |s| / (min 1 r₁ * min 1 r₂) + 1
  have hMhi_pos : 0 < M_hi := by
    have : 0 < max 1 r₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have : 0 < max 1 r₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
    dsimp only [M_hi]; linarith [abs_nonneg s]
  have hMinv_pos : 0 < M_inv := by
    dsimp only [M_inv]
    have h1 : 0 < (min 1 r₁)⁻¹ := inv_pos.mpr hm1
    have h2 : 0 < (min 1 r₂)⁻¹ := inv_pos.mpr hm2
    have h3 : 0 ≤ |s| / (min 1 r₁ * min 1 r₂) := div_nonneg (abs_nonneg s) (mul_pos hm1 hm2).le
    linarith
  have hγ_le : ∀ t v, ‖γ t v‖ ≤ 2 * M_hi * ‖v‖ := fun t v => by
    have h0 : 0 ≤ τ t := Real.smoothTransition.nonneg t
    have h1 : τ t ≤ 1 := Real.smoothTransition.le_one t
    have hd1_le : |d₁ t| ≤ max 1 r₁ := by
      rw [abs_of_pos (lt_of_lt_of_le hm1 (hd1_pos t))]
      dsimp only [d₁]
      rcases le_total 1 r₁ with hle | hle
      · rw [max_eq_right hle]; nlinarith
      · rw [max_eq_left hle]; nlinarith
    have hd2_le : |d₂ t| ≤ max 1 r₂ := by
      rw [abs_of_pos (lt_of_lt_of_le hm2 (hd2_pos t))]
      dsimp only [d₂]
      rcases le_total 1 r₂ with hle | hle
      · rw [max_eq_right hle]; nlinarith
      · rw [max_eq_left hle]; nlinarith
    have hu_le : |u₁₂ t| ≤ |s| := by
      dsimp only [u₁₂]; rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg s) h1
    dsimp only [γ]
    rw [norm_rotAngle2D]
    have hsq : ‖s24cMat2D (d₁ t) (u₁₂ t) 0 (d₂ t) v‖ ^ 2 ≤ (2 * M_hi * ‖v‖) ^ 2 := by
      rw [s24c_euc2_norm_sq']
      simp only [s24cMat2D_apply0, s24cMat2D_apply1, zero_mul, zero_add]
      have hv0 : |v 0| ≤ ‖v‖ := s24c_euc2_abs_le v 0
      have hv1 : |v 1| ≤ ‖v‖ := s24c_euc2_abs_le v 1
      have ha0 : |d₁ t * v 0 + u₁₂ t * v 1| ≤ M_hi * ‖v‖ := by
        calc |d₁ t * v 0 + u₁₂ t * v 1| ≤ |d₁ t| * |v 0| + |u₁₂ t| * |v 1| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ max 1 r₁ * ‖v‖ + |s| * ‖v‖ := add_le_add
                (mul_le_mul hd1_le hv0 (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _)))
                (mul_le_mul hu_le hv1 (abs_nonneg _) (abs_nonneg _))
          _ ≤ M_hi * ‖v‖ := by
              dsimp only [M_hi]; nlinarith [norm_nonneg v, le_max_left (1 : ℝ) r₂]
      have ha1 : |d₂ t * v 1| ≤ M_hi * ‖v‖ := by
        rw [abs_mul]
        calc |d₂ t| * |v 1| ≤ max 1 r₂ * ‖v‖ :=
              mul_le_mul hd2_le hv1 (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
          _ ≤ M_hi * ‖v‖ := by
              dsimp only [M_hi]; nlinarith [norm_nonneg v, le_max_left (1 : ℝ) r₁, abs_nonneg s]
      have hsq0 : (d₁ t * v 0 + u₁₂ t * v 1) ^ 2 ≤ (M_hi * ‖v‖) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (d₁ t * v 0 + u₁₂ t * v 1), mul_nonneg hMhi_pos.le (norm_nonneg v)]
      have hsq1 : (d₂ t * v 1) ^ 2 ≤ (M_hi * ‖v‖) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (d₂ t * v 1), mul_nonneg hMhi_pos.le (norm_nonneg v)]
      nlinarith [sq_nonneg (M_hi * ‖v‖)]
    nlinarith [norm_nonneg (s24cMat2D (d₁ t) (u₁₂ t) 0 (d₂ t) v), mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * M_hi) (norm_nonneg v)]
  have hγInv_le : ∀ t v, ‖γInv t v‖ ≤ 2 * M_inv * ‖v‖ := fun t v => by
    have h0 : 0 ≤ τ t := Real.smoothTransition.nonneg t
    have h1 : τ t ≤ 1 := Real.smoothTransition.le_one t
    have hd1_inv_le : |(d₁ t)⁻¹| ≤ (min 1 r₁)⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hm1 (hd1_pos t)))]
      exact inv_anti₀ hm1 (hd1_pos t)
    have hd2_inv_le : |(d₂ t)⁻¹| ≤ (min 1 r₂)⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hm2 (hd2_pos t)))]
      exact inv_anti₀ hm2 (hd2_pos t)
    have hoff_le : |-(u₁₂ t) / (d₁ t * d₂ t)| ≤ |s| / (min 1 r₁ * min 1 r₂) := by
      rw [abs_div, abs_neg, abs_of_pos (mul_pos (lt_of_lt_of_le hm1 (hd1_pos t)) (lt_of_lt_of_le hm2 (hd2_pos t)))]
      have hu_le : |u₁₂ t| ≤ |s| := by
        dsimp only [u₁₂]; rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg s) h1
      have hprod : min 1 r₁ * min 1 r₂ ≤ d₁ t * d₂ t :=
        mul_le_mul (hd1_pos t) (hd2_pos t) hm2.le (lt_of_lt_of_le hm1 (hd1_pos t)).le
      exact div_le_div₀ (abs_nonneg s) hu_le (mul_pos hm1 hm2) hprod
    set rv := rotAngle2D (-(τ t * θ)) v
    have hrv_norm : ‖rv‖ = ‖v‖ := norm_rotAngle2D _ v
    have hsq : ‖γInv t v‖ ^ 2 ≤ (2 * M_inv * ‖v‖) ^ 2 := by
      dsimp only [γInv]
      rw [s24c_euc2_norm_sq']
      simp only [s24cMat2D_apply0, s24cMat2D_apply1, zero_mul, zero_add]
      have hv0 : |rv 0| ≤ ‖v‖ := hrv_norm ▸ s24c_euc2_abs_le rv 0
      have hv1 : |rv 1| ≤ ‖v‖ := hrv_norm ▸ s24c_euc2_abs_le rv 1
      have ha0 : |(d₁ t)⁻¹ * rv 0 + (-(u₁₂ t) / (d₁ t * d₂ t)) * rv 1| ≤ M_inv * ‖v‖ := by
        calc _ ≤ |(d₁ t)⁻¹| * |rv 0| + |-(u₁₂ t) / (d₁ t * d₂ t)| * |rv 1| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (min 1 r₁)⁻¹ * ‖v‖ + (|s| / (min 1 r₁ * min 1 r₂)) * ‖v‖ := add_le_add
                (mul_le_mul hd1_inv_le hv0 (abs_nonneg _) (inv_pos.mpr hm1).le)
                (mul_le_mul hoff_le hv1 (abs_nonneg _) (div_nonneg (abs_nonneg s) (mul_pos hm1 hm2).le))
          _ ≤ M_inv * ‖v‖ := by
              dsimp only [M_inv]; nlinarith [norm_nonneg v, inv_pos.mpr hm2]
      have ha1 : |(d₂ t)⁻¹ * rv 1| ≤ M_inv * ‖v‖ := by
        rw [abs_mul]
        calc |(d₂ t)⁻¹| * |rv 1| ≤ (min 1 r₂)⁻¹ * ‖v‖ :=
              mul_le_mul hd2_inv_le hv1 (abs_nonneg _) (inv_pos.mpr hm2).le
          _ ≤ M_inv * ‖v‖ := by
              dsimp only [M_inv]
              nlinarith [norm_nonneg v, inv_pos.mpr hm1, div_nonneg (abs_nonneg s) (mul_pos hm1 hm2).le]
      have hsq0 : ((d₁ t)⁻¹ * rv 0 + (-(u₁₂ t) / (d₁ t * d₂ t)) * rv 1) ^ 2 ≤ (M_inv * ‖v‖) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((d₁ t)⁻¹ * rv 0 + (-(u₁₂ t) / (d₁ t * d₂ t)) * rv 1),
          mul_nonneg hMinv_pos.le (norm_nonneg v)]
      have hsq1 : ((d₂ t)⁻¹ * rv 1) ^ 2 ≤ (M_inv * ‖v‖) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((d₂ t)⁻¹ * rv 1), mul_nonneg hMinv_pos.le (norm_nonneg v)]
      nlinarith [sq_nonneg (M_inv * ‖v‖)]
    nlinarith [norm_nonneg (γInv t v), mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * M_inv) (norm_nonneg v)]
  refine ⟨γ, γInv, (2 * M_inv)⁻¹, 2 * M_hi, by positivity, by positivity, hγ_cd, hγInv_cd,
    ?_, ?_, ?_, ?_, ?_, ?_, hInv, ?_⟩
  · intro t v₁ v₂; dsimp only [γ]; rw [map_add]; ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
  · intro t k v; dsimp only [γ]; rw [map_smul]; ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
  · intro t v₁ v₂; dsimp only [γInv]
    have hrot_add : rotAngle2D (-(τ t * θ)) (v₁ + v₂) = rotAngle2D (-(τ t * θ)) v₁ + rotAngle2D (-(τ t * θ)) v₂ := by
      ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
    rw [hrot_add, map_add]
  · intro t k v; dsimp only [γInv]
    have hrot_smul : rotAngle2D (-(τ t * θ)) (k • v) = k • rotAngle2D (-(τ t * θ)) v := by
      ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
    rw [hrot_smul, map_smul]
  · intro t ht v
    have hτ0 : τ t = 0 := Real.smoothTransition.zero_of_nonpos ht
    dsimp only [γ, d₁, d₂, u₁₂]
    rw [hτ0, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, rotAngle2D_zero]
    ext i; fin_cases i <;> simp [s24cMat2D_apply0, s24cMat2D_apply1]
  · intro t ht v
    have hτ1 : τ t = 1 := Real.smoothTransition.one_of_one_le ht
    dsimp only [γ, d₁, d₂, u₁₂]
    rw [hτ1, one_mul, one_mul, one_mul, one_mul, add_sub_cancel, add_sub_cancel]
    conv_rhs => rw [s24c_clm2D_eq_mat L]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, rotAngle2D, s24cMat2D_apply0, s24cMat2D_apply1,
        zero_mul, zero_add, hcosθ, hsinθ, Matrix.cons_val_zero]
      dsimp only [r₂, s]
      field_simp [hr1_pos.ne']
      nlinarith [hr1_sq]
    · simp only [Fin.mk_one, Fin.isValue, rotAngle2D, s24cMat2D_apply0, s24cMat2D_apply1,
        zero_mul, zero_add, hcosθ, hsinθ, Matrix.cons_val_one]
      dsimp only [r₂, s]
      field_simp [hr1_pos.ne']
      nlinarith [hr1_sq]
  · intro t v
    refine ⟨?_, hγ_le t v⟩
    have h1 := hγInv_le t (γ t v)
    rw [(hInv t v).1] at h1
    have hpos : 0 < 2 * M_inv := by positivity
    calc (2 * M_inv)⁻¹ * ‖v‖ ≤ (2 * M_inv)⁻¹ * (2 * M_inv * ‖γ t v‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
      _ = ‖γ t v‖ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

end GL2Path

/-! ## Section 2: Three-Step 4D Linear-Transverse Block Regular Annuli (`A₁`, `A₂`, `A₃`) -/

section LinearBlockAnnuli

private def s24cLinAnnOpen : Set Euc4 :=
  {p : Euc4 | (19 / 20 : ℝ) < ‖(euc4ToEuc2Prod p).1‖ ∧
    ‖(euc4ToEuc2Prod p).1‖ < 31 / 20 ∧ ‖(euc4ToEuc2Prod p).2‖ < 3 / 2}

private lemma s24cLinAnnOpen_isOpen : IsOpen s24cLinAnnOpen :=
  (isOpen_lt continuous_const (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm).inter
    ((isOpen_lt (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
      (isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const))

private lemma s24cLinAnnOpen_sub : cdx25B_annulus ⊆ s24cLinAnnOpen :=
  fun _ hp => ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩

private lemma s24c_bijective_fderiv_of_leftInv {f g : Euc4 → Euc4} {z : Euc4}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g (f z))
    (hinv : ∀ᶠ y in 𝓝 z, g (f y) = y) :
    Function.Bijective (fderiv ℝ f z) := by
  have hcomp : (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
    rw [hinv.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ f z) := fun v₁ v₂ hv => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hv, h2]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Step 1 (`s24c_linearBlock_step1_annulus`)**:
Smooth regular embedded annulus in `Euc4` isotoping the flat vertical cylinder
`(z_pole + ρ_pole • w, R_hi • σ)` (`‖u‖ = 1`) to `(z_pole + δ_w • K w, R_mid • (‖L σ‖⁻¹ • L σ))`
(`‖u‖ = 3/2`) with `‖v‖` strictly increasing in `s ∈ [0, 1]` from `R_hi` to `R_mid`! -/
theorem s24c_linearBlock_step1_annulus
    (z_pole : Euc 2) {L K : Euc 2 →L[ℝ] Euc 2}
    (hL : 0 < s24cDet2D L) (hK : 0 < s24cDet2D K) :
    ∃ C_K > (0 : ℝ), ∀ {ρ_pole δ_w R_hi R_mid : ℝ},
      0 < ρ_pole → 0 < δ_w → 0 < R_hi → R_hi < R_mid →
      (1 / 10 : ℝ) * (R_mid - R_hi) < R_hi →
      (1 / 10 : ℝ) * |δ_w - ρ_pole| < min ρ_pole δ_w →
      ∃ A : Cdx25B2RegularAnnulus Euc4,
        (∀ q : attachingRegion,
          A.F (handleToEuc4 q.1) = euc2ProdToEuc4 (z_pole + ρ_pole • q.1.2.1, R_hi • q.1.1.1)) ∧
        (∀ q : attachingRegion,
          A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            euc2ProdToEuc4 (z_pole + δ_w • K q.1.2.1, R_mid • (‖L q.1.1.1‖⁻¹ • L q.1.1.1))) ∧
        (∀ z ∈ cdx25B_annulus,
          R_hi ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R_mid ∧
          (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).2‖ < R_mid) ∧
          ‖(euc4ToEuc2Prod (A.F z)).1 - z_pole‖ ≤ max ρ_pole δ_w * C_K) := by
  obtain ⟨γL, γLInv, cLlo, _, hcLlo0, _, hγL_cd, hγLInv_cd, _, hγL_smul, _, hγLInv_smul,
    hγL_0, hγL_1, hγL_inv, hγL_bd⟩ := s24c_gl2_pos_path hL
  obtain ⟨γK, γKInv, _, cKhi, _, hcKhi0, hγK_cd, hγKInv_cd, _, hγK_smul, _, _,
    hγK_0, hγK_1, hγK_inv, hγK_bd⟩ := s24c_gl2_pos_path hK
  refine ⟨cKhi, hcKhi0, fun {ρ_pole δ_w R_hi R_mid} hρ0 hδw0 hRhi0 hRlt hRgap hρgap => ?_⟩
  let sOf : Euc4 → ℝ := fun p => 2 * (‖(euc4ToEuc2Prod p).1‖ - 1)
  let ρOf : ℝ → ℝ := fun s => ρ_pole + s * (δ_w - ρ_pole)
  let rOf : ℝ → ℝ := fun s => R_hi + s * (R_mid - R_hi)
  let F : Euc4 → Euc4 := fun p =>
    let u := (euc4ToEuc2Prod p).1
    let w := (euc4ToEuc2Prod p).2
    let s := sOf p
    let lv := γL s u
    euc2ProdToEuc4 (z_pole + (ρOf s) • γK s w, (rOf s * ‖lv‖⁻¹) • lv)
  let G : Euc4 → Euc4 := fun y =>
    let x := (euc4ToEuc2Prod y).1
    let v := (euc4ToEuc2Prod y).2
    let s := (‖v‖ - R_hi) / (R_mid - R_hi)
    let lv := γLInv s v
    let u := ((1 + s / 2) * ‖lv‖⁻¹) • lv
    let w := (ρOf s)⁻¹ • γKInv s (x - z_pole)
    euc2ProdToEuc4 (u, w)
  have hPos : ∀ p ∈ s24cLinAnnOpen,
      0 < ‖(euc4ToEuc2Prod p).1‖ ∧ 0 < rOf (sOf p) ∧ 0 < ρOf (sOf p) ∧ 0 < ‖γL (sOf p) (euc4ToEuc2Prod p).1‖ := by
    intro p hmem
    have hupos : 0 < ‖(euc4ToEuc2Prod p).1‖ := by linarith [hmem.1]
    have hs_lo : -(1 / 10 : ℝ) < sOf p := by dsimp only [sOf]; linarith [hmem.1]
    have hs_hi : sOf p < 11 / 10 := by dsimp only [sOf]; linarith [hmem.2.1]
    have hrpos : 0 < rOf (sOf p) := by dsimp only [rOf]; nlinarith [hRlt, hRgap]
    have hρpos : 0 < ρOf (sOf p) := by
      dsimp only [ρOf]
      rcases le_total ρ_pole δ_w with hle | hle
      · rw [min_eq_left hle, abs_of_nonneg (by linarith)] at hρgap; nlinarith
      · rw [min_eq_right hle, abs_of_nonpos (by linarith)] at hρgap; nlinarith
    have hlv : 0 < ‖γL (sOf p) (euc4ToEuc2Prod p).1‖ :=
      lt_of_lt_of_le (mul_pos hcLlo0 hupos) (hγL_bd (sOf p) (euc4ToEuc2Prod p).1).1
    exact ⟨hupos, hrpos, hρpos, hlv⟩
  have hV_norm : ∀ p ∈ s24cLinAnnOpen,
      ‖(euc4ToEuc2Prod (F p)).2‖ = rOf (sOf p) := fun p hmem => by
    obtain ⟨_, hrpos, _, hlv⟩ := hPos p hmem
    dsimp only [F]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hrpos.le (inv_nonneg.mpr hlv.le)),
      mul_assoc, inv_mul_cancel₀ hlv.ne', mul_one]
  have hLeftInv : ∀ p ∈ s24cLinAnnOpen, G (F p) = p := fun p hmem => by
    obtain ⟨hupos, hrpos, hρpos, hlv⟩ := hPos p hmem
    have hvn := hV_norm p hmem
    set u := (euc4ToEuc2Prod p).1
    set w := (euc4ToEuc2Prod p).2
    set s := sOf p
    have hs_rec : (rOf s - R_hi) / (R_mid - R_hi) = s := by
      dsimp only [rOf]; field_simp [(by linarith : R_mid - R_hi ≠ 0)]; ring
    have hlv_rec : γLInv s ((rOf s * ‖γL s u‖⁻¹) • γL s u) = (rOf s * ‖γL s u‖⁻¹) • u := by
      rw [hγLInv_smul, (hγL_inv s u).1]
    have hlv_norm : ‖(rOf s * ‖γL s u‖⁻¹) • u‖ = rOf s * ‖γL s u‖⁻¹ * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hrpos.le (inv_nonneg.mpr hlv.le))]
    have hu_rec : ((1 + s / 2) * (rOf s * ‖γL s u‖⁻¹ * ‖u‖)⁻¹) • ((rOf s * ‖γL s u‖⁻¹) • u) = u := by
      have h1s : 1 + s / 2 = ‖u‖ := by dsimp only [s, sOf, u]; ring
      rw [h1s, smul_smul]
      have hsc : ‖u‖ * (rOf s * ‖γL s u‖⁻¹ * ‖u‖)⁻¹ * (rOf s * ‖γL s u‖⁻¹) = 1 := by
        field_simp [hupos.ne', hrpos.ne', hlv.ne']
      rw [hsc, one_smul]
    have hw_rec : (ρOf s)⁻¹ • γKInv s ((ρOf s) • γK s w) = w := by
      have hsm : γKInv s ((ρOf s) • γK s w) = (ρOf s) • w := by
        have := congrArg (γKInv s) (hγK_smul s (ρOf s) w)
        rw [← this, (hγK_inv s _).1]
      rw [hsm, smul_smul, inv_mul_cancel₀ hρpos.ne', one_smul]
    dsimp only [G, F]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left]
    have hvn' : ‖(rOf s * ‖γL s u‖⁻¹) • γL s u‖ = rOf s := by simpa [F, s, u] using hvn
    rw [hvn', hs_rec, hlv_rec, hlv_norm, hu_rec, hw_rec]
    exact euc2ProdToEuc4_euc4ToEuc2Prod p
  have hF_cd : ContDiffOn ℝ ∞ F s24cLinAnnOpen := by
    intro p hmem
    apply ContDiffAt.contDiffWithinAt
    obtain ⟨hupos, _, _, hlv⟩ := hPos p hmem
    have hune : (euc4ToEuc2Prod p).1 ≠ 0 := norm_pos_iff.mp hupos
    have hlvne : γL (sOf p) (euc4ToEuc2Prod p).1 ≠ 0 := norm_pos_iff.mp hlv
    have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) p :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hs_cd : ContDiffAt ℝ ∞ sOf p := contDiffAt_const.mul ((hu_cd.norm ℝ hune).sub contDiffAt_const)
    have hρ_cd : ContDiffAt ℝ ∞ (fun q => ρOf (sOf q)) p := contDiffAt_const.add (hs_cd.mul contDiffAt_const)
    have hr_cd : ContDiffAt ℝ ∞ (fun q => rOf (sOf q)) p := contDiffAt_const.add (hs_cd.mul contDiffAt_const)
    have hlv_cd : ContDiffAt ℝ ∞ (fun q => γL (sOf q) (euc4ToEuc2Prod q).1) p :=
      hγL_cd.contDiffAt.comp p (hs_cd.prodMk hu_cd)
    have hkw_cd : ContDiffAt ℝ ∞ (fun q => γK (sOf q) (euc4ToEuc2Prod q).2) p :=
      hγK_cd.contDiffAt.comp p (hs_cd.prodMk hw_cd)
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp p
      ((contDiffAt_const.add (hρ_cd.smul hkw_cd)).prodMk
        ((hr_cd.mul ((hlv_cd.norm ℝ hlvne).inv (norm_ne_zero_iff.mpr hlvne))).smul hlv_cd))
  have hG_cd : ∀ p ∈ s24cLinAnnOpen, ContDiffAt ℝ ∞ G (F p) := by
    intro p hmem
    set y := F p
    obtain ⟨hupos, hrpos, hρpos, hlv⟩ := hPos p hmem
    have hvn := hV_norm p hmem
    have hvne : (euc4ToEuc2Prod y).2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hvn; linarith
    have hs_val : (‖(euc4ToEuc2Prod y).2‖ - R_hi) / (R_mid - R_hi) = sOf p := by
      rw [hvn]; dsimp only [rOf]; field_simp [(by linarith : R_mid - R_hi ≠ 0)]; ring
    have hlv_val : γLInv ((‖(euc4ToEuc2Prod y).2‖ - R_hi) / (R_mid - R_hi)) (euc4ToEuc2Prod y).2 =
        (rOf (sOf p) * ‖γL (sOf p) (euc4ToEuc2Prod p).1‖⁻¹) • (euc4ToEuc2Prod p).1 := by
      rw [hs_val]
      change γLInv (sOf p) ((rOf (sOf p) * ‖γL (sOf p) (euc4ToEuc2Prod p).1‖⁻¹) • γL (sOf p) (euc4ToEuc2Prod p).1) = _
      rw [hγLInv_smul, (hγL_inv _ _).1]
    have hlv_ne : γLInv ((‖(euc4ToEuc2Prod y).2‖ - R_hi) / (R_mid - R_hi)) (euc4ToEuc2Prod y).2 ≠ 0 := by
      rw [hlv_val]
      exact smul_ne_zero (mul_pos hrpos (inv_pos.mpr hlv)).ne' (norm_pos_iff.mp hupos)
    have hx_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1 - z_pole) y :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt.sub contDiffAt_const
    have hv_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) y :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hs_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (‖(euc4ToEuc2Prod q).2‖ - R_hi) / (R_mid - R_hi)) y :=
      ((hv_cd.norm ℝ hvne).sub contDiffAt_const).div_const _
    have hlv_cd := hγLInv_cd.contDiffAt.comp y (hs_cd.prodMk hv_cd)
    have hkw_cd := hγKInv_cd.contDiffAt.comp y (hs_cd.prodMk hx_cd)
    have hρ_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ρOf ((‖(euc4ToEuc2Prod q).2‖ - R_hi) / (R_mid - R_hi))) y :=
      contDiffAt_const.add (hs_cd.mul contDiffAt_const)
    have hρ_ne : ρOf ((‖(euc4ToEuc2Prod y).2‖ - R_hi) / (R_mid - R_hi)) ≠ 0 := by
      rw [hs_val]; exact hρpos.ne'
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp y
      ((((contDiffAt_const.add (hs_cd.div_const 2)).mul
          ((hlv_cd.norm ℝ hlv_ne).inv (norm_ne_zero_iff.mpr hlv_ne))).smul hlv_cd).prodMk
        ((hρ_cd.inv hρ_ne).smul hkw_cd))
  have hBij : ∀ p ∈ s24cLinAnnOpen, Function.Bijective (fderiv ℝ F p) := fun p hmem => by
    refine s24c_bijective_fderiv_of_leftInv
      (hF_cd.contDiffAt (s24cLinAnnOpen_isOpen.mem_nhds hmem)) (hG_cd p hmem) ?_
    filter_upwards [s24cLinAnnOpen_isOpen.mem_nhds hmem] with q hq
    exact hLeftInv q hq
  refine ⟨{
    U := s24cLinAnnOpen
    F := F
    hU := s24cLinAnnOpen_isOpen
    hSub := s24cLinAnnOpen_sub
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd
    hbij := fun p hp => by simpa [chartAt, Function.comp_def] using hBij p hp
    hinj := fun p₁ hp₁ p₂ hp₂ hEq => by
      rw [← hLeftInv p₁ (s24cLinAnnOpen_sub hp₁), hEq, hLeftInv p₂ (s24cLinAnnOpen_sub hp₂)] },
    ?_, ?_, ?_⟩
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hs0 : sOf (handleToEuc4 q.1) = 0 := by
      dsimp only [sOf, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq1]; norm_num
    dsimp only [F]
    rw [hs0]
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, ρOf, rOf, zero_mul, add_zero]
    rw [hγL_0 0 le_rfl, hγK_0 0 le_rfl, hq1, inv_one, mul_one]
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hs1 : sOf (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = 1 := by
      dsimp only [sOf]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num), hq1]; norm_num
    dsimp only [F]
    rw [hs1]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, ρOf, rOf, one_mul, add_sub_cancel]
    rw [hγL_1 1 le_rfl, hγK_1 1 le_rfl, map_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), smul_smul, smul_smul]
    congr 2
    have hLne : ‖L q.1.1.1‖ ≠ 0 := by
      have hbd := (hγL_bd 1 q.1.1.1).1
      rw [hγL_1 1 le_rfl, hq1, mul_one] at hbd
      exact (lt_of_lt_of_le hcLlo0 hbd).ne'
    field_simp [hLne]
  · intro z hz
    have hvn := hV_norm z (s24cLinAnnOpen_sub hz)
    have hs0 : 0 ≤ sOf z := by dsimp only [sOf]; linarith [hz.1]
    have hs1 : sOf z ≤ 1 := by dsimp only [sOf]; linarith [hz.2.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hvn]; dsimp only [rOf]; nlinarith [hRlt]
    · rw [hvn]; dsimp only [rOf]; nlinarith [hRlt]
    · intro hopen; rw [hvn]; dsimp only [rOf, sOf]; nlinarith [hopen.2.1, hRlt]
    · dsimp only [F]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul]
      have hρ_pos : 0 < ρOf (sOf z) := (hPos z (s24cLinAnnOpen_sub hz)).2.2.1
      have hρ_le : ρOf (sOf z) ≤ max ρ_pole δ_w := by
        dsimp only [ρOf]
        rcases le_total ρ_pole δ_w with hle | hle
        · rw [max_eq_right hle]; nlinarith
        · rw [max_eq_left hle]; nlinarith
      rw [Real.norm_of_nonneg hρ_pos.le]
      have hKbd : ‖γK (sOf z) (euc4ToEuc2Prod z).2‖ ≤ cKhi := by
        calc ‖γK (sOf z) (euc4ToEuc2Prod z).2‖ ≤ cKhi * ‖(euc4ToEuc2Prod z).2‖ := (hγK_bd _ _).2
          _ ≤ cKhi * 1 := mul_le_mul_of_nonneg_left hz.2.2 hcKhi0.le
          _ = cKhi := mul_one _
      exact mul_le_mul hρ_le hKbd (norm_nonneg _) (le_trans hρ0.le (le_max_left _ _))

/-- **Step 2 (`s24c_linearBlock_step2_annulus`)**:
Smooth regular embedded annulus stretching along fixed rays `‖L σ‖⁻¹ • L σ` from
`(z_pole + δ_w • K w, R_mid • (‖L σ‖⁻¹ • L σ))` (`‖u‖ = 1`) to
`(z_pole + M_u ((c_0 / 2) • σ) + δ_w • K w, L ((c_0 / 2) • σ))` (`‖u‖ = 3 / 2`)
whenever `R_mid < min_{‖σ‖ = 1} ‖L ((c_0 / 2) • σ)‖`, staying in `{R_mid ≤ ‖v‖}`! -/
theorem s24c_linearBlock_step2_annulus
    (z_pole : Euc 2) {M_u L K : Euc 2 →L[ℝ] Euc 2}
    (hL : s24cDet2D L ≠ 0) (hK : s24cDet2D K ≠ 0)
    {c_0 δ_w R_mid : ℝ} (hc0 : 0 < c_0) (hδw0 : 0 < δ_w) (hRmid0 : 0 < R_mid)
    (hRmid_lt : ∀ σ : Euc 2, ‖σ‖ = 1 → (11 / 10 : ℝ) * R_mid < ‖L ((c_0 / 2) • σ)‖) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          euc2ProdToEuc4 (z_pole + δ_w • K q.1.2.1, R_mid • (‖L q.1.1.1‖⁻¹ • L q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (z_pole + M_u ((c_0 / 2) • q.1.1.1) + δ_w • K q.1.2.1,
            L ((c_0 / 2) • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        R_mid ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
        ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ (c_0 / 2) * ‖L‖ ∧
        ‖s24cInv2D L (euc4ToEuc2Prod (A.F z)).2‖ ≤ c_0 / 2 ∧
        (z ∈ cdx25B_openAnnulus → ‖s24cInv2D L (euc4ToEuc2Prod (A.F z)).2‖ < c_0 / 2) ∧
        ‖(euc4ToEuc2Prod (A.F z)).1 - z_pole‖ ≤ (c_0 / 2) * ‖M_u‖ + δ_w * ‖K‖) := by
  let Linv := s24cInv2D L
  let Kinv := s24cInv2D K
  let sOf : Euc4 → ℝ := fun p => 2 * (‖(euc4ToEuc2Prod p).1‖ - 1)
  let F : Euc4 → Euc4 := fun p =>
    let u := (euc4ToEuc2Prod p).1
    let w := (euc4ToEuc2Prod p).2
    let s := sOf p
    let σ : Euc 2 := ‖u‖⁻¹ • u
    let lσ := L σ
    let r_end := (c_0 / 2) * ‖lσ‖
    let r_cur := R_mid + s * (r_end - R_mid)
    euc2ProdToEuc4 (z_pole + (s * (c_0 / 2)) • M_u σ + δ_w • K w, (r_cur * ‖lσ‖⁻¹) • lσ)
  let G : Euc4 → Euc4 := fun y =>
    let x := (euc4ToEuc2Prod y).1
    let v := (euc4ToEuc2Prod y).2
    let lv := Linv v
    let σ : Euc 2 := ‖lv‖⁻¹ • lv
    let r_end := (c_0 / 2) * ‖L σ‖
    let s := (‖v‖ - R_mid) / (r_end - R_mid)
    let u := (1 + s / 2) • σ
    let w := δ_w⁻¹ • Kinv (x - z_pole - (s * (c_0 / 2)) • M_u σ)
    euc2ProdToEuc4 (u, w)
  have hAux : ∀ p ∈ s24cLinAnnOpen,
      let u := (euc4ToEuc2Prod p).1
      let σ : Euc 2 := ‖u‖⁻¹ • u
      let s := sOf p
      ‖σ‖ = 1 ∧ 0 < ‖L σ‖ ∧ (11 / 10 : ℝ) * R_mid < (c_0 / 2) * ‖L σ‖ ∧
      0 < R_mid + s * ((c_0 / 2) * ‖L σ‖ - R_mid) := by
    intro p hmem
    have hupos : 0 < ‖(euc4ToEuc2Prod p).1‖ := by linarith [hmem.1]
    have hσ1 : ‖‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
    have hlt := hRmid_lt _ hσ1
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ c_0 / 2)] at hlt
    have hLpos : 0 < ‖L (‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)‖ := by
      have : 0 < (c_0 / 2) * ‖L (‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)‖ := by linarith
      exact pos_of_mul_pos_right this (by linarith)
    have hs_lo : -(1 / 10 : ℝ) < sOf p := by dsimp only [sOf]; linarith [hmem.1]
    have hrcur : 0 < R_mid + sOf p * ((c_0 / 2) * ‖L (‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)‖ - R_mid) := by
      nlinarith
    exact ⟨hσ1, hLpos, hlt, hrcur⟩
  have hV_norm : ∀ p ∈ s24cLinAnnOpen,
      let u := (euc4ToEuc2Prod p).1
      let σ : Euc 2 := ‖u‖⁻¹ • u
      ‖(euc4ToEuc2Prod (F p)).2‖ = R_mid + sOf p * ((c_0 / 2) * ‖L σ‖ - R_mid) := fun p hmem => by
    obtain ⟨_, hLpos, _, hrcur⟩ := hAux p hmem
    dsimp only [F]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hrcur.le (inv_nonneg.mpr hLpos.le)),
      mul_assoc, inv_mul_cancel₀ hLpos.ne', mul_one]
  have hLeftInv : ∀ p ∈ s24cLinAnnOpen, G (F p) = p := fun p hmem => by
    obtain ⟨hσ1, hLpos, hlt, hrcur⟩ := hAux p hmem
    have hvn := hV_norm p hmem
    set u := (euc4ToEuc2Prod p).1
    set w := (euc4ToEuc2Prod p).2
    set s := sOf p
    set σ : Euc 2 := ‖u‖⁻¹ • u
    set r_cur := R_mid + s * ((c_0 / 2) * ‖L σ‖ - R_mid)
    have hupos : 0 < ‖u‖ := by linarith [hmem.1]
    have hlv_eq : Linv ((r_cur * ‖L σ‖⁻¹) • L σ) = (r_cur * ‖L σ‖⁻¹) • σ := by
      rw [map_smul, s24cInv2D_leftInv hL]
    have hlv_norm : ‖(r_cur * ‖L σ‖⁻¹) • σ‖ = r_cur * ‖L σ‖⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hrcur.le (inv_nonneg.mpr hLpos.le)), hσ1, mul_one]
    have hσ_rec : ‖(r_cur * ‖L σ‖⁻¹) • σ‖⁻¹ • ((r_cur * ‖L σ‖⁻¹) • σ) = σ := by
      rw [hlv_norm, smul_smul, inv_mul_cancel₀ (mul_pos hrcur (inv_pos.mpr hLpos)).ne', one_smul]
    have hs_rec : (r_cur - R_mid) / ((c_0 / 2) * ‖L σ‖ - R_mid) = s := by
      dsimp only [r_cur]; field_simp [(by linarith : (c_0 / 2) * ‖L σ‖ - R_mid ≠ 0)]; ring
    have hu_rec : (1 + s / 2) • σ = u := by
      have h1s : 1 + s / 2 = ‖u‖ := by dsimp only [s, sOf, u]; ring
      rw [h1s]; dsimp only [σ]; rw [smul_smul, mul_inv_cancel₀ hupos.ne', one_smul]
    have hw_rec : δ_w⁻¹ • Kinv (z_pole + (s * (c_0 / 2)) • M_u σ + δ_w • K w - z_pole - (s * (c_0 / 2)) • M_u σ) = w := by
      have hsub : z_pole + (s * (c_0 / 2)) • M_u σ + δ_w • K w - z_pole - (s * (c_0 / 2)) • M_u σ = δ_w • K w := by abel
      rw [hsub, map_smul, s24cInv2D_leftInv hK, smul_smul, inv_mul_cancel₀ hδw0.ne', one_smul]
    dsimp only [G, F]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hvn' : ‖(r_cur * ‖L σ‖⁻¹) • L σ‖ = r_cur := by simpa [F, s, u, σ, r_cur] using hvn
    rw [hlv_eq, hσ_rec, hvn', hs_rec, hu_rec, hw_rec]
    exact euc2ProdToEuc4_euc4ToEuc2Prod p
  have hF_cd : ContDiffOn ℝ ∞ F s24cLinAnnOpen := by
    intro p hmem
    apply ContDiffAt.contDiffWithinAt
    obtain ⟨_, hLpos, _, _⟩ := hAux p hmem
    have hune : (euc4ToEuc2Prod p).1 ≠ 0 := norm_pos_iff.mp (by linarith [hmem.1])
    have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) p :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hunorm_cd := hu_cd.norm ℝ hune
    have hs_cd : ContDiffAt ℝ ∞ sOf p := contDiffAt_const.mul (hunorm_cd.sub contDiffAt_const)
    have hσ_cd := (hunorm_cd.inv (norm_ne_zero_iff.mpr hune)).smul hu_cd
    have hlσ_cd := L.contDiff.contDiffAt.comp p hσ_cd
    have hlσ_ne : L (‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1) ≠ 0 := norm_pos_iff.mp hLpos
    have hlσ_norm := hlσ_cd.norm ℝ hlσ_ne
    have hrcur_cd := contDiffAt_const.add (hs_cd.mul ((contDiffAt_const.mul hlσ_norm).sub contDiffAt_const))
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp p
      (((contDiffAt_const.add ((hs_cd.mul contDiffAt_const).smul (M_u.contDiff.contDiffAt.comp p hσ_cd))).add
          (contDiffAt_const.smul (K.contDiff.contDiffAt.comp p hw_cd))).prodMk
        ((hrcur_cd.mul (hlσ_norm.inv (norm_ne_zero_iff.mpr hlσ_ne))).smul hlσ_cd))
  have hG_cd : ∀ p ∈ s24cLinAnnOpen, ContDiffAt ℝ ∞ G (F p) := by
    intro p hmem
    set y := F p
    obtain ⟨hσ1, hLpos, hlt, hrcur⟩ := hAux p hmem
    have hvn := hV_norm p hmem
    set σ : Euc 2 := ‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1
    have hvne : (euc4ToEuc2Prod y).2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hvn; linarith
    have hlv_val : Linv (euc4ToEuc2Prod y).2 = ((R_mid + sOf p * ((c_0 / 2) * ‖L σ‖ - R_mid)) * ‖L σ‖⁻¹) • σ := by
      change Linv (((R_mid + sOf p * ((c_0 / 2) * ‖L σ‖ - R_mid)) * ‖L σ‖⁻¹) • L σ) = _
      rw [map_smul, s24cInv2D_leftInv hL]
    have hlv_ne : Linv (euc4ToEuc2Prod y).2 ≠ 0 := by
      rw [hlv_val]
      exact smul_ne_zero (mul_pos hrcur (inv_pos.mpr hLpos)).ne' (norm_pos_iff.mp (by rw [hσ1]; norm_num))
    have hσ_val : ‖Linv (euc4ToEuc2Prod y).2‖⁻¹ • Linv (euc4ToEuc2Prod y).2 = σ := by
      rw [hlv_val, norm_smul, Real.norm_of_nonneg (mul_nonneg hrcur.le (inv_nonneg.mpr hLpos.le)),
        hσ1, mul_one, smul_smul, inv_mul_cancel₀ (mul_pos hrcur (inv_pos.mpr hLpos)).ne', one_smul]
    have hx_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) y :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hv_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) y :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hlv_cd := Linv.contDiff.contDiffAt.comp y hv_cd
    have hσ_cd := ((hlv_cd.norm ℝ hlv_ne).inv (norm_ne_zero_iff.mpr hlv_ne)).smul hlv_cd
    have hlσ_cd := L.contDiff.contDiffAt.comp y hσ_cd
    have hlσ_ne : L (‖Linv (euc4ToEuc2Prod y).2‖⁻¹ • Linv (euc4ToEuc2Prod y).2) ≠ 0 := by
      rw [hσ_val]; exact norm_pos_iff.mp hLpos
    have hden_ne : (c_0 / 2) * ‖L (‖Linv (euc4ToEuc2Prod y).2‖⁻¹ • Linv (euc4ToEuc2Prod y).2)‖ - R_mid ≠ 0 := by
      rw [hσ_val]
      exact (by linarith : (0 : ℝ) < (c_0 / 2) * ‖L σ‖ - R_mid).ne'
    have hs_cd := ((hv_cd.norm ℝ hvne).sub contDiffAt_const).div
      ((contDiffAt_const.mul (hlσ_cd.norm ℝ hlσ_ne)).sub contDiffAt_const) hden_ne
    have hu_cd := (contDiffAt_const.add (hs_cd.div_const 2)).smul hσ_cd
    have hw_cd := contDiffAt_const.smul (Kinv.contDiff.contDiffAt.comp y
      ((hx_cd.sub contDiffAt_const).sub ((hs_cd.mul contDiffAt_const).smul (M_u.contDiff.contDiffAt.comp y hσ_cd))))
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp y (hu_cd.prodMk hw_cd)
  have hBij : ∀ p ∈ s24cLinAnnOpen, Function.Bijective (fderiv ℝ F p) := fun p hmem => by
    refine s24c_bijective_fderiv_of_leftInv
      (hF_cd.contDiffAt (s24cLinAnnOpen_isOpen.mem_nhds hmem)) (hG_cd p hmem) ?_
    filter_upwards [s24cLinAnnOpen_isOpen.mem_nhds hmem] with q hq
    exact hLeftInv q hq
  refine ⟨{
    U := s24cLinAnnOpen
    F := F
    hU := s24cLinAnnOpen_isOpen
    hSub := s24cLinAnnOpen_sub
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd
    hbij := fun p hp => by simpa [chartAt, Function.comp_def] using hBij p hp
    hinj := fun p₁ hp₁ p₂ hp₂ hEq => by
      rw [← hLeftInv p₁ (s24cLinAnnOpen_sub hp₁), hEq, hLeftInv p₂ (s24cLinAnnOpen_sub hp₂)] },
    ?_, ?_, ?_⟩
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hs0 : sOf (handleToEuc4 q.1) = 0 := by
      dsimp only [sOf, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq1]; norm_num
    dsimp only [F]
    rw [hs0]
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hq1, inv_one, one_smul, zero_mul,
      zero_smul, add_zero, smul_smul]
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hs1 : sOf (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = 1 := by
      dsimp only [sOf]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num), hq1]; norm_num
    have hσ : ‖(3 / 2 : ℝ) • q.1.1.1‖⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hq1, mul_one, smul_smul,
        inv_mul_cancel₀ (by norm_num), one_smul]
    have hLne : ‖L q.1.1.1‖ ≠ 0 := by
      have hlt := hRmid_lt q.1.1.1 hq1
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ c_0 / 2)] at hlt
      exact (pos_of_mul_pos_right (by linarith) (by linarith)).ne'
    dsimp only [F]
    rw [hs1]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hσ, one_mul, add_sub_cancel]
    rw [map_smul, map_smul]
    congr 2
    rw [mul_assoc, mul_inv_cancel₀ hLne, mul_one]
  · intro z hz
    have hvn := hV_norm z (s24cLinAnnOpen_sub hz)
    obtain ⟨hσ1, hLpos, hlt, hrcur⟩ := hAux z (s24cLinAnnOpen_sub hz)
    set σ : Euc 2 := ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
    have hs0 : 0 ≤ sOf z := by dsimp only [sOf]; linarith [hz.1]
    have hs1 : sOf z ≤ 1 := by dsimp only [sOf]; linarith [hz.2.1]
    have hrcur_le : R_mid + sOf z * ((c_0 / 2) * ‖L σ‖ - R_mid) ≤ (c_0 / 2) * ‖L σ‖ := by
      nlinarith
    have hLσ_le : ‖L σ‖ ≤ ‖L‖ := by
      calc ‖L σ‖ ≤ ‖L‖ * ‖σ‖ := L.le_opNorm σ
        _ = ‖L‖ := by rw [hσ1, mul_one]
    have hLinv_norm : ‖s24cInv2D L (euc4ToEuc2Prod (F z)).2‖ =
        (R_mid + sOf z * ((c_0 / 2) * ‖L σ‖ - R_mid)) * ‖L σ‖⁻¹ := by
      dsimp only [F]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, map_smul, s24cInv2D_leftInv hL, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hrcur.le (inv_nonneg.mpr hLpos.le)), hσ1, mul_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hvn]; nlinarith
    · rw [hvn]
      exact hrcur_le.trans (mul_le_mul_of_nonneg_left hLσ_le (by linarith))
    · change ‖s24cInv2D L (euc4ToEuc2Prod (F z)).2‖ ≤ c_0 / 2
      rw [hLinv_norm]
      calc (R_mid + sOf z * ((c_0 / 2) * ‖L σ‖ - R_mid)) * ‖L σ‖⁻¹
          ≤ ((c_0 / 2) * ‖L σ‖) * ‖L σ‖⁻¹ := mul_le_mul_of_nonneg_right hrcur_le (inv_nonneg.mpr hLpos.le)
        _ = c_0 / 2 := by rw [mul_assoc, mul_inv_cancel₀ hLpos.ne', mul_one]
    · intro hopen
      change ‖s24cInv2D L (euc4ToEuc2Prod (F z)).2‖ < c_0 / 2
      rw [hLinv_norm]
      have hs_lt : sOf z < 1 := by dsimp only [sOf]; linarith [hopen.2.1]
      have hrcur_lt : R_mid + sOf z * ((c_0 / 2) * ‖L σ‖ - R_mid) < (c_0 / 2) * ‖L σ‖ := by nlinarith
      calc (R_mid + sOf z * ((c_0 / 2) * ‖L σ‖ - R_mid)) * ‖L σ‖⁻¹
          < ((c_0 / 2) * ‖L σ‖) * ‖L σ‖⁻¹ := mul_lt_mul_of_pos_right hrcur_lt (inv_pos.mpr hLpos)
        _ = c_0 / 2 := by rw [mul_assoc, mul_inv_cancel₀ hLpos.ne', mul_one]
    · change ‖(euc4ToEuc2Prod (F z)).1 - z_pole‖ ≤ (c_0 / 2) * ‖M_u‖ + δ_w * ‖K‖
      dsimp only [F]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, show z_pole + (sOf z * (c_0 / 2)) • M_u σ +
        δ_w • K (euc4ToEuc2Prod z).2 - z_pole = (sOf z * (c_0 / 2)) • M_u σ + δ_w • K (euc4ToEuc2Prod z).2 by abel]
      have h1 : ‖(sOf z * (c_0 / 2)) • M_u σ‖ ≤ (c_0 / 2) * ‖M_u‖ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hs0 (by linarith))]
        calc sOf z * (c_0 / 2) * ‖M_u σ‖ ≤ (1 * (c_0 / 2)) * (‖M_u‖ * ‖σ‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hs1 (by linarith)) (M_u.le_opNorm σ) (norm_nonneg _) (by linarith)
          _ = (c_0 / 2) * ‖M_u‖ := by rw [hσ1, one_mul, mul_one]
      have h2 : ‖δ_w • K (euc4ToEuc2Prod z).2‖ ≤ δ_w * ‖K‖ := by
        rw [norm_smul, Real.norm_of_nonneg hδw0.le]
        calc δ_w * ‖K (euc4ToEuc2Prod z).2‖ ≤ δ_w * (‖K‖ * ‖(euc4ToEuc2Prod z).2‖) :=
              mul_le_mul_of_nonneg_left (K.le_opNorm _) hδw0.le
          _ ≤ δ_w * (‖K‖ * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.2.2 (norm_nonneg _)) hδw0.le
          _ = δ_w * ‖K‖ := by rw [mul_one]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Step 3 (`s24c_linearBlock_step3_annulus`)**:
Exact Schur-cancellation shear connecting
`(z_pole + M_u ((c_0 / 2) • σ) + δ_w • K w, L ((c_0 / 2) • σ))` (`‖u‖ = 1`)
directly to the full linearized transverse donor rim
`(z_pole + M_u (c_0 • σ) + C_u (δ_w • w), L (c_0 • σ) + C_v (δ_w • w))` (`‖u‖ = 3 / 2`),
where `K = C_u - M_u ∘ L⁻¹ ∘ C_v` cancels the `τ(s)`-terms identically in the closed-form inverse! -/
theorem s24c_linearBlock_step3_annulus
    (z_pole : Euc 2) {M_u C_u L C_v : Euc 2 →L[ℝ] Euc 2}
    (hL : s24cDet2D L ≠ 0)
    (hK : s24cDet2D (C_u - M_u.comp ((s24cInv2D L).comp C_v)) ≠ 0)
    {c_0 : ℝ} (hc0 : 0 < c_0)
    (R_floor : ℝ) (hRfloor : ∀ σ : Euc 2, ‖σ‖ = 1 → R_floor < ‖L ((c_0 / 2) • σ)‖) :
    let K := C_u - M_u.comp ((s24cInv2D L).comp C_v)
    ∃ δ_max > (0 : ℝ), ∀ {δ_w : ℝ}, 0 < δ_w → δ_w ≤ δ_max →
      ∃ A : Cdx25B2RegularAnnulus Euc4,
        (∀ q : attachingRegion,
          A.F (handleToEuc4 q.1) =
            euc2ProdToEuc4 (z_pole + M_u ((c_0 / 2) • q.1.1.1) + δ_w • K q.1.2.1,
              L ((c_0 / 2) • q.1.1.1))) ∧
        (∀ q : attachingRegion,
          A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            euc2ProdToEuc4 (z_pole + M_u (c_0 • q.1.1.1) + C_u (δ_w • q.1.2.1),
              L (c_0 • q.1.1.1) + C_v (δ_w • q.1.2.1))) ∧
        (∀ z ∈ cdx25B_annulus,
          R_floor < ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
          c_0 / 2 ≤ ‖s24cInv2D L (euc4ToEuc2Prod (A.F z)).2‖ ∧
          (z ∈ cdx25B_openAnnulus →
            ‖s24cInv2D L ((euc4ToEuc2Prod (A.F z)).2 -
              C_v (s24cInv2D K ((euc4ToEuc2Prod (A.F z)).1 - z_pole -
                M_u (s24cInv2D L (euc4ToEuc2Prod (A.F z)).2))))‖ < c_0) ∧
          ‖(euc4ToEuc2Prod (A.F z)).1 - z_pole‖ ≤
            c_0 * ‖M_u‖ + δ_w * (‖K‖ + ‖M_u‖ * ‖s24cInv2D L‖ * ‖C_v‖) ∧
          ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ c_0 * ‖L‖ + δ_w * ‖C_v‖) := by
  intro K
  let Linv := s24cInv2D L
  let Kinv := s24cInv2D K
  -- Uniform lower gap `g_min > 0` for `‖L ((c_0 / 2) • σ)‖ - R_floor` on compact `S¹`:
  have hS1_cpt : IsCompact (Metric.sphere (0 : Euc 2) 1) := isCompact_sphere 0 1
  have hS1_ne : (Metric.sphere (0 : Euc 2) 1).Nonempty := ⟨s24cE0, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖s24cE0‖ ^ 2 = 1 := by rw [s24c_euc2_norm_sq']; simp [s24cE0]
    nlinarith [norm_nonneg s24cE0]⟩
  obtain ⟨σ₀, hσ₀, hσ₀_min⟩ := hS1_cpt.exists_isMinOn hS1_ne
    ((L.continuous.comp (continuous_const.smul continuous_id)).norm.continuousOn)
  set r_min := ‖L ((c_0 / 2) • σ₀)‖
  have hrmin_gt : R_floor < r_min := hRfloor σ₀ (mem_sphere_zero_iff_norm.mp hσ₀)
  have hL_ge : ∀ σ : Euc 2, ‖σ‖ = 1 → r_min ≤ ‖L ((c_0 / 2) • σ)‖ := fun σ hσ =>
    hσ₀_min (mem_sphere_zero_iff_norm.mpr hσ)
  -- Uniform bound `M_τ > 0` on `|deriv Real.smoothTransition t|`:
  have hMτ_ex : ∃ M_τ : ℝ, 0 < M_τ ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_τ := by
    have hcont : Continuous (fun t : ℝ => |deriv Real.smoothTransition t|) :=
      ((Real.smoothTransition.contDiff (n := ∞)).continuous_deriv (by simp)).abs
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont.continuousOn
    refine ⟨|deriv Real.smoothTransition t₀| + 1, by positivity, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · linarith [ht₀ ht]
    · have hz : deriv Real.smoothTransition t = 0 := by
        rcases not_and_or.mp ht with hlt | hgt
        · push Not at hlt
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
            Filter.Eventually.mono ((isOpen_lt continuous_id continuous_const).mem_nhds hlt)
              fun x hx => Real.smoothTransition.zero_of_nonpos hx.le
          rw [hev.deriv_eq, deriv_const]
        · push Not at hgt
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
            Filter.Eventually.mono ((isOpen_lt continuous_const continuous_id).mem_nhds hgt)
              fun x hx => Real.smoothTransition.one_of_one_le hx.le
          rw [hev.deriv_eq, deriv_const]
      rw [hz, abs_zero]; positivity
  obtain ⟨M_τ, hMτ0, hMτ_bd⟩ := hMτ_ex
  let B_op : ℝ := ‖Linv‖ * ‖C_v‖ + 1
  let δ_max : ℝ := min ((r_min - R_floor) / (4 * (‖C_v‖ + 1))) (c_0 / (16 * M_τ * B_op))
  have hδmax0 : 0 < δ_max := lt_min (div_pos (by linarith) (by positivity)) (div_pos hc0 (by positivity))
  refine ⟨δ_max, hδmax0, fun {δ_w} hδw0 hδw_le => ?_⟩
  let sOf : Euc4 → ℝ := fun p => 2 * (‖(euc4ToEuc2Prod p).1‖ - 1)
  let τOf : Euc4 → ℝ := fun p => Real.smoothTransition (sOf p)
  let wDon : Euc4 → Euc 2 := fun p => ((c_0 / 2) * (1 + sOf p) * ‖(euc4ToEuc2Prod p).1‖⁻¹) • (euc4ToEuc2Prod p).1
  let F : Euc4 → Euc4 := fun p =>
    let w := (euc4ToEuc2Prod p).2
    let τ := τOf p
    let wd := wDon p
    euc2ProdToEuc4
      (z_pole + M_u wd + δ_w • K w + (τ * δ_w) • M_u (Linv (C_v w)),
       L wd + (τ * δ_w) • C_v w)
  have hK_id : ∀ v : Euc 2, K v + M_u (Linv (C_v v)) = C_u v := fun v => by
    dsimp only [K]; simp [sub_add_cancel]
  -- Exact Schur cancellation recovers `w` directly from `F p`:
  have hSchur_w : ∀ p : Euc4,
      δ_w⁻¹ • Kinv ((euc4ToEuc2Prod (F p)).1 - z_pole - M_u (Linv (euc4ToEuc2Prod (F p)).2)) =
        (euc4ToEuc2Prod p).2 := fun p => by
    dsimp only [F]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, map_add, map_smul, s24cInv2D_leftInv hL]
    have hsub : z_pole + M_u (wDon p) + δ_w • K (euc4ToEuc2Prod p).2 +
        (τOf p * δ_w) • M_u (Linv (C_v (euc4ToEuc2Prod p).2)) - z_pole -
        (M_u (wDon p) + (τOf p * δ_w) • M_u (Linv (C_v (euc4ToEuc2Prod p).2))) =
        δ_w • K (euc4ToEuc2Prod p).2 := by abel
    rw [hsub, map_smul, s24cInv2D_leftInv hK, smul_smul, inv_mul_cancel₀ hδw0.ne', one_smul]
  -- Norm of `wDon p` is `(c_0 / 2) * (1 + sOf p) = c_0 * (‖u‖ - 1/2)`:
  have hwDon_eq : ∀ p ∈ s24cLinAnnOpen,
      wDon p = (c_0 * (‖(euc4ToEuc2Prod p).1‖ - 1 / 2) * ‖(euc4ToEuc2Prod p).1‖⁻¹) • (euc4ToEuc2Prod p).1 ∧
      ‖wDon p‖ = c_0 * (‖(euc4ToEuc2Prod p).1‖ - 1 / 2) := fun p hmem => by
    have hupos : 0 < ‖(euc4ToEuc2Prod p).1‖ := by linarith [hmem.1]
    have h1 : (c_0 / 2) * (1 + sOf p) = c_0 * (‖(euc4ToEuc2Prod p).1‖ - 1 / 2) := by
      dsimp only [sOf]; ring
    have heq : wDon p = (c_0 * (‖(euc4ToEuc2Prod p).1‖ - 1 / 2) * ‖(euc4ToEuc2Prod p).1‖⁻¹) • (euc4ToEuc2Prod p).1 := by
      dsimp only [wDon]; rw [h1]
    refine ⟨heq, ?_⟩
    rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc0.le (by linarith [hmem.1])) (inv_nonneg.mpr hupos.le)),
      mul_assoc, inv_mul_cancel₀ hupos.ne', mul_one]
  -- `wDon` is expansive in `u`: for `p₁, p₂ ∈ s24cLinAnnOpen`, `(c_0 / 3) * ‖u₁ - u₂‖ ≤ ‖wDon p₁ - wDon p₂‖`!
  -- Actually even simpler: compare `u ↦ wDon(u)` via `r(u) = c_0 * (‖u‖ - 1/2)`:
  -- `wDon(u) = (c_0 - (c_0 / 2) / ‖u‖) • u`, and `u ↦ u / ‖u‖` has `‖u₁/‖u₁‖ - u₂/‖u₂‖‖ ≤ 2 / (19/20) * ‖u₁ - u₂‖`,
  -- Wait: EVEN SIMPLER! Since `‖wDon p₁ - wDon p₂‖ ≥ |‖wDon p₁‖ - ‖wDon p₂‖| = c_0 * |‖u₁‖ - ‖u₂‖|`,
  -- and `|τOf p₁ - τOf p₂| ≤ 2 * M_τ * |‖u₁‖ - ‖u₂‖|`, we ONLY need the radial difference `|‖u₁‖ - ‖u₂‖|`!!
  have hInj : Set.InjOn F cdx25B_annulus := fun p₁ hp₁ p₂ hp₂ hEq => by
    have hw_eq : (euc4ToEuc2Prod p₁).2 = (euc4ToEuc2Prod p₂).2 := by
      rw [← hSchur_w p₁, hEq, hSchur_w p₂]
    set w := (euc4ToEuc2Prod p₁).2
    have hV_eq : L (wDon p₁) + (τOf p₁ * δ_w) • C_v w = L (wDon p₂) + (τOf p₂ * δ_w) • C_v w := by
      have h2 := congrArg (fun y : Euc4 => (euc4ToEuc2Prod y).2) hEq
      simpa [F, hw_eq, w] using h2
    have hdiff : wDon p₁ - wDon p₂ = ((τOf p₂ - τOf p₁) * δ_w) • Linv (C_v w) := by
      have h1 : L (wDon p₁ - wDon p₂) = ((τOf p₂ - τOf p₁) * δ_w) • C_v w := by
        rw [map_sub]; calc L (wDon p₁) - L (wDon p₂) = (τOf p₂ * δ_w) • C_v w - (τOf p₁ * δ_w) • C_v w := by
              have := congrArg (fun x => x - L (wDon p₂) - (τOf p₁ * δ_w) • C_v w) hV_eq
              simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
          _ = ((τOf p₂ - τOf p₁) * δ_w) • C_v w := by rw [sub_mul, sub_smul]
      have h2 := congrArg Linv h1
      rw [s24cInv2D_leftInv hL, map_smul] at h2
      exact h2
    have hrad_diff : c_0 * |‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖| ≤ ‖wDon p₁ - wDon p₂‖ := by
      have hn1 := (hwDon_eq p₁ (s24cLinAnnOpen_sub hp₁)).2
      have hn2 := (hwDon_eq p₂ (s24cLinAnnOpen_sub hp₂)).2
      calc c_0 * |‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖|
          = |c_0 * (‖(euc4ToEuc2Prod p₁).1‖ - 1 / 2) - c_0 * (‖(euc4ToEuc2Prod p₂).1‖ - 1 / 2)| := by
              rw [show c_0 * (‖(euc4ToEuc2Prod p₁).1‖ - 1 / 2) - c_0 * (‖(euc4ToEuc2Prod p₂).1‖ - 1 / 2) =
                c_0 * (‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖) by ring, abs_mul, abs_of_pos hc0]
        _ = |‖wDon p₁‖ - ‖wDon p₂‖| := by rw [hn1, hn2]
        _ ≤ ‖wDon p₁ - wDon p₂‖ := abs_norm_sub_norm_le _ _
    have hτ_lip : |τOf p₂ - τOf p₁| ≤ 2 * M_τ * |‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖| := by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := Real.smoothTransition) (C := M_τ)
        (fun x _ => (Real.smoothTransition.contDiff (n := ∞)).differentiable (by simp) x)
        (fun x _ => by simpa [Real.norm_eq_abs] using hMτ_bd x)
        convex_univ (mem_univ (sOf p₁)) (mem_univ (sOf p₂))
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hsdiff : |sOf p₂ - sOf p₁| = 2 * |‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖| := by
        dsimp only [sOf]
        rw [show 2 * (‖(euc4ToEuc2Prod p₂).1‖ - 1) - 2 * (‖(euc4ToEuc2Prod p₁).1‖ - 1) =
          -(2 * (‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖)) by ring,
          abs_neg, abs_mul, abs_of_pos two_pos]
      rw [hsdiff] at hmv
      linarith
    have hCv_bd : ‖Linv (C_v w)‖ ≤ B_op := by
      calc ‖Linv (C_v w)‖ ≤ ‖Linv‖ * ‖C_v w‖ := Linv.le_opNorm _
        _ ≤ ‖Linv‖ * (‖C_v‖ * ‖w‖) := mul_le_mul_of_nonneg_left (C_v.le_opNorm w) (norm_nonneg _)
        _ ≤ ‖Linv‖ * (‖C_v‖ * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hp₁.2.2 (norm_nonneg _)) (norm_nonneg _)
        _ ≤ B_op := by dsimp only [B_op]; linarith
    have hnorm_rhs : ‖wDon p₁ - wDon p₂‖ ≤ 2 * M_τ * δ_w * B_op * |‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖| := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδw0]
      calc |τOf p₂ - τOf p₁| * δ_w * ‖Linv (C_v w)‖
          ≤ (2 * M_τ * |‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖|) * δ_w * B_op := by
            have h1 := mul_le_mul_of_nonneg_right hτ_lip hδw0.le
            exact mul_le_mul h1 hCv_bd (norm_nonneg _) (by positivity)
        _ = 2 * M_τ * δ_w * B_op * |‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖| := by ring
    have hsmall : 2 * M_τ * δ_w * B_op < c_0 := by
      have hle2 : δ_w ≤ c_0 / (16 * M_τ * B_op) := hδw_le.trans (min_le_right _ _)
      have hpos_den : 0 < 16 * M_τ * B_op := by dsimp only [B_op]; positivity
      have hmul := mul_le_mul_of_nonneg_right hle2 hpos_den.le
      rw [div_mul_cancel₀ _ hpos_den.ne'] at hmul
      nlinarith [hc0, hMτ0, hδw0]
    have hnorm_eq : ‖(euc4ToEuc2Prod p₁).1‖ = ‖(euc4ToEuc2Prod p₂).1‖ := by
      have habs0 : |‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖| = 0 := by
        nlinarith [hrad_diff, hnorm_rhs, hsmall, abs_nonneg (‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖)]
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    have hτ_eq : τOf p₁ = τOf p₂ := by dsimp only [τOf, sOf]; rw [hnorm_eq]
    have hwd_eq : wDon p₁ = wDon p₂ := by
      rw [sub_eq_zero.mp (by rw [hdiff, hτ_eq, sub_self, zero_mul, zero_smul])]
    have hu_eq : (euc4ToEuc2Prod p₁).1 = (euc4ToEuc2Prod p₂).1 := by
      have h1 := (hwDon_eq p₁ (s24cLinAnnOpen_sub hp₁)).1
      have h2 := (hwDon_eq p₂ (s24cLinAnnOpen_sub hp₂)).1
      rw [h1, h2, hnorm_eq] at hwd_eq
      have hsc_pos : 0 < c_0 * (‖(euc4ToEuc2Prod p₂).1‖ - 1 / 2) * ‖(euc4ToEuc2Prod p₂).1‖⁻¹ := by
        have : (1 : ℝ) ≤ ‖(euc4ToEuc2Prod p₂).1‖ := hp₂.1
        positivity
      exact smul_right_injective (Euc 2) hsc_pos.ne' hwd_eq
    exact euc4ToEuc2Prod.injective (Prod.ext hu_eq hw_eq)
  -- `ContDiffOn` of `F` on `s24cLinAnnOpen`:
  have hF_cd : ContDiffOn ℝ ∞ F s24cLinAnnOpen := by
    intro p hmem
    apply ContDiffAt.contDiffWithinAt
    have hune : (euc4ToEuc2Prod p).1 ≠ 0 := norm_pos_iff.mp (by linarith [hmem.1])
    have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) p :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hunorm_cd := hu_cd.norm ℝ hune
    have hs_cd : ContDiffAt ℝ ∞ sOf p := contDiffAt_const.mul (hunorm_cd.sub contDiffAt_const)
    have hτ_cd : ContDiffAt ℝ ∞ τOf p := Real.smoothTransition.contDiff.contDiffAt.comp p hs_cd
    have hwd_cd : ContDiffAt ℝ ∞ wDon p :=
      ((contDiffAt_const.mul (contDiffAt_const.add hs_cd)).mul
        (hunorm_cd.inv (norm_ne_zero_iff.mpr hune))).smul hu_cd
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp p
      ((((contDiffAt_const.add (M_u.contDiff.contDiffAt.comp p hwd_cd)).add
          (contDiffAt_const.smul (K.contDiff.contDiffAt.comp p hw_cd))).add
          ((hτ_cd.mul contDiffAt_const).smul
            ((M_u.comp (Linv.comp C_v)).contDiff.contDiffAt.comp p hw_cd))).prodMk
        ((L.contDiff.contDiffAt.comp p hwd_cd).add
          ((hτ_cd.mul contDiffAt_const).smul (C_v.contDiff.contDiffAt.comp p hw_cd))))
  -- Everywhere bijective `fderiv` on `s24cLinAnnOpen` via direct kernel = 0 (exact Schur cancellation!):
  have hBij : ∀ p ∈ s24cLinAnnOpen, Function.Bijective (fderiv ℝ F p) := fun p hmem => by
    have hinj_fd : Function.Injective (fderiv ℝ F p) := by
      rw [injective_iff_map_eq_zero]
      intro d hd
      have hF_diff : DifferentiableAt ℝ F p :=
        (hF_cd.contDiffAt (s24cLinAnnOpen_isOpen.mem_nhds hmem)).differentiableAt (by simp)
      -- 1. Schur linear projection recovers `d_w = (euc4ToEuc2Prod d).2 = 0`!
      let P_schur : Euc4 →L[ℝ] Euc 2 :=
        δ_w⁻¹ • (Kinv.comp (euc4FstCLM - M_u.comp (Linv.comp euc4SndCLM)))
      have hSchur_eq : P_schur ∘ F = fun q : Euc4 => (euc4ToEuc2Prod q).2 + δ_w⁻¹ • Kinv z_pole := by
        funext q
        have h1 := hSchur_w q
        change δ_w⁻¹ • Kinv ((euc4ToEuc2Prod (F q)).1 - M_u (Linv (euc4ToEuc2Prod (F q)).2)) = _
        have hEq : (euc4ToEuc2Prod (F q)).1 - M_u (Linv (euc4ToEuc2Prod (F q)).2) =
            ((euc4ToEuc2Prod (F q)).1 - z_pole - M_u (Linv (euc4ToEuc2Prod (F q)).2)) + z_pole := by abel
        rw [hEq, map_add, smul_add, h1]
      have hdw0 : (euc4ToEuc2Prod d).2 = 0 := by
        have h1 : fderiv ℝ (P_schur ∘ F) p d = 0 := by
          rw [fderiv_comp p P_schur.differentiableAt hF_diff, ContinuousLinearMap.fderiv,
            ContinuousLinearMap.comp_apply, hd, map_zero]
        have h2 : fderiv ℝ (fun q : Euc4 => (euc4ToEuc2Prod q).2 + δ_w⁻¹ • Kinv z_pole) p d =
            (euc4ToEuc2Prod d).2 := by
          have ha : HasFDerivAt (fun q : Euc4 => euc4SndCLM q + δ_w⁻¹ • Kinv z_pole) euc4SndCLM p := by
            simpa using euc4SndCLM.hasFDerivAt.add (hasFDerivAt_const (δ_w⁻¹ • Kinv z_pole) p)
          simpa using congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L d) ha.fderiv
        rw [hSchur_eq] at h1
        exact h2.symm.trans h1
      -- 2. Differentiate `Linv ∘ euc4SndCLM ∘ F`:
      have hune : (euc4ToEuc2Prod p).1 ≠ 0 := norm_pos_iff.mp (by linarith [hmem.1])
      have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
        (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
      have hw_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) p :=
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
      have hunorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p := hu_cd.norm ℝ hune
      have hs_cd : ContDiffAt ℝ ∞ sOf p := contDiffAt_const.mul (hunorm_cd.sub contDiffAt_const)
      have hτ_cd : ContDiffAt ℝ ∞ τOf p := Real.smoothTransition.contDiff.contDiffAt.comp p hs_cd
      have hwd_cd : ContDiffAt ℝ ∞ wDon p :=
        ((contDiffAt_const.mul (contDiffAt_const.add hs_cd)).mul
          (hunorm_cd.inv (norm_ne_zero_iff.mpr hune))).smul hu_cd
      have hwd_ne : wDon p ≠ 0 := by
        have hpos : 0 < ‖wDon p‖ := by rw [(hwDon_eq p hmem).2]; nlinarith [hc0, hmem.1]
        exact norm_pos_iff.mp hpos
      have hLinvV_eq : (Linv.comp euc4SndCLM) ∘ F =
          fun q => wDon q + (τOf q * δ_w) • Linv (C_v (euc4ToEuc2Prod q).2) := by
        funext q
        change Linv (L (wDon q) + (τOf q * δ_w) • C_v (euc4ToEuc2Prod q).2) = _
        rw [map_add, map_smul, s24cInv2D_leftInv hL]
      have hfd_wDon : fderiv ℝ wDon p d + ((fderiv ℝ τOf p d) * δ_w) • Linv (C_v (euc4ToEuc2Prod p).2) = 0 := by
        have h0 : fderiv ℝ ((Linv.comp euc4SndCLM) ∘ F) p d = 0 := by
          rw [fderiv_comp p (Linv.comp euc4SndCLM).differentiableAt hF_diff, ContinuousLinearMap.fderiv,
            ContinuousLinearMap.comp_apply, hd, map_zero]
        rw [hLinvV_eq] at h0
        have hdiff_wd := hwd_cd.differentiableAt (by simp)
        have hdiff_sc : DifferentiableAt ℝ (fun q => τOf q * δ_w) p :=
          (hτ_cd.mul contDiffAt_const).differentiableAt (by simp)
        have hdiff_cv : DifferentiableAt ℝ (fun q => Linv (C_v (euc4ToEuc2Prod q).2)) p :=
          ((Linv.comp C_v).comp euc4SndCLM).differentiableAt
        have hfd_cv : fderiv ℝ (fun q => Linv (C_v (euc4ToEuc2Prod q).2)) p d = 0 := by
          change fderiv ℝ ((Linv.comp C_v).comp euc4SndCLM) p d = 0
          rw [ContinuousLinearMap.fderiv]
          change Linv (C_v (euc4ToEuc2Prod d).2) = 0
          rw [hdw0, map_zero, map_zero]
        have hfd_sc : fderiv ℝ (fun q => τOf q * δ_w) p d = fderiv ℝ τOf p d * δ_w := by
          have := (hτ_cd.differentiableAt (by simp)).hasFDerivAt.mul_const δ_w
          simpa using congrArg (fun L : Euc4 →L[ℝ] ℝ => L d) this.fderiv
        have hsm := (hdiff_sc.hasFDerivAt.smul hdiff_cv.hasFDerivAt).fderiv
        have hadd := (hdiff_wd.hasFDerivAt.add (hdiff_sc.smul hdiff_cv).hasFDerivAt).fderiv
        have heval := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L d) hadd
        rw [h0] at heval
        simp only [ContinuousLinearMap.add_apply] at heval
        rw [hsm] at heval
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.smul_apply, hfd_cv, smul_zero, zero_add, hfd_sc] at heval
        exact heval.symm
      set dr := fderiv ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p d
      have hfd_τ : fderiv ℝ τOf p d = deriv Real.smoothTransition (sOf p) * (2 * dr) := by
        have hs_fd : HasFDerivAt sOf ((2 : ℝ) • fderiv ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p) p := by
          have hsub := (hunorm_cd.differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) p)
          simpa using hsub.const_mul (2 : ℝ)
        have hτ_fd := ((Real.smoothTransition.contDiff (n := ∞)).differentiable (by simp) (sOf p)).hasDerivAt.comp_hasFDerivAt p hs_fd
        simpa [dr] using congrArg (fun L : Euc4 →L[ℝ] ℝ => L d) hτ_fd.fderiv
      have hfd_wd_norm : fderiv ℝ (fun q : Euc4 => ‖wDon q‖) p d = c_0 * dr := by
        have hev : (fun q : Euc4 => ‖wDon q‖) =ᶠ[𝓝 p] fun q => c_0 * (‖(euc4ToEuc2Prod q).1‖ - 1 / 2) := by
          filter_upwards [s24cLinAnnOpen_isOpen.mem_nhds hmem] with q hq
          exact (hwDon_eq q hq).2
        rw [hev.fderiv_eq]
        have hlin : HasFDerivAt (fun q : Euc4 => c_0 * (‖(euc4ToEuc2Prod q).1‖ - 1 / 2))
            (c_0 • fderiv ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p) p := by
          have hsub := (hunorm_cd.differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_const (1 / 2 : ℝ) p)
          simpa using hsub.const_mul c_0
        simpa [dr] using congrArg (fun L : Euc4 →L[ℝ] ℝ => L d) hlin.fderiv
      have hnorm_le_wd : |c_0 * dr| ≤ ‖fderiv ℝ wDon p d‖ := by
        rw [← hfd_wd_norm]
        have hnorm_fd : DifferentiableAt ℝ (norm : Euc 2 → ℝ) (wDon p) :=
          (contDiffAt_id.norm ℝ hwd_ne).differentiableAt (by simp)
        have hcomp : fderiv ℝ (fun q : Euc4 => ‖wDon q‖) p d =
            fderiv ℝ (norm : Euc 2 → ℝ) (wDon p) (fderiv ℝ wDon p d) := by
          change fderiv ℝ (norm ∘ wDon) p d = _
          rw [fderiv_comp p hnorm_fd (hwd_cd.differentiableAt (by simp)), ContinuousLinearMap.comp_apply]
        rw [hcomp, ← Real.norm_eq_abs]
        have hlip : ‖fderiv ℝ (norm : Euc 2 → ℝ) (wDon p)‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
          have hhas := hnorm_fd.hasFDerivAt
          have hlim : Filter.Tendsto (fun t : ℝ => ‖(t⁻¹ : ℝ) • (‖wDon p + t • v‖ - ‖wDon p‖)‖)
              (nhdsWithin 0 (Ioi 0)) (𝓝 ‖fderiv ℝ (norm : Euc 2 → ℝ) (wDon p) v‖) := by
            have hcurve : HasDerivAt (fun t : ℝ => ‖wDon p + t • v‖)
                (fderiv ℝ (norm : Euc 2 → ℝ) (wDon p) v) 0 := by
              have h1 : HasDerivAt (fun t : ℝ => wDon p + t • v) v 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (wDon p)
              have h2 := hhas.comp_hasDerivAt 0 h1
              simpa using h2
            have hs := (hasDerivAt_iff_tendsto_slope.mp hcurve).mono_left
              (nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne'))
            simpa [slope_def_module, zero_smul, add_zero, sub_zero] using hs.norm
          have hle_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
              ‖(t⁻¹ : ℝ) • (‖wDon p + t • v‖ - ‖wDon p‖)‖ ≤ 1 * ‖v‖ := by
            filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), Real.norm_eq_abs, one_mul]
            have htri : |‖wDon p + t • v‖ - ‖wDon p‖| ≤ ‖t • v‖ := by
              simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (wDon p + t • v) (wDon p)
            rw [norm_smul, Real.norm_of_nonneg ht.le] at htri
            calc t⁻¹ * |‖wDon p + t • v‖ - ‖wDon p‖| ≤ t⁻¹ * (t * ‖v‖) :=
                  mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr ht.le)
              _ = ‖v‖ := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
          exact le_of_tendsto hlim hle_ev
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by nlinarith [norm_nonneg (fderiv ℝ wDon p d)])
      have hwd_norm_eq : ‖fderiv ℝ wDon p d‖ = |fderiv ℝ τOf p d * δ_w| * ‖Linv (C_v (euc4ToEuc2Prod p).2)‖ := by
        have heq : fderiv ℝ wDon p d = -(((fderiv ℝ τOf p d) * δ_w) • Linv (C_v (euc4ToEuc2Prod p).2)) :=
          eq_neg_of_add_eq_zero_left hfd_wDon
        rw [heq, norm_neg, norm_smul, Real.norm_eq_abs]
      have hCv_bd' : ‖Linv (C_v (euc4ToEuc2Prod p).2)‖ ≤ (3 / 2 : ℝ) * B_op := by
        calc ‖Linv (C_v (euc4ToEuc2Prod p).2)‖ ≤ ‖Linv‖ * ‖C_v (euc4ToEuc2Prod p).2‖ := Linv.le_opNorm _
          _ ≤ ‖Linv‖ * (‖C_v‖ * ‖(euc4ToEuc2Prod p).2‖) := mul_le_mul_of_nonneg_left (C_v.le_opNorm _) (norm_nonneg _)
          _ ≤ ‖Linv‖ * (‖C_v‖ * (3 / 2)) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hmem.2.2.le (norm_nonneg _)) (norm_nonneg _)
          _ ≤ (3 / 2) * B_op := by dsimp only [B_op]; nlinarith [norm_nonneg Linv, norm_nonneg C_v]
      have hsmall' : 3 * M_τ * δ_w * B_op < c_0 := by
        have hle2 : δ_w ≤ c_0 / (16 * M_τ * B_op) := hδw_le.trans (min_le_right _ _)
        have hpos_den : 0 < 16 * M_τ * B_op := by dsimp only [B_op]; positivity
        have hmul := mul_le_mul_of_nonneg_right hle2 hpos_den.le
        rw [div_mul_cancel₀ _ hpos_den.ne'] at hmul
        nlinarith [hc0, hMτ0, hδw0]
      have hdr0 : dr = 0 := by
        rw [abs_mul, abs_of_pos hc0] at hnorm_le_wd
        have hbound : ‖fderiv ℝ wDon p d‖ ≤ 3 * M_τ * δ_w * B_op * |dr| := by
          rw [hwd_norm_eq, hfd_τ, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hδw0]
          have h1 : |deriv Real.smoothTransition (sOf p)| * (2 * |dr|) * δ_w ≤
              M_τ * (2 * |dr|) * δ_w := by
            have := mul_le_mul_of_nonneg_right (hMτ_bd (sOf p)) (by positivity : (0 : ℝ) ≤ 2 * |dr|)
            exact mul_le_mul_of_nonneg_right this hδw0.le
          calc _ ≤ (M_τ * (2 * |dr|) * δ_w) * ((3 / 2 : ℝ) * B_op) :=
                mul_le_mul h1 hCv_bd' (norm_nonneg _) (by positivity)
            _ = 3 * M_τ * δ_w * B_op * |dr| := by ring
        have habs0 : |dr| = 0 := by nlinarith [hnorm_le_wd, hbound, hsmall', abs_nonneg dr]
        exact abs_eq_zero.mp habs0
      have hfd_wd0 : fderiv ℝ wDon p d = 0 := by
        rw [hfd_τ, hdr0, mul_zero, mul_zero, zero_mul, zero_smul, add_zero] at hfd_wDon
        exact hfd_wDon
      -- 3. From `dr = 0` and `fderiv wDon p d = 0`, recover `(euc4ToEuc2Prod d).1 = 0`:
      have hdu0 : (euc4ToEuc2Prod d).1 = 0 := by
        let sc : Euc4 → ℝ := fun q => c_0 * (‖(euc4ToEuc2Prod q).1‖ - 1 / 2) * ‖(euc4ToEuc2Prod q).1‖⁻¹
        have hev : wDon =ᶠ[𝓝 p] fun q => sc q • (euc4ToEuc2Prod q).1 := by
          filter_upwards [s24cLinAnnOpen_isOpen.mem_nhds hmem] with q hq
          exact (hwDon_eq q hq).1
        have hsc_diff : DifferentiableAt ℝ sc p :=
          ((contDiffAt_const.mul (hunorm_cd.sub contDiffAt_const)).mul
            (hunorm_cd.inv (norm_ne_zero_iff.mpr hune))).differentiableAt (by simp)
        have hsc_fd0 : fderiv ℝ sc p d = 0 := by
          have hg_diff : DifferentiableAt ℝ (fun t : ℝ => c_0 * (t - 1 / 2) * t⁻¹) ‖(euc4ToEuc2Prod p).1‖ :=
            ((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).mul
              (contDiffAt_id.inv (norm_ne_zero_iff.mpr hune))).differentiableAt (by simp)
          change fderiv ℝ ((fun t : ℝ => c_0 * (t - 1 / 2) * t⁻¹) ∘ fun q => ‖(euc4ToEuc2Prod q).1‖) p d = 0
          rw [fderiv_comp p hg_diff (hunorm_cd.differentiableAt (by simp)), ContinuousLinearMap.comp_apply]
          change fderiv ℝ _ _ dr = 0
          rw [hdr0, map_zero]
        have hsm := (hsc_diff.hasFDerivAt.smul euc4FstCLM.hasFDerivAt).fderiv
        have heval := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L d) (hev.fderiv_eq.trans hsm)
        rw [hfd_wd0] at heval
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.smul_apply, hsc_fd0, zero_smul, zero_add] at heval
        have hsc_pos : 0 < sc p := by
          dsimp only [sc]
          have : (19 / 20 : ℝ) < ‖(euc4ToEuc2Prod p).1‖ := hmem.1
          positivity
        exact smul_right_injective (Euc 2) hsc_pos.ne' (heval.symm.trans (smul_zero _).symm)
      exact euc4ToEuc2Prod.injective (Prod.ext hdu0 hdw0)
    exact ⟨hinj_fd, LinearMap.injective_iff_surjective.mp hinj_fd⟩
  refine ⟨{
    U := s24cLinAnnOpen
    F := F
    hU := s24cLinAnnOpen_isOpen
    hSub := s24cLinAnnOpen_sub
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd
    hbij := fun p hp => by simpa [chartAt, Function.comp_def] using hBij p hp
    hinj := hInj }, ?_, ?_, ?_⟩
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hs0 : sOf (handleToEuc4 q.1) = 0 := by
      dsimp only [sOf, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq1]; norm_num
    have hτ0 : τOf (handleToEuc4 q.1) = 0 := by
      dsimp only [τOf]; rw [hs0]; exact Real.smoothTransition.zero_of_nonpos le_rfl
    have hwd0 : wDon (handleToEuc4 q.1) = (c_0 / 2) • q.1.1.1 := by
      dsimp only [wDon]; rw [hs0]; simp [handleToEuc4, hq1]
    dsimp only [F]
    rw [hτ0, hwd0]
    simp [handleToEuc4]
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hs1 : sOf (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = 1 := by
      dsimp only [sOf]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num), hq1]; norm_num
    have hτ1 : τOf (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = 1 := by
      dsimp only [τOf]; rw [hs1]; exact Real.smoothTransition.one_of_one_le le_rfl
    have hwd1 : wDon (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = c_0 • q.1.1.1 := by
      dsimp only [wDon]; rw [hs1]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num), hq1, mul_one, smul_smul]
      congr 1; ring
    dsimp only [F]
    rw [hτ1, hwd1]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, one_mul]
    congr 1; apply Prod.ext
    · rw [map_smul, add_assoc, ← smul_add, hK_id]
    · rw [map_smul]
  · intro z hz
    have hupos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    set σ : Euc 2 := ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
    have hσ1 : ‖σ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
    have hwd_eq : wDon z = (1 + sOf z) • ((c_0 / 2) • σ) := by
      dsimp only [wDon, σ]; rw [smul_smul, smul_smul]; congr 1; ring
    have hs0 : 0 ≤ sOf z := by dsimp only [sOf]; linarith [hz.1]
    have hLwd : r_min ≤ ‖L (wDon z)‖ := by
      rw [hwd_eq, map_smul, norm_smul, Real.norm_of_nonneg (by linarith)]
      have hrmin_nn : 0 ≤ r_min := norm_nonneg _
      calc r_min = 1 * r_min := (one_mul _).symm
        _ ≤ (1 + sOf z) * ‖L ((c_0 / 2) • σ)‖ :=
            mul_le_mul (by linarith) (hL_ge σ hσ1) hrmin_nn (by linarith)
    have hτ_le1 : |τOf z| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have hCv_small : ‖(τOf z * δ_w) • C_v (euc4ToEuc2Prod z).2‖ ≤ (r_min - R_floor) / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδw0]
      have h1 : |τOf z| * δ_w ≤ δ_w := mul_le_of_le_one_left hδw0.le hτ_le1
      have h2 : ‖C_v (euc4ToEuc2Prod z).2‖ ≤ ‖C_v‖ :=
        (C_v.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hz.2.2)
      have h3 : δ_w ≤ (r_min - R_floor) / (4 * (‖C_v‖ + 1)) := hδw_le.trans (min_le_left _ _)
      have hden : 0 < 4 * (‖C_v‖ + 1) := by positivity
      have h4 := mul_le_mul_of_nonneg_right h3 hden.le
      rw [div_mul_cancel₀ _ hden.ne'] at h4
      have h5 : |τOf z| * δ_w * ‖C_v (euc4ToEuc2Prod z).2‖ ≤ δ_w * (‖C_v‖ + 1) := by
        calc _ ≤ δ_w * ‖C_v‖ := mul_le_mul h1 h2 (norm_nonneg _) hδw0.le
          _ ≤ δ_w * (‖C_v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδw0.le
      linarith
    have hs1 : sOf z ≤ 1 := by dsimp only [sOf]; linarith [hz.2.1]
    have hwd_norm : ‖wDon z‖ = (c_0 / 2) * (1 + sOf z) := by
      rw [(hwDon_eq z (s24cLinAnnOpen_sub hz)).2]; dsimp only [sOf]; ring
    have hLinvCv_bd : ‖Linv (C_v (euc4ToEuc2Prod z).2)‖ ≤ B_op := by
      calc ‖Linv (C_v (euc4ToEuc2Prod z).2)‖ ≤ ‖Linv‖ * ‖C_v (euc4ToEuc2Prod z).2‖ := Linv.le_opNorm _
        _ ≤ ‖Linv‖ * (‖C_v‖ * ‖(euc4ToEuc2Prod z).2‖) := mul_le_mul_of_nonneg_left (C_v.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖Linv‖ * (‖C_v‖ * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hz.2.2 (norm_nonneg _)) (norm_nonneg _)
        _ ≤ B_op := by dsimp only [B_op]; linarith
    have hMδB_small : M_τ * δ_w * B_op < c_0 / 4 := by
      have hle2 : δ_w ≤ c_0 / (16 * M_τ * B_op) := hδw_le.trans (min_le_right _ _)
      have hpos_den : 0 < 16 * M_τ * B_op := by dsimp only [B_op]; positivity
      have hmul := mul_le_mul_of_nonneg_right hle2 hpos_den.le
      rw [div_mul_cancel₀ _ hpos_den.ne'] at hmul
      nlinarith [hc0, hMτ0, hδw0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [F]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have htri := norm_sub_norm_le (L (wDon z)) (-((τOf z * δ_w) • C_v (euc4ToEuc2Prod z).2))
      rw [sub_neg_eq_add, norm_neg] at htri
      linarith
    · change c_0 / 2 ≤ ‖Linv (euc4ToEuc2Prod (F z)).2‖
      have hLinvV : Linv (euc4ToEuc2Prod (F z)).2 = wDon z + (τOf z * δ_w) • Linv (C_v (euc4ToEuc2Prod z).2) := by
        dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, map_add, map_smul, s24cInv2D_leftInv hL]
      rw [hLinvV]
      have hτ_le_s : τOf z ≤ M_τ * sOf z := by
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
          (f := Real.smoothTransition) (C := M_τ)
          (fun x _ => (Real.smoothTransition.contDiff (n := ∞)).differentiable (by simp) x)
          (fun x _ => by simpa [Real.norm_eq_abs] using hMτ_bd x)
          convex_univ (mem_univ (0 : ℝ)) (mem_univ (sOf z))
        rw [Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, sub_zero,
          Real.norm_of_nonneg (Real.smoothTransition.nonneg _), Real.norm_of_nonneg hs0] at hmv
        exact hmv
      have hterm : ‖(τOf z * δ_w) • Linv (C_v (euc4ToEuc2Prod z).2)‖ ≤ (c_0 / 4) * sOf z := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) hδw0.le)]
        calc τOf z * δ_w * ‖Linv (C_v (euc4ToEuc2Prod z).2)‖
            ≤ (M_τ * sOf z * δ_w) * B_op :=
              mul_le_mul (mul_le_mul_of_nonneg_right hτ_le_s hδw0.le) hLinvCv_bd (norm_nonneg _) (by positivity)
          _ = (M_τ * δ_w * B_op) * sOf z := by ring
          _ ≤ (c_0 / 4) * sOf z := mul_le_mul_of_nonneg_right hMδB_small.le hs0
      have htri := norm_sub_norm_le (wDon z) (-((τOf z * δ_w) • Linv (C_v (euc4ToEuc2Prod z).2)))
      rw [sub_neg_eq_add, norm_neg, hwd_norm] at htri
      nlinarith
    · intro hopen
      have hs_lt : sOf z < 1 := by dsimp only [sOf]; linarith [hopen.2.1]
      have hKterm : s24cInv2D K ((euc4ToEuc2Prod (F z)).1 - z_pole - M_u (s24cInv2D L (euc4ToEuc2Prod (F z)).2)) =
          δ_w • (euc4ToEuc2Prod z).2 := by
        have h1 := congrArg (δ_w • ·) (hSchur_w z)
        rwa [smul_smul, mul_inv_cancel₀ hδw0.ne', one_smul] at h1
      change ‖Linv ((euc4ToEuc2Prod (F z)).2 - C_v (s24cInv2D K ((euc4ToEuc2Prod (F z)).1 - z_pole -
        M_u (s24cInv2D L (euc4ToEuc2Prod (F z)).2))))‖ < c_0
      rw [hKterm]
      have hEq : Linv ((euc4ToEuc2Prod (F z)).2 - C_v (δ_w • (euc4ToEuc2Prod z).2)) =
          wDon z - ((1 - τOf z) * δ_w) • Linv (C_v (euc4ToEuc2Prod z).2) := by
        dsimp only [F]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, map_sub, map_add, map_smul, map_smul, map_smul, s24cInv2D_leftInv hL]
        module
      rw [hEq]
      have h1mτ : 1 - τOf z ≤ M_τ * (1 - sOf z) := by
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
          (f := Real.smoothTransition) (C := M_τ)
          (fun x _ => (Real.smoothTransition.contDiff (n := ∞)).differentiable (by simp) x)
          (fun x _ => by simpa [Real.norm_eq_abs] using hMτ_bd x)
          convex_univ (mem_univ (sOf z)) (mem_univ (1 : ℝ))
        rw [Real.smoothTransition.one_of_one_le le_rfl,
          Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)),
          Real.norm_of_nonneg (by linarith)] at hmv
        exact hmv
      have hterm : ‖((1 - τOf z) * δ_w) • Linv (C_v (euc4ToEuc2Prod z).2)‖ ≤ (c_0 / 4) * (1 - sOf z) := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) hδw0.le)]
        calc (1 - τOf z) * δ_w * ‖Linv (C_v (euc4ToEuc2Prod z).2)‖
            ≤ (M_τ * (1 - sOf z) * δ_w) * B_op :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1mτ hδw0.le) hLinvCv_bd (norm_nonneg _) (by positivity)
          _ = (M_τ * δ_w * B_op) * (1 - sOf z) := by ring
          _ ≤ (c_0 / 4) * (1 - sOf z) := mul_le_mul_of_nonneg_right hMδB_small.le (by linarith)
      have htri := norm_sub_le (wDon z) (((1 - τOf z) * δ_w) • Linv (C_v (euc4ToEuc2Prod z).2))
      rw [hwd_norm] at htri
      nlinarith
    · change ‖(euc4ToEuc2Prod (F z)).1 - z_pole‖ ≤ c_0 * ‖M_u‖ + δ_w * (‖K‖ + ‖M_u‖ * ‖s24cInv2D L‖ * ‖C_v‖)
      dsimp only [F]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,
        show z_pole + M_u (wDon z) + δ_w • K (euc4ToEuc2Prod z).2 +
          (τOf z * δ_w) • M_u (Linv (C_v (euc4ToEuc2Prod z).2)) - z_pole =
          M_u (wDon z) + (δ_w • K (euc4ToEuc2Prod z).2 + (τOf z * δ_w) • M_u (Linv (C_v (euc4ToEuc2Prod z).2))) by abel]
      have h1 : ‖M_u (wDon z)‖ ≤ c_0 * ‖M_u‖ := by
        calc ‖M_u (wDon z)‖ ≤ ‖M_u‖ * ‖wDon z‖ := M_u.le_opNorm _
          _ ≤ ‖M_u‖ * c_0 := mul_le_mul_of_nonneg_left (by rw [hwd_norm]; nlinarith) (norm_nonneg _)
          _ = c_0 * ‖M_u‖ := mul_comm _ _
      have h2 : ‖δ_w • K (euc4ToEuc2Prod z).2‖ ≤ δ_w * ‖K‖ := by
        rw [norm_smul, Real.norm_of_nonneg hδw0.le]
        calc δ_w * ‖K (euc4ToEuc2Prod z).2‖ ≤ δ_w * (‖K‖ * ‖(euc4ToEuc2Prod z).2‖) :=
              mul_le_mul_of_nonneg_left (K.le_opNorm _) hδw0.le
          _ ≤ δ_w * (‖K‖ * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.2.2 (norm_nonneg _)) hδw0.le
          _ = δ_w * ‖K‖ := by rw [mul_one]
      have h3 : ‖(τOf z * δ_w) • M_u (Linv (C_v (euc4ToEuc2Prod z).2))‖ ≤ δ_w * (‖M_u‖ * ‖Linv‖ * ‖C_v‖) := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) hδw0.le)]
        have hτ1 : τOf z * δ_w ≤ δ_w := mul_le_of_le_one_left hδw0.le (Real.smoothTransition.le_one _)
        have hcv : ‖M_u (Linv (C_v (euc4ToEuc2Prod z).2))‖ ≤ ‖M_u‖ * ‖Linv‖ * ‖C_v‖ := by
          calc ‖M_u (Linv (C_v (euc4ToEuc2Prod z).2))‖ ≤ ‖M_u‖ * ‖Linv (C_v (euc4ToEuc2Prod z).2)‖ := M_u.le_opNorm _
            _ ≤ ‖M_u‖ * (‖Linv‖ * (‖C_v‖ * ‖(euc4ToEuc2Prod z).2‖)) :=
                mul_le_mul_of_nonneg_left ((Linv.le_opNorm _).trans (mul_le_mul_of_nonneg_left (C_v.le_opNorm _) (norm_nonneg _))) (norm_nonneg _)
            _ ≤ ‖M_u‖ * (‖Linv‖ * (‖C_v‖ * 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.2.2 (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
            _ = ‖M_u‖ * ‖Linv‖ * ‖C_v‖ := by ring
        exact mul_le_mul hτ1 hcv (norm_nonneg _) hδw0.le
      calc _ ≤ ‖M_u (wDon z)‖ + (‖δ_w • K (euc4ToEuc2Prod z).2‖ + ‖(τOf z * δ_w) • M_u (Linv (C_v (euc4ToEuc2Prod z).2))‖) :=
            (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ c_0 * ‖M_u‖ + (δ_w * ‖K‖ + δ_w * (‖M_u‖ * ‖Linv‖ * ‖C_v‖)) :=
            add_le_add h1 (add_le_add h2 h3)
        _ = c_0 * ‖M_u‖ + δ_w * (‖K‖ + ‖M_u‖ * ‖s24cInv2D L‖ * ‖C_v‖) := by ring
    · change ‖(euc4ToEuc2Prod (F z)).2‖ ≤ c_0 * ‖L‖ + δ_w * ‖C_v‖
      dsimp only [F]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 : ‖L (wDon z)‖ ≤ c_0 * ‖L‖ := by
        calc ‖L (wDon z)‖ ≤ ‖L‖ * ‖wDon z‖ := L.le_opNorm _
          _ ≤ ‖L‖ * c_0 := mul_le_mul_of_nonneg_left (by rw [hwd_norm]; nlinarith) (norm_nonneg _)
          _ = c_0 * ‖L‖ := mul_comm _ _
      have h2 : ‖(τOf z * δ_w) • C_v (euc4ToEuc2Prod z).2‖ ≤ δ_w * ‖C_v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) hδw0.le)]
        have hτ1 : τOf z * δ_w ≤ δ_w := mul_le_of_le_one_left hδw0.le (Real.smoothTransition.le_one _)
        have hcv : ‖C_v (euc4ToEuc2Prod z).2‖ ≤ ‖C_v‖ :=
          (C_v.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hz.2.2)
        exact mul_le_mul hτ1 hcv (norm_nonneg _) hδw0.le
      exact (norm_add_le _ _).trans (add_le_add h1 h2)

end LinearBlockAnnuli

#print axioms s24c_gl2_sign_and_pos
#print axioms s24c_gl2_pos_path
#print axioms s24c_linearBlock_step1_annulus
#print axioms s24c_linearBlock_step2_annulus
#print axioms s24c_linearBlock_step3_annulus

end Poincare4DModern.Core
