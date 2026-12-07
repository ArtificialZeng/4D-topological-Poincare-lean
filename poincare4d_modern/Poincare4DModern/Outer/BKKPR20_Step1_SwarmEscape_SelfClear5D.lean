import Poincare4DModern.Outer.BKKPR20_Step1_SwarmEscape_Core5D

/-!
# 3-Color Chart-Bypass Self-Clearing in Dimension 5 (`SwarmEscape_SelfClear5D`)

Eliminates all index-3 saddle-to-saddle connections inside an open critical window `(a_w, b_w)`
(`a_lo < a_w < b_w < b_hi`) while preserving `X.lieDeriv F` identically everywhere, keeping `X`
unchanged outside `F⁻¹(a_w, b_w)` and on a neighborhood of every critical point, and maintaining
a uniform global radial spread bound `R_cl`!

## Architecture
1. **Section 1 — Single-Critical-Point Horizontal Bypass (`w2_swarm_escape_single_crit_bypass_5d`)**:
   Inside an adapted `morseGrad2 3` chart `φ` at `q`, lifts an autonomous 2D bump-translation flow
   `W_sp : SmoothCompactVF 2` (via `exists_bump_translation_flow_euc`) into a compactly supported
   horizontal perturbation `Y_kick` (`Y_kick.lieDeriv F = 0`) on the regular entry annulus
   `s ∈ (-3η/4, -η/4)`, `‖w‖ ≤ 3ρ/2` (`w = ‖x‖ • y`), with exact closed-form normalized integral
   curves `s ↦ Ψ_loc(u, W_sp.flow (A_ht s) w₀, s)`.
2. **Section 2 — Saddle-to-Saddle Connections & Open Safe Tube (`w2_swarm_escape_open_safe_tube_5d`)**:
   Chart-independent definitions `W2SwarmReachesLevel`, `W2SwarmHitsCrit`, `W2SwarmCritToCrit`,
   intrinsic dichotomy, and finite-induction proof that whenever no `q ∈ Q₃` connects to `S_cleared`,
   every regular point avoiding `S_cleared` (in particular every point of `S_asc(q)`) has an open
   neighborhood avoiding `S_cleared`.
3. **Section 3 — Single-Shell Finite Clearing (`w2_swarm_escape_shell_clear_5d`)**:
   Clears any finite subset `F_sh ⊆ Q₃` inside an open radial shell `U_sh` by `Finset` induction,
   selecting each bypass vector `v ∈ ball 0 (ρ/4)` via `volume_image_eq_zero_of_lt (1 < 2)` so all
   incoming ascending circles miss `q` while all kicked rays exit inside the open safe tube around
   `S_asc(q)`.
4. **Section 4 — 3-Color Global Self-Clearing (`w2_swarm_escape_self_clear_idx3_5d`)**:
   Applies Section 3 in 3 moat-separated radial-shell color passes (`col = 0, 1, 2`), bounded in
   radial spread by `w2_swarm_escape_moat_shell_spread_5d`, yielding global clean forward escape of
   every `S_asc(q)` (`q ∈ Q₃`) to `F = b_hi`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc2 := Euc 2
private abbrev Euc3 := Euc 3
private abbrev Euc5 := Euc 5

/-! ## Section 1 — Single-Critical-Point Horizontal Bypass in a `morseGrad2 3` Chart -/

section SingleCritBypass

private def mkEuc2 (a b : ℝ) : Euc2 :=
  WithLp.toLp 2 ![a, b]

private lemma mkEuc2_zero (a b : ℝ) : (mkEuc2 a b) 0 = a := rfl
private lemma mkEuc2_one (a b : ℝ) : (mkEuc2 a b) 1 = b := rfl

private lemma norm_sq_euc2 (w : Euc2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_euc3 (u : Euc3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma w2MorseNegSq_3 (z : Euc5) :
    w2MorseNegSq 3 z = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  unfold w2MorseNegSq
  simp only [Finset.sum_filter, Fin.sum_univ_five]
  norm_num

private lemma w2MorsePosSq_3 (z : Euc5) :
    w2MorsePosSq 3 z = z 3 ^ 2 + z 4 ^ 2 := by
  unfold w2MorsePosSq
  simp only [Finset.sum_filter, Fin.sum_univ_five]
  norm_num

private lemma contDiff_w2MorseNegSq_3 : ContDiff ℝ ∞ (w2MorseNegSq 3) := by
  have hEq : w2MorseNegSq 3 = fun z : Euc5 => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 :=
    funext w2MorseNegSq_3
  rw [hEq]
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun z : Euc5 => z i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).contDiff
  exact (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)

private lemma contDiff_w2MorsePosSq_3 : ContDiff ℝ ∞ (w2MorsePosSq 3) := by
  have hEq : w2MorsePosSq 3 = fun z : Euc5 => z 3 ^ 2 + z 4 ^ 2 :=
    funext w2MorsePosSq_3
  rw [hEq]
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun z : Euc5 => z i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).contDiff
  exact ((hc 3).pow 2).add ((hc 4).pow 2)

private lemma contDiff_morseQuad_3 : ContDiff ℝ ∞ (morseQuad 3 5) := by
  have hEq : morseQuad 3 5 = fun z : Euc5 => w2MorsePosSq 3 z - w2MorseNegSq 3 z :=
    funext (w2MorseQuad_eq_pos_sub_neg 3)
  rw [hEq]
  exact contDiff_w2MorsePosSq_3.sub contDiff_w2MorseNegSq_3

/-- Explicit invariant `w(z) = ‖x‖ • y ∈ Euc 2` on a `morseGrad2 3` chart. -/
def w2BypassWCoord (z : Euc5) : Euc2 :=
  let r := Real.sqrt (w2MorseNegSq 3 z)
  mkEuc2 (r * z 3) (r * z 4)

lemma norm_sq_w2BypassWCoord (z : Euc5) :
    ‖w2BypassWCoord z‖ ^ 2 = w2MorseNegSq 3 z * w2MorsePosSq 3 z := by
  rw [norm_sq_euc2, w2MorsePosSq_3]
  dsimp only [w2BypassWCoord, mkEuc2_zero, mkEuc2_one]
  rw [mul_pow, mul_pow, Real.sq_sqrt (w2MorseNegSq_nonneg 3 z)]
  ring

lemma w2BypassWCoord_morseFlow (t : ℝ) (z : Euc5) :
    w2BypassWCoord (w2SwarmMorseFlow 3 t z) = w2BypassWCoord z := by
  ext i
  dsimp only [w2BypassWCoord]
  rw [w2MorseNegSq_flow]
  have hr : Real.sqrt (w2MorseNegSq 3 z * Real.exp (-4 * t)) =
      Real.sqrt (w2MorseNegSq 3 z) * Real.exp (-2 * t) := by
    rw [Real.sqrt_mul (w2MorseNegSq_nonneg 3 z)]
    have h4 : -4 * t = (-2 * t) + (-2 * t) := by ring
    rw [h4, Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _)]
  have hexp : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]; simp
  fin_cases i
  · change Real.sqrt (w2MorseNegSq 3 z * Real.exp (-4 * t)) * (w2SwarmMorseFlow 3 t z 3) =
      Real.sqrt (w2MorseNegSq 3 z) * z 3
    have h3 : w2SwarmMorseFlow 3 t z 3 = z 3 * Real.exp (2 * t) := by simp [w2SwarmMorseFlow]
    rw [hr, h3]; calc
      Real.sqrt (w2MorseNegSq 3 z) * Real.exp (-2 * t) * (z 3 * Real.exp (2 * t))
        = Real.sqrt (w2MorseNegSq 3 z) * z 3 * (Real.exp (-2 * t) * Real.exp (2 * t)) := by ring
      _ = Real.sqrt (w2MorseNegSq 3 z) * z 3 := by rw [hexp, mul_one]
  · change Real.sqrt (w2MorseNegSq 3 z * Real.exp (-4 * t)) * (w2SwarmMorseFlow 3 t z 4) =
      Real.sqrt (w2MorseNegSq 3 z) * z 4
    have h4 : w2SwarmMorseFlow 3 t z 4 = z 4 * Real.exp (2 * t) := by simp [w2SwarmMorseFlow]
    rw [hr, h4]; calc
      Real.sqrt (w2MorseNegSq 3 z) * Real.exp (-2 * t) * (z 4 * Real.exp (2 * t))
        = Real.sqrt (w2MorseNegSq 3 z) * z 4 * (Real.exp (-2 * t) * Real.exp (2 * t)) := by ring
      _ = Real.sqrt (w2MorseNegSq 3 z) * z 4 := by rw [hexp, mul_one]

/-- Smoothness of `w2BypassWCoord` wherever `w2MorseNegSq 3 z > 0`. -/
lemma contDiffAt_w2BypassWCoord {z : Euc5} (hz : 0 < w2MorseNegSq 3 z) :
    ContDiffAt ℝ ∞ w2BypassWCoord z := by
  let toEuc2 : (Fin 2 → ℝ) ≃L[ℝ] Euc2 :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  have hr : ContDiffAt ℝ ∞ (fun u => Real.sqrt (w2MorseNegSq 3 u)) z :=
    (Real.contDiffAt_sqrt hz.ne').comp z contDiff_w2MorseNegSq_3.contDiffAt
  have hpi : ContDiffAt ℝ ∞ (fun u (i : Fin 2) =>
      if i = 0 then Real.sqrt (w2MorseNegSq 3 u) * u 3 else Real.sqrt (w2MorseNegSq 3 u) * u 4) z := by
    rw [contDiffAt_pi]; intro i; fin_cases i
    · exact hr.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).contDiff.contDiffAt
    · exact hr.mul (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).contDiff.contDiffAt
  have hEq : w2BypassWCoord = fun u => toEuc2 (fun i : Fin 2 =>
      if i = 0 then Real.sqrt (w2MorseNegSq 3 u) * u 3 else Real.sqrt (w2MorseNegSq 3 u) * u 4) := by
    funext u; ext i; fin_cases i <;> rfl
  rw [hEq]
  exact toEuc2.contDiff.contDiffAt.comp z hpi

/-- Explicit horizontal bypass vector field `H_euc` in `Euc 5` for `(φ_ht, W_sp)`. -/
private def w2BypassHEuc (φ_ht : ℝ → ℝ) (W_sp : SmoothCompactVF 2) (z : Euc5) : Euc5 :=
  let s := morseQuad 3 5 z
  let nx := Real.sqrt (w2MorseNegSq 3 z)
  let V := φ_ht s • W_sp.V (w2BypassWCoord z)
  let coeff := 4 * (z 3 * V 0 + z 4 * V 1) / nx
  let scale := 4 * (w2MorseNegSq 3 z + w2MorsePosSq 3 z) / nx
  mkEuc5 (coeff * z 0) (coeff * z 1) (coeff * z 2)
    (scale * V 0 - coeff * z 3) (scale * V 1 - coeff * z 4)

/-- Exact closed-form normalized integral curve of `morseGrad2 3 + w2BypassHEuc`. -/
private def w2BypassCurve (W_sp : SmoothCompactVF 2) (A_ht : ℝ → ℝ) (u : Euc3) (w₀ : Euc2)
    (s : ℝ) : Euc5 :=
  let w := W_sp.flow (A_ht s) w₀
  let A := (-s + Real.sqrt (s ^ 2 + 4 * ‖w‖ ^ 2)) / 2
  let rx := Real.sqrt A
  mkEuc5 (rx * u 0) (rx * u 1) (rx * u 2) (w 0 / rx) (w 1 / rx)

private lemma w2BypassCurve_props (W_sp : SmoothCompactVF 2) (A_ht : ℝ → ℝ)
    {u : Euc3} (hu : ‖u‖ = 1) (w₀ : Euc2) {s : ℝ} (hs : s < 0) :
    let z := w2BypassCurve W_sp A_ht u w₀ s
    let w := W_sp.flow (A_ht s) w₀
    let A := (-s + Real.sqrt (s ^ 2 + 4 * ‖w‖ ^ 2)) / 2
    0 < A ∧
    w2MorseNegSq 3 z = A ∧
    w2MorsePosSq 3 z = ‖w‖ ^ 2 / A ∧
    morseQuad 3 5 z = s ∧
    w2BypassWCoord z = w ∧
    ‖z‖ ^ 2 = Real.sqrt (s ^ 2 + 4 * ‖w‖ ^ 2) := by
  intro z w A
  have hrad_pos : 0 < s ^ 2 + 4 * ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
  have hsqrt_ge : -s ≤ Real.sqrt (s ^ 2 + 4 * ‖w‖ ^ 2) := by
    have h1 : (-s) ^ 2 ≤ s ^ 2 + 4 * ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by linarith)] at h2
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hA_quad : A ^ 2 + s * A = ‖w‖ ^ 2 := by
    dsimp [A]
    have hsq : Real.sqrt (s ^ 2 + 4 * ‖w‖ ^ 2) ^ 2 = s ^ 2 + 4 * ‖w‖ ^ 2 :=
      Real.sq_sqrt hrad_pos.le
    nlinarith
  have hrx_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have hrx_sq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_pos.le
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    rw [← norm_sq_euc3, hu, one_pow]
  have hneg : w2MorseNegSq 3 z = A := by
    rw [w2MorseNegSq_3]; dsimp only [z, w2BypassCurve, mkEuc5_zero, mkEuc5_one, mkEuc5_two]
    calc (Real.sqrt A * u 0) ^ 2 + (Real.sqrt A * u 1) ^ 2 + (Real.sqrt A * u 2) ^ 2
        = Real.sqrt A ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by ring
      _ = A := by rw [hrx_sq, hu_sq, mul_one]
  have hpos : w2MorsePosSq 3 z = ‖w‖ ^ 2 / A := by
    rw [w2MorsePosSq_3, norm_sq_euc2]
    dsimp only [z, w2BypassCurve, mkEuc5_three, mkEuc5_four]
    rw [div_pow, div_pow, hrx_sq, add_div]
  have hmq : morseQuad 3 5 z = s := by
    rw [w2MorseQuad_eq_pos_sub_neg, hpos, hneg]
    have h1 : ‖w‖ ^ 2 / A - A = (‖w‖ ^ 2 - A ^ 2) / A := by field_simp [hA_pos.ne']
    rw [h1, show ‖w‖ ^ 2 - A ^ 2 = s * A by linarith, mul_div_cancel_right₀ _ hA_pos.ne']
  have hw_eq : w2BypassWCoord z = w := by
    ext i; dsimp only [w2BypassWCoord]
    rw [hneg]
    fin_cases i
    · change Real.sqrt A * (w 0 / Real.sqrt A) = w 0
      exact mul_div_cancel₀ _ hrx_pos.ne'
    · change Real.sqrt A * (w 1 / Real.sqrt A) = w 1
      exact mul_div_cancel₀ _ hrx_pos.ne'
  have hnsq : ‖z‖ ^ 2 = Real.sqrt (s ^ 2 + 4 * ‖w‖ ^ 2) := by
    rw [w2NormSq_eq_neg_add_pos 3, hneg, hpos]
    have h1 : A + ‖w‖ ^ 2 / A = (A ^ 2 + ‖w‖ ^ 2) / A := by field_simp [hA_pos.ne']
    rw [h1, show A ^ 2 + ‖w‖ ^ 2 = (2 * A + s) * A by linarith, mul_div_cancel_right₀ _ hA_pos.ne']
    dsimp [A]; ring
  exact ⟨hA_pos, hneg, hpos, hmq, hw_eq, hnsq⟩

set_option maxHeartbeats 800000 in
private lemma w2BypassCurve_hasDerivAt {φ_ht A_ht : ℝ → ℝ} (hA_deriv : ∀ t, HasDerivAt A_ht (φ_ht t) t)
    (W_sp : SmoothCompactVF 2) {u : Euc3} (hu : ‖u‖ = 1) (w₀ : Euc2) {s : ℝ} (hs : s < 0) :
    let z := w2BypassCurve W_sp A_ht u w₀ s
    HasDerivAt (w2BypassCurve W_sp A_ht u w₀)
      ((4 * ‖z‖ ^ 2)⁻¹ • (morseGrad2 3 z + w2BypassHEuc φ_ht W_sp z)) s := by
  intro z
  obtain ⟨hA_pos, hneg, hpos, hmq, hw_eq, hnsq⟩ := w2BypassCurve_props W_sp A_ht hu w₀ hs
  let w : ℝ → Euc2 := fun τ => W_sp.flow (A_ht τ) w₀
  let V : Euc2 := φ_ht s • W_sp.V (w s)
  have hw_d : HasDerivAt w V s := by
    have h1 := (W_sp.flow_hasDerivAt (A_ht s) w₀).scomp s (hA_deriv s)
    exact h1
  have hw0_d : HasDerivAt (fun τ => w τ 0) (V 0) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s hw_d
  have hw1_d : HasDerivAt (fun τ => w τ 1) (V 1) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s hw_d
  have hwnorm_d : HasDerivAt (fun τ => ‖w τ‖ ^ 2) (2 * (w s 0 * V 0 + w s 1 * V 1)) s := by
    have hEq : (fun τ => ‖w τ‖ ^ 2) = fun τ => w τ 0 ^ 2 + w τ 1 ^ 2 :=
      funext fun τ => norm_sq_euc2 (w τ)
    rw [hEq]
    have h0 := (hw0_d.pow 2)
    have h1 := (hw1_d.pow 2)
    have hsum := h0.add h1
    convert hsum using 1; ring
  let D : ℝ → ℝ := fun τ => τ ^ 2 + 4 * ‖w τ‖ ^ 2
  have hD_pos : 0 < D s := by dsimp [D]; nlinarith [sq_nonneg ‖w s‖]
  have hD_d : HasDerivAt D (2 * s + 8 * (w s 0 * V 0 + w s 1 * V 1)) s := by
    have h1 := ((hasDerivAt_id' s).pow 2).add (hwnorm_d.const_mul 4)
    refine h1.congr_deriv ?_; simp; ring
  let sD : ℝ → ℝ := fun τ => Real.sqrt (D τ)
  have hsD_pos : 0 < sD s := Real.sqrt_pos.mpr hD_pos
  have hsD_d : HasDerivAt sD ((s + 4 * (w s 0 * V 0 + w s 1 * V 1)) / sD s) s := by
    have h1 := (Real.hasDerivAt_sqrt hD_pos.ne').comp s hD_d
    refine h1.congr_deriv ?_; dsimp only [sD]; field_simp [hsD_pos.ne']; ring
  let A_fn : ℝ → ℝ := fun τ => (-τ + sD τ) / 2
  have hA_val : A_fn s = w2MorseNegSq 3 z := hneg.symm
  have hsD_eq : sD s = ‖z‖ ^ 2 := hnsq.symm
  have hA_d : HasDerivAt A_fn ((2 * (w s 0 * V 0 + w s 1 * V 1) - A_fn s) / sD s) s := by
    have h1 := ((hasDerivAt_id' s).neg.add hsD_d).div_const 2
    refine h1.congr_deriv ?_
    dsimp [A_fn]; field_simp [hsD_pos.ne']; ring
  let rx_fn : ℝ → ℝ := fun τ => Real.sqrt (A_fn τ)
  have hrx_pos : 0 < rx_fn s := Real.sqrt_pos.mpr hA_pos
  have hrx_sq : rx_fn s ^ 2 = A_fn s := Real.sq_sqrt hA_pos.le
  have hrx_d : HasDerivAt rx_fn ((2 * (w s 0 * V 0 + w s 1 * V 1) - A_fn s) / (2 * rx_fn s * sD s)) s := by
    have h1 := (Real.hasDerivAt_sqrt hA_pos.ne').comp s hA_d
    refine h1.congr_deriv ?_
    change 1 / (2 * rx_fn s) * ((2 * (w s 0 * V 0 + w s 1 * V 1) - A_fn s) / sD s) = _
    field_simp [hrx_pos.ne', hsD_pos.ne']
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : HasDerivAt
      (fun τ => ![rx_fn τ * u 0, rx_fn τ * u 1, rx_fn τ * u 2, w τ 0 / rx_fn τ, w τ 1 / rx_fn τ])
      ![((2 * (w s 0 * V 0 + w s 1 * V 1) - A_fn s) / (2 * rx_fn s * sD s)) * u 0,
        ((2 * (w s 0 * V 0 + w s 1 * V 1) - A_fn s) / (2 * rx_fn s * sD s)) * u 1,
        ((2 * (w s 0 * V 0 + w s 1 * V 1) - A_fn s) / (2 * rx_fn s * sD s)) * u 2,
        (V 0 * rx_fn s - w s 0 * ((2 * (w s 0 * V 0 + w s 1 * V 1) - A_fn s) / (2 * rx_fn s * sD s))) / rx_fn s ^ 2,
        (V 1 * rx_fn s - w s 1 * ((2 * (w s 0 * V 0 + w s 1 * V 1) - A_fn s) / (2 * rx_fn s * sD s))) / rx_fn s ^ 2] s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hrx_d.mul_const (u 0)
    · exact hrx_d.mul_const (u 1)
    · exact hrx_d.mul_const (u 2)
    · exact hw0_d.div hrx_d hrx_pos.ne'
    · exact hw1_d.div hrx_d hrx_pos.ne'
  have hcomp := toEuc.hasFDerivAt.comp_hasDerivAt s hpi
  refine hcomp.congr_deriv ?_
  have hV_eq : φ_ht (morseQuad 3 5 z) • W_sp.V (w2BypassWCoord z) = V := by
    rw [hmq, hw_eq]
  have hV0_eq : φ_ht (morseQuad 3 5 z) * (W_sp.V (w2BypassWCoord z)) 0 = V 0 := by
    simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun p : Euc2 => p 0) hV_eq
  have hV1_eq : φ_ht (morseQuad 3 5 z) * (W_sp.V (w2BypassWCoord z)) 1 = V 1 := by
    simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun p : Euc2 => p 1) hV_eq
  have hrx_eq : Real.sqrt (w2MorseNegSq 3 z) = rx_fn s := by rw [← hA_val]
  have htot_eq : w2MorseNegSq 3 z + w2MorsePosSq 3 z = sD s := by
    rw [← w2NormSq_eq_neg_add_pos 3, hsD_eq]
  have hz0 : z 0 = rx_fn s * u 0 := rfl
  have hz1 : z 1 = rx_fn s * u 1 := rfl
  have hz2 : z 2 = rx_fn s * u 2 := rfl
  have hz3 : z 3 = w s 0 / rx_fn s := rfl
  have hz4 : z 4 = w s 1 / rx_fn s := rfl
  ext i
  fin_cases i
  · simp only [toEuc, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, morseGrad2, morseGradVec,
      w2BypassHEuc, Fin.isValue]
    norm_num
    rw [hV0_eq, hV1_eq, hrx_eq, ← hsD_eq, hz0, hz3, hz4]
    field_simp [hrx_pos.ne', hsD_pos.ne']; rw [← hrx_sq]; ring
  · simp only [toEuc, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, morseGrad2, morseGradVec,
      w2BypassHEuc, Fin.isValue]
    norm_num
    rw [hV0_eq, hV1_eq, hrx_eq, ← hsD_eq, hz1, hz3, hz4]
    field_simp [hrx_pos.ne', hsD_pos.ne']; rw [← hrx_sq]; ring
  · simp only [toEuc, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, morseGrad2, morseGradVec,
      w2BypassHEuc, Fin.isValue]
    norm_num
    rw [hV0_eq, hV1_eq, hrx_eq, ← hsD_eq, hz2, hz3, hz4]
    field_simp [hrx_pos.ne', hsD_pos.ne']; rw [← hrx_sq]; ring
  · simp only [toEuc, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, morseGrad2, morseGradVec,
      w2BypassHEuc, Fin.isValue]
    norm_num
    rw [hV0_eq, hV1_eq, hrx_eq, ← hsD_eq, htot_eq, hz3, hz4]
    field_simp [hrx_pos.ne', hsD_pos.ne']; rw [← hrx_sq]; ring
  · simp only [toEuc, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, morseGrad2, morseGradVec,
      w2BypassHEuc, Fin.isValue]
    norm_num
    rw [hV0_eq, hV1_eq, hrx_eq, ← hsD_eq, htot_eq, hz3, hz4]
    field_simp [hrx_pos.ne', hsD_pos.ne']; rw [← hrx_sq]; ring

/-- Packaged output of the single-critical-point horizontal bypass inside `φ`. -/
structure W2SwarmSingleBypass5D
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (F : M → ℝ) (X : SmoothVectorField 5 M) (q : M)
    (φ : OpenPartialHomeomorph M Euc5) (r_m η ρ : ℝ) (v : Euc2) where
  Y_kick : SmoothVectorField 5 M
  K_ann : Set M
  hKann_cpt : IsCompact K_ann
  hKann_sub_ball : K_ann ⊆ φ.symm '' Metric.ball (0 : Euc5) (r_m / 2)
  hKann_height : ∀ x ∈ K_ann, F x ∈ Set.Icc (F q - 3 * η / 4) (F q - η / 4)
  hKann_disj_q : Disjoint K_ann (φ.symm '' Metric.ball (0 : Euc5) (Real.sqrt η / 3))
  hY_lie : ∀ x, Y_kick.lieDeriv F x = 0
  hY_out : ∀ x ∉ K_ann, Y_kick.toFun x = 0
  -- Exact transit across `s ∈ [-5η/6, -η/6]` (strictly bracketing `K_ann ⊆ [-3η/4, -η/4]`) for every `(u, w₀)`:
  hcross : ∀ (z_in : Euc5), z_in ∈ Metric.closedBall (0 : Euc5) (r_m / 2) →
    morseQuad 3 5 z_in = -(5 * η / 6) → ‖w2BypassWCoord z_in‖ ≤ 3 * ρ / 2 →
    ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ) (z_out : Euc5),
      0 < T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
      (X.add Y_kick).IsIntegralCurve γ I_dom ∧
      γ 0 = φ.symm z_in ∧ γ T = φ.symm z_out ∧
      z_out ∈ Metric.ball (0 : Euc5) (r_m / 2) ∧
      morseQuad 3 5 z_out = -(η / 6) ∧
      (w2BypassWCoord z_out = 0 ↔ w2BypassWCoord z_in = -v) ∧
      ‖w2BypassWCoord z_out‖ ≤ 3 * ρ / 2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, γ t ∈ φ.symm '' Metric.ball (0 : Euc5) (r_m / 2) ∧
        F (γ t) ∈ Set.Icc (F q - 5 * η / 6) (F q - η / 6))
  -- Any point in `K_ann` lies on one of these crossing curves from `s = -5η/6` with `‖w_in‖ ≤ 3ρ/2`:
  hKann_on_cross : ∀ x ∈ K_ann, ∃ (z_in : Euc5),
    z_in ∈ Metric.ball (0 : Euc5) (r_m / 2) ∧
    morseQuad 3 5 z_in = -(5 * η / 6) ∧ ‖w2BypassWCoord z_in‖ ≤ 3 * ρ / 2 ∧
    ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ) (t_x : ℝ) (z_out : Euc5),
      0 < T ∧ t_x ∈ Set.Icc (0 : ℝ) T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
      (X.add Y_kick).IsIntegralCurve γ I_dom ∧
      γ 0 = φ.symm z_in ∧ γ t_x = x ∧ γ T = φ.symm z_out ∧
      z_out ∈ Metric.ball (0 : Euc5) (r_m / 2) ∧
      morseQuad 3 5 z_out = -(η / 6) ∧
      (w2BypassWCoord z_out = 0 ↔ w2BypassWCoord z_in = -v) ∧
      ‖w2BypassWCoord z_out‖ ≤ 3 * ρ / 2
  -- Conversely, hitting `s = -η/6` with `w_out = 0` traces back under `X + Y_kick` to `s = -5η/6` with `w_in = -v`:
  hzero_back : ∀ (z_out : Euc5), z_out ∈ Metric.closedBall (0 : Euc5) (r_m / 2) →
    morseQuad 3 5 z_out = -(η / 6) → w2BypassWCoord z_out = 0 →
    ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ) (z_in : Euc5),
      0 < T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
      (X.add Y_kick).IsIntegralCurve γ I_dom ∧
      γ 0 = φ.symm z_in ∧ γ T = φ.symm z_out ∧
      z_in ∈ Metric.ball (0 : Euc5) (r_m / 2) ∧
      morseQuad 3 5 z_in = -(5 * η / 6) ∧ w2BypassWCoord z_in = -v

set_option maxHeartbeats 1200000 in
/-- **Single-Critical-Point Horizontal Bypass Builder (`w2_swarm_escape_single_crit_bypass_5d`)**:
Given an adapted `morseGrad2 3` chart `(φ, r_m)` at `q`, `η > 0` with `4 * η < (r_m / 2)^2`,
`0 < ρ < η / 10`, and `‖v‖ < ρ / 4`, constructs `W2SwarmSingleBypass5D`. -/
theorem w2_swarm_escape_single_crit_bypass_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M} {q : M}
    {φ : OpenPartialHomeomorph M Euc5} {r_m : ℝ}
    (hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hrm_pos : 0 < r_m) (hcb : Metric.closedBall (0 : Euc5) r_m ⊆ φ.target)
    (hφ_F : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, F (φ.symm z) = F q + morseQuad 3 5 z)
    (hφ_X : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, chartVec φ X.toFun z = morseGrad2 3 z)
    {η ρ : ℝ} (hη_pos : 0 < η) (hη_small : 4 * η < (r_m / 2) ^ 2)
    (hρ_pos : 0 < ρ) (hρ_small : 10 * ρ < η)
    {v : Euc2} (hv_small : ‖v‖ < ρ / 4) :
    Nonempty (W2SwarmSingleBypass5D F X q φ r_m η ρ v) := by
  classical
  have hφ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source :=
    contMDiffOn_of_mem_maximalAtlas hφ_ma
  have hφs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hφ_ma
  obtain ⟨φ_ht, A_ht, hφht_cd, _, hφht_van, hA_deriv, hA_le, hA_ge, hA_Icc⟩ :=
    exists_unit_integral_bump (-(η / 2)) (by positivity : (0 : ℝ) < η / 4)
  have hht_lo : -(η / 2) - η / 4 = -(3 * η / 4) := by ring
  have hht_hi : -(η / 2) + η / 4 = -(η / 4) := by ring
  obtain ⟨W_sp, _, hW_supp, hW_out, hW_in, hW_disp, hW_trans⟩ :=
    exists_bump_translation_flow_euc (0 : Euc2) hρ_pos v
  -- Flow-at-1 zero characterization: `W_sp.flow 1 w = 0 ↔ w = -v`:
  have hW_zero_iff : ∀ w : Euc2, W_sp.flow 1 w = 0 ↔ w = -v := fun w => by
    constructor
    · intro h0
      have hwn : ‖w‖ ≤ ρ / 2 := by
        have hd := hW_disp 1 w
        rw [h0, zero_sub, norm_neg, abs_of_nonneg zero_le_one, one_mul] at hd
        linarith
      have htr := hW_trans (by linarith) 1 ⟨zero_le_one, le_rfl⟩ w
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hwn)
      rw [one_smul, h0] at htr
      exact eq_neg_of_add_eq_zero_left htr.symm
    · rintro rfl
      have hcb_v : -v ∈ Metric.closedBall (0 : Euc2) (ρ / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg]; linarith
      rw [hW_trans (by linarith) 1 ⟨zero_le_one, le_rfl⟩ (-v) hcb_v, one_smul, neg_add_cancel]
  -- Support compact annulus `K_euc` inside `ball 0 (r_m / 2)` and disjoint from `ball 0 (√η / 3)`:
  let K_euc : Set Euc5 :=
    {z : Euc5 | morseQuad 3 5 z ∈ Set.Icc (-(3 * η / 4)) (-(η / 4)) ∧
      ‖w2BypassWCoord z‖ ≤ 3 * ρ / 2}
  have hKeuc_bounds : ∀ z ∈ K_euc, η / 4 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ η := fun z hz => by
    have hmq_lo : -(3 * η / 4) ≤ w2MorsePosSq 3 z - w2MorseNegSq 3 z := by
      rw [← w2MorseQuad_eq_pos_sub_neg]; exact hz.1.1
    have hmq_hi : w2MorsePosSq 3 z - w2MorseNegSq 3 z ≤ -(η / 4) := by
      rw [← w2MorseQuad_eq_pos_sub_neg]; exact hz.1.2
    have hneg_ge : η / 4 ≤ w2MorseNegSq 3 z := by linarith [w2MorsePosSq_nonneg 3 z]
    have hprod_le : w2MorseNegSq 3 z * w2MorsePosSq 3 z ≤ (3 * ρ / 2) ^ 2 := by
      rw [← norm_sq_w2BypassWCoord]
      nlinarith [norm_nonneg (w2BypassWCoord z), hz.2]
    have hpos_le : w2MorsePosSq 3 z ≤ (3 * ρ / 2) ^ 2 / (η / 4) := by
      rw [le_div_iff₀ (by positivity)]
      calc w2MorsePosSq 3 z * (η / 4) ≤ w2MorsePosSq 3 z * w2MorseNegSq 3 z :=
            mul_le_mul_of_nonneg_left hneg_ge (w2MorsePosSq_nonneg 3 z)
        _ = w2MorseNegSq 3 z * w2MorsePosSq 3 z := mul_comm _ _
        _ ≤ (3 * ρ / 2) ^ 2 := hprod_le
    have hpos_small : 2 * w2MorsePosSq 3 z ≤ η / 4 := by
      have h1 : (3 * ρ / 2) ^ 2 / (η / 4) = 9 * ρ ^ 2 / η := by field_simp [hη_pos.ne']; ring
      rw [h1] at hpos_le
      have h2 : 18 * ρ ^ 2 ≤ η ^ 2 / 4 := by nlinarith [hρ_small, hρ_pos, hη_pos]
      have h3 : 2 * (9 * ρ ^ 2 / η) ≤ η / 4 := by
        rw [show 2 * (9 * ρ ^ 2 / η) = 18 * ρ ^ 2 / η by ring, div_le_iff₀ hη_pos]
        linarith
      linarith
    rw [w2NormSq_eq_neg_add_pos 3]
    exact ⟨by linarith [w2MorsePosSq_nonneg 3 z], by linarith⟩
  have hKeuc_sub_ball : K_euc ⊆ Metric.ball (0 : Euc5) (r_m / 2) := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]
    have hle := (hKeuc_bounds z hz).2
    nlinarith [norm_nonneg z, hη_small, hrm_pos]
  have hKeuc_disj_0 : Disjoint K_euc (Metric.ball (0 : Euc5) (Real.sqrt η / 3)) :=
    Set.disjoint_left.mpr fun z hzK hz0 => by
      have hge := (hKeuc_bounds z hzK).1
      rw [Metric.mem_ball, dist_zero_right] at hz0
      have hsq : ‖z‖ ^ 2 < (Real.sqrt η / 3) ^ 2 := by nlinarith [norm_nonneg z, Real.sqrt_nonneg η]
      rw [div_pow, Real.sq_sqrt hη_pos.le] at hsq
      linarith
  have hKeuc_cpt : IsCompact K_euc := by
    have hcl : IsClosed K_euc := by
      have h1 : IsClosed {z : Euc5 | morseQuad 3 5 z ∈ Set.Icc (-(3 * η / 4)) (-(η / 4))} :=
        isClosed_Icc.preimage contDiff_morseQuad_3.continuous
      have h2 : IsClosed {z : Euc5 | ‖w2BypassWCoord z‖ ^ 2 ≤ (3 * ρ / 2) ^ 2} :=
        isClosed_le (by
          have hEq : (fun z => ‖w2BypassWCoord z‖ ^ 2) = fun z => w2MorseNegSq 3 z * w2MorsePosSq 3 z :=
            funext norm_sq_w2BypassWCoord
          rw [hEq]
          exact contDiff_w2MorseNegSq_3.continuous.mul contDiff_w2MorsePosSq_3.continuous)
          continuous_const
      have hEq : K_euc = {z : Euc5 | morseQuad 3 5 z ∈ Set.Icc (-(3 * η / 4)) (-(η / 4))} ∩
          {z : Euc5 | ‖w2BypassWCoord z‖ ^ 2 ≤ (3 * ρ / 2) ^ 2} := by
        ext z; simp only [K_euc, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine and_congr_right fun _ => ⟨fun h => by nlinarith [norm_nonneg (w2BypassWCoord z)],
          fun h => by nlinarith [norm_nonneg (w2BypassWCoord z), hρ_pos]⟩
      rw [hEq]; exact h1.inter h2
    exact (isCompact_closedBall (0 : Euc5) (r_m / 2)).of_isClosed_subset hcl
      (hKeuc_sub_ball.trans Metric.ball_subset_closedBall)
  have hKeuc_tgt : K_euc ⊆ φ.target :=
    hKeuc_sub_ball.trans (Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith : r_m / 2 ≤ r_m)).trans hcb))
  let H_euc : Euc5 → Euc5 := w2BypassHEuc φ_ht W_sp
  have hHeuc_zero : ∀ z ∉ K_euc, H_euc z = 0 := fun z hz => by
    have hV0 : φ_ht (morseQuad 3 5 z) • W_sp.V (w2BypassWCoord z) = 0 := by
      have hnot : ¬ (morseQuad 3 5 z ∈ Set.Icc (-(3 * η / 4)) (-(η / 4)) ∧
          ‖w2BypassWCoord z‖ ≤ 3 * ρ / 2) := hz
      rw [not_and_or] at hnot
      rcases hnot with hs | hw
      · have hs' : morseQuad 3 5 z ∉ Set.Ioo (-(η / 2) - η / 4) (-(η / 2) + η / 4) := by
          rw [hht_lo, hht_hi]; exact fun h => hs (Set.Ioo_subset_Icc_self h)
        rw [hφht_van _ hs', zero_smul]
      · have hw' : w2BypassWCoord z ∉ W_sp.supp := by
          rw [hW_supp, Metric.mem_closedBall, dist_zero_right]; exact hw
        rw [W_sp.vanish_outside _ hw', smul_zero]
    ext i; fin_cases i <;> simp [H_euc, w2BypassHEuc, hV0]
  have hHeuc_cd : ContDiff ℝ ∞ H_euc := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hneg : η / 8 < w2MorseNegSq 3 z
    · have hnx_pos : 0 < Real.sqrt (w2MorseNegSq 3 z) := Real.sqrt_pos.mpr (by linarith)
      have hnx_cd : ContDiffAt ℝ ∞ (fun u => Real.sqrt (w2MorseNegSq 3 u)) z :=
        (Real.contDiffAt_sqrt (by linarith)).comp z contDiff_w2MorseNegSq_3.contDiffAt
      have hV_cd : ContDiffAt ℝ ∞ (fun u => φ_ht (morseQuad 3 5 u) • W_sp.V (w2BypassWCoord u)) z :=
        (hφht_cd.contDiffAt.comp z contDiff_morseQuad_3.contDiffAt).smul
          (W_sp.contDiff_V.contDiffAt.comp z (contDiffAt_w2BypassWCoord (by linarith)))
      have hc_proj : ∀ i : Fin 5, ContDiffAt ℝ ∞ (fun u : Euc5 => u i) z := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).contDiff.contDiffAt
      have hV0_cd : ContDiffAt ℝ ∞ (fun u => (φ_ht (morseQuad 3 5 u) • W_sp.V (w2BypassWCoord u)) 0) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Euc2 →L[ℝ] ℝ).contDiff.contDiffAt.comp z hV_cd
      have hV1_cd : ContDiffAt ℝ ∞ (fun u => (φ_ht (morseQuad 3 5 u) • W_sp.V (w2BypassWCoord u)) 1) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Euc2 →L[ℝ] ℝ).contDiff.contDiffAt.comp z hV_cd
      have hcoeff_cd : ContDiffAt ℝ ∞ (fun u =>
          4 * (u 3 * (φ_ht (morseQuad 3 5 u) • W_sp.V (w2BypassWCoord u)) 0 +
            u 4 * (φ_ht (morseQuad 3 5 u) • W_sp.V (w2BypassWCoord u)) 1) /
            Real.sqrt (w2MorseNegSq 3 u)) z :=
        (contDiffAt_const.mul (((hc_proj 3).mul hV0_cd).add ((hc_proj 4).mul hV1_cd))).div hnx_cd hnx_pos.ne'
      have hscale_cd : ContDiffAt ℝ ∞ (fun u =>
          4 * (w2MorseNegSq 3 u + w2MorsePosSq 3 u) / Real.sqrt (w2MorseNegSq 3 u)) z :=
        (contDiffAt_const.mul (contDiff_w2MorseNegSq_3.contDiffAt.add contDiff_w2MorsePosSq_3.contDiffAt)).div
          hnx_cd hnx_pos.ne'
      let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
        (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
      have hpi : ContDiffAt ℝ ∞ (fun u (i : Fin 5) => H_euc u i) z := by
        rw [contDiffAt_pi]; intro i; fin_cases i
        · exact hcoeff_cd.mul (hc_proj 0)
        · exact hcoeff_cd.mul (hc_proj 1)
        · exact hcoeff_cd.mul (hc_proj 2)
        · exact (hscale_cd.mul hV0_cd).sub (hcoeff_cd.mul (hc_proj 3))
        · exact (hscale_cd.mul hV1_cd).sub (hcoeff_cd.mul (hc_proj 4))
      have hEq : H_euc = fun u => toEuc (fun i => H_euc u i) := by funext u; ext i; rfl
      rw [hEq]
      exact toEuc.contDiff.contDiffAt.comp z hpi
    · push Not at hneg
      have hs_gt : -(η / 4) < morseQuad 3 5 z := by
        rw [w2MorseQuad_eq_pos_sub_neg]; linarith [w2MorsePosSq_nonneg 3 z]
      have hopen : IsOpen {u : Euc5 | -(η / 4) < morseQuad 3 5 u} :=
        isOpen_lt continuous_const contDiff_morseQuad_3.continuous
      have hev : H_euc =ᶠ[𝓝 z] fun _ => (0 : Euc5) :=
        Filter.eventually_of_mem (hopen.mem_nhds hs_gt) fun u hu =>
          hHeuc_zero u fun huK => not_lt.mpr huK.1.2 hu
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Push `H_euc` forward to `M` supported in `K_ann := φ.symm '' K_euc`:
  let K_ann : Set M := φ.symm '' K_euc
  have hKann_cpt : IsCompact K_ann := hKeuc_cpt.image_of_continuousOn (hφs_sm.continuousOn.mono hKeuc_tgt)
  have hKann_sub_ball : K_ann ⊆ φ.symm '' Metric.ball (0 : Euc5) (r_m / 2) :=
    Set.image_mono hKeuc_sub_ball
  have hKann_sub_src : K_ann ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩; exact φ.map_target (hKeuc_tgt hz)
  obtain ⟨χ, W_χ, K_χ, _, hKann_Wχ, _, hKχ_cpt, hKχ_sub, hχ_sm, _, hχ_one, hχ_zero⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hKann_cpt φ.open_source hKann_sub_src
  let Y_kick : SmoothVectorField 5 M :=
    SmoothVectorField.pushforwardChart φ hφ_sm hφs_sm H_euc hHeuc_cd χ hχ_sm K_χ
      hKχ_cpt.isClosed hKχ_sub hχ_zero
  have hY_out : ∀ x ∉ K_ann, Y_kick.toFun x = 0 := by
    intro x hx
    by_cases hxs : x ∈ φ.source
    · have hex : φ x ∉ K_euc := fun h => hx ⟨φ x, h, φ.left_inv hxs⟩
      change (if h : x ∈ φ.source then
        χ x • (φ.left_inv h ▸
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm (φ x) (H_euc (φ x)) :
            TangentSpace (𝓘(ℝ, Euc5)) (φ.symm (φ x))))
        else 0) = 0
      simp only [hxs, ↓reduceDIte, hHeuc_zero _ hex]
      have hmf0 : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm (φ x) (0 : TangentSpace (𝓘(ℝ, Euc5)) (φ x)) = 0 :=
        map_zero _
      have hcast0 : ∀ {w₁ w₂ : M} (heq : w₁ = w₂),
          (heq ▸ (0 : TangentSpace (𝓘(ℝ, Euc5)) w₁) : TangentSpace (𝓘(ℝ, Euc5)) w₂) = 0 := by
        intro w₁ w₂ heq; subst heq; rfl
      rw [show (0 : Euc5) = (0 : TangentSpace (𝓘(ℝ, Euc5)) (φ x)) from rfl, hmf0, hcast0, smul_zero]
    · exact SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _
        fun h => hxs (hKχ_sub h)
  have hY_lie : ∀ x, Y_kick.lieDeriv F x = 0 := by
    intro x
    by_cases hxK : x ∈ K_ann
    · have hxs : x ∈ φ.source := hKann_sub_src hxK
      rcases hxK with ⟨z, hzK, rfl⟩
      have hzt : z ∈ φ.target := hKeuc_tgt hzK
      rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hF hxs, φ.right_inv hzt]
      have hzb : z ∈ Metric.ball (0 : Euc5) r_m :=
        Metric.ball_subset_ball (by linarith) (hKeuc_sub_ball hzK)
      have hloc : (F ∘ φ.symm) =ᶠ[𝓝 z] fun u => F q + morseQuad 3 5 u :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzb) fun u hu =>
          hφ_F u (Metric.ball_subset_closedBall hu)
      have hfd : HasFDerivAt (F ∘ φ.symm)
          (∑ i : Fin 5, ((if i.1 < 3 then -(2 * z i) else 2 * z i) •
            (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ))) z := by
        have hsq : ∀ i : Fin 5, HasFDerivAt (fun u : Euc5 => u i ^ 2)
            ((2 * z i) • (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ)) z := fun i => by
          simpa [nsmul_eq_mul, pow_one] using ((EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).hasFDerivAt (x := z)).pow 2
        have hterm : ∀ i : Fin 5, HasFDerivAt
            (fun u : Euc5 => if i.1 < 3 then -(u i ^ 2) else u i ^ 2)
            ((if i.1 < 3 then -(2 * z i) else 2 * z i) •
              (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ)) z := fun i => by
          by_cases hi : i.1 < 3
          · simp only [hi, ↓reduceIte, neg_smul]; exact (hsq i).neg
          · simp only [hi, ↓reduceIte]; exact hsq i
        have hq_eq : (fun u : Euc5 => F q + morseQuad 3 5 u) =
            fun u => F q + ∑ i : Fin 5, (if i.1 < 3 then -(u i ^ 2) else u i ^ 2) := by
          funext u; rw [w2MorseQuad_eq_pos_sub_neg, w2MorseNegSq_3, w2MorsePosSq_3, Fin.sum_univ_five]
          norm_num; ring
        have hadd := (hasFDerivAt_const (F q) z).add (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i))
        simp only [zero_add] at hadd
        exact hadd.congr_of_eventuallyEq (hloc.trans (Filter.EventuallyEq.of_eq hq_eq))
      rw [hfd.fderiv]
      have hzero_dot : (∑ i : Fin 5, (if i.1 < 3 then -(2 * z i) else 2 * z i) •
          (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ)) (H_euc z) = 0 := by
        simp only [EuclideanSpace.proj, Fin.sum_univ_five]
        norm_num
        dsimp only [H_euc, w2BypassHEuc, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
        rw [w2MorseNegSq_3, w2MorsePosSq_3]
        ring
      rw [hzero_dot, mul_zero]
    · unfold SmoothVectorField.lieDeriv
      rw [hY_out x hxK, map_zero]
  have hY_cv : ∀ z ∈ φ.target, chartVec φ Y_kick.toFun z = H_euc z := by
    intro z hz
    by_cases hzK : z ∈ K_euc
    · have hx : φ.symm z ∈ φ.source := φ.map_target hz
      have hxK : φ.symm z ∈ K_ann := ⟨z, hzK, rfl⟩
      have hχ1 : χ (φ.symm z) = 1 := hχ_one _ (hKann_Wχ hxK)
      have hcast : ∀ {w₁ w₂ : M} (heq : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc5)) w₁),
          mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ w₂ (heq ▸ u) =
            mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ w₁ u := by
        intro w₁ w₂ heq; subst heq; intro u; rfl
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm z) (Y_kick.toFun (φ.symm z)) = H_euc z
      have hraw : Y_kick.toFun (φ.symm z) =
          χ (φ.symm z) • (φ.left_inv hx ▸
            (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm (φ (φ.symm z)) (H_euc (φ (φ.symm z))) :
              TangentSpace (𝓘(ℝ, Euc5)) (φ.symm (φ (φ.symm z))))) := by
        change (if h : φ.symm z ∈ φ.source then _ else 0) = _
        simp only [hx, ↓reduceDIte]
      rw [hraw, hχ1, one_smul, hcast (φ.left_inv hx), φ.right_inv hz]
      have hes_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm z :=
        (hφs_sm.contMDiffAt (φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
      have he_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm z) :=
        (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp z he_diff hes_diff
      have h1 : (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ (φ.symm z)
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ.symm z (H_euc z)) : Euc5) =
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ ∘ φ.symm) z (H_euc z) : Euc5) :=
        (congrArg (fun L => L (H_euc z)) hcomp).symm
      rw [h1]
      have hev_id : (φ ∘ φ.symm) =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (φ.open_target.mem_nhds hz) fun w hw => φ.right_inv hw
      have hmf_id : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ ∘ φ.symm) z =
          ContinuousLinearMap.id ℝ Euc5 := by
        rw [hev_id.mfderiv_eq]; exact mfderiv_id
      rw [hmf_id]; rfl
    · have hx_out : φ.symm z ∉ K_ann := by
        rintro ⟨w, hw, hEq⟩
        exact hzK (φ.symm.injOn (hKeuc_tgt hw) hz hEq ▸ hw)
      unfold chartVec
      rw [hY_out _ hx_out, map_zero, map_zero, hHeuc_zero z hzK]
  -- Helper: reparametrize `w2BypassCurve W_sp A_ht u w₀` on `Icc (-5η/6) (-η/6)` (for `‖u‖ = 1`, `‖w₀‖ ≤ 3ρ/2`)
  -- into an exact `(X.add Y_kick)`-integral curve on an open interval `I_dom ⊇ [0, T]`!
  have hreparam : ∀ (u : Euc3) (w₀ : Euc2), ‖u‖ = 1 → ‖w₀‖ ≤ 3 * ρ / 2 →
      ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ) (t_of_s : ℝ → ℝ),
        0 < T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
        (X.add Y_kick).IsIntegralCurve γ I_dom ∧
        t_of_s (-(5 * η / 6)) = 0 ∧ t_of_s (-(η / 6)) = T ∧
        (∀ s ∈ Set.Icc (-(5 * η / 6)) (-(η / 6)),
          t_of_s s ∈ Set.Icc (0 : ℝ) T ∧ γ (t_of_s s) = φ.symm (w2BypassCurve W_sp A_ht u w₀ s) ∧
          w2BypassCurve W_sp A_ht u w₀ s ∈ Metric.ball (0 : Euc5) (r_m / 2)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∃ s ∈ Set.Icc (-(5 * η / 6)) (-(η / 6)),
          γ t = φ.symm (w2BypassCurve W_sp A_ht u w₀ s) ∧
          w2BypassCurve W_sp A_ht u w₀ s ∈ Metric.ball (0 : Euc5) (r_m / 2)) := by
    intro u w₀ hu hw₀
    let c₁ : ℝ := -(5 * η / 6)
    let c₂ : ℝ := -(η / 6)
    let a' : ℝ := -(7 * η / 8)
    let b' : ℝ := -(η / 8)
    let σ_e : ℝ → Euc5 := w2BypassCurve W_sp A_ht u w₀
    have hσ_mem : ∀ s ∈ Set.Icc a' b',
        σ_e s ∈ Metric.ball (0 : Euc5) (r_m / 2) ∧ 0 < 4 * ‖σ_e s‖ ^ 2 := fun s hs => by
      have hs_neg : s < 0 := lt_of_le_of_lt hs.2 (by dsimp [b']; linarith)
      obtain ⟨_, _, _, _, _, hnsq⟩ := w2BypassCurve_props W_sp A_ht hu w₀ hs_neg
      have hw_le : ‖W_sp.flow (A_ht s) w₀‖ ≤ 3 * ρ / 2 := by
        have := hW_in (A_ht s) w₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hw₀)
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      have hsq_pos : 0 < ‖σ_e s‖ ^ 2 := by
        rw [hnsq]; exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ‖W_sp.flow (A_ht s) w₀‖])
      have hsq_le : ‖σ_e s‖ ^ 2 < (r_m / 2) ^ 2 := by
        rw [hnsq]
        have h1 : s ^ 2 + 4 * ‖W_sp.flow (A_ht s) w₀‖ ^ 2 ≤ η ^ 2 := by
          have hs_lo : -(7 * η / 8) ≤ s := hs.1
          have hs_hi : s ≤ -(η / 8) := hs.2
          have hs_sq : s ^ 2 ≤ (7 * η / 8) ^ 2 := by nlinarith
          have hw_sq : 4 * ‖W_sp.flow (A_ht s) w₀‖ ^ 2 ≤ 9 * ρ ^ 2 := by
            nlinarith [norm_nonneg (W_sp.flow (A_ht s) w₀)]
          nlinarith [hρ_small, hρ_pos, hη_pos]
        have h2 : Real.sqrt (s ^ 2 + 4 * ‖W_sp.flow (A_ht s) w₀‖ ^ 2) ≤ η := by
          calc Real.sqrt (s ^ 2 + 4 * ‖W_sp.flow (A_ht s) w₀‖ ^ 2)
              ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt h1
            _ = η := Real.sqrt_sq hη_pos.le
        linarith [hη_small, hη_pos]
      exact ⟨by rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg (σ_e s), hrm_pos], by linarith⟩
    have hσ_cont : ContinuousOn σ_e (Set.Icc a' b') := fun s hs =>
      (w2BypassCurve_hasDerivAt hA_deriv W_sp hu w₀ (lt_of_le_of_lt hs.2 (by dsimp [b']; linarith))).continuousAt.continuousWithinAt
    let g_inv : ℝ → ℝ := fun s => (4 * ‖σ_e s‖ ^ 2)⁻¹
    have hg_cont : ContinuousOn g_inv (Set.Icc a' b') := by
      have h1 : ContinuousOn (fun s => 4 * ‖σ_e s‖ ^ 2) (Set.Icc a' b') :=
        continuousOn_const.mul (hσ_cont.norm.pow 2)
      exact h1.inv₀ fun s hs => (hσ_mem s hs).2.ne'
    let clamp : ℝ → ℝ := fun s => max a' (min b' s)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ s, clamp s ∈ Set.Icc a' b' := fun s =>
      ⟨le_max_left _ _, max_le (by dsimp [a', b']; linarith) (min_le_left _ _)⟩
    have hclamp_eq : ∀ s ∈ Set.Icc a' b', clamp s = s := fun s hs => by
      dsimp [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
    let g_ext : ℝ → ℝ := fun s => g_inv (clamp s)
    have hgext_cont : Continuous g_ext := hg_cont.comp_continuous hclamp_cont hclamp_mem
    let t_of_s : ℝ → ℝ := fun s => ∫ τ in c₁..s, g_ext τ
    have ht_deriv_all : ∀ s : ℝ, HasDerivAt t_of_s (g_ext s) s := fun s =>
      intervalIntegral.integral_hasDerivAt_right
        (hgext_cont.intervalIntegrable (μ := volume) c₁ s)
        (hgext_cont.stronglyMeasurableAtFilter _ _)
        hgext_cont.continuousAt
    have ht_deriv : ∀ s ∈ Set.Ioo a' b', HasDerivAt t_of_s (g_inv s) s := fun s hs => by
      have h := ht_deriv_all s
      rwa [show g_ext s = g_inv s by dsimp [g_ext]; rw [hclamp_eq s (Set.Ioo_subset_Icc_self hs)]] at h
    have ht_cont : ContinuousOn t_of_s (Set.Icc a' b') :=
      (continuous_iff_continuousAt.mpr fun s => (ht_deriv_all s).continuousAt).continuousOn
    have ht_smono : StrictMonoOn t_of_s (Set.Icc a' b') :=
      strictMonoOn_of_deriv_pos (convex_Icc a' b') ht_cont fun s hs => by
        rw [interior_Icc] at hs
        rw [(ht_deriv s hs).deriv]
        exact inv_pos.mpr (hσ_mem s (Set.Ioo_subset_Icc_self hs)).2
    have ht_c₁ : t_of_s c₁ = 0 := intervalIntegral.integral_same
    let T : ℝ := t_of_s c₂
    have hT_pos : 0 < T := by
      rw [← ht_c₁]
      exact ht_smono ⟨by dsimp [a', c₁]; linarith, by dsimp [b', c₁]; linarith⟩
        ⟨by dsimp [a', c₂]; linarith, by dsimp [b', c₂]; linarith⟩ (by dsimp [c₁, c₂]; linarith)
    let I_dom : Set ℝ := Set.Ioo (t_of_s a') (t_of_s b')
    have h0T_sub : Set.Icc (0 : ℝ) T ⊆ I_dom := fun τ hτ => by
      have h1 : t_of_s a' < 0 := by
        rw [← ht_c₁]
        exact ht_smono ⟨le_rfl, by dsimp [a', b']; linarith⟩
          ⟨by dsimp [a', c₁]; linarith, by dsimp [b', c₁]; linarith⟩ (by dsimp [a', c₁]; linarith)
      have h2 : T < t_of_s b' :=
        ht_smono ⟨by dsimp [a', c₂]; linarith, by dsimp [b', c₂]; linarith⟩
          ⟨by dsimp [a', b']; linarith, le_rfl⟩ (by dsimp [b', c₂]; linarith)
      exact ⟨lt_of_lt_of_le h1 hτ.1, lt_of_le_of_lt hτ.2 h2⟩
    have hsurj : ∀ τ ∈ I_dom, ∃ s ∈ Set.Ioo a' b', t_of_s s = τ := fun τ hτ => by
      obtain ⟨s, hs_cc, hst⟩ := intermediate_value_Icc (by dsimp [a', b']; linarith : a' ≤ b')
        ht_cont ⟨hτ.1.le, hτ.2.le⟩
      exact ⟨s, ⟨lt_of_le_of_ne hs_cc.1 fun h => by rw [← h] at hst; linarith [hτ.1],
        lt_of_le_of_ne hs_cc.2 fun h => by rw [h] at hst; linarith [hτ.2]⟩, hst⟩
    let s_of_t : ℝ → ℝ := fun τ => if h : τ ∈ I_dom then (hsurj τ h).choose else c₁
    have hs_mem : ∀ τ ∈ I_dom, s_of_t τ ∈ Set.Ioo a' b' := fun τ hτ => by
      dsimp only [s_of_t]; rw [dite_eq_left hτ]; exact (hsurj τ hτ).choose_spec.1
    have hs_right : ∀ τ ∈ I_dom, t_of_s (s_of_t τ) = τ := fun τ hτ => by
      dsimp only [s_of_t]; rw [dite_eq_left hτ]; exact (hsurj τ hτ).choose_spec.2
    have hs_left : ∀ s ∈ Set.Ioo a' b', s_of_t (t_of_s s) = s := fun s hs => by
      have hts : t_of_s s ∈ I_dom :=
        ⟨ht_smono ⟨le_rfl, by dsimp [a', b']; linarith⟩ (Set.Ioo_subset_Icc_self hs) hs.1,
         ht_smono (Set.Ioo_subset_Icc_self hs) ⟨by dsimp [a', b']; linarith, le_rfl⟩ hs.2⟩
      exact ht_smono.injOn (Set.Ioo_subset_Icc_self (hs_mem _ hts)) (Set.Ioo_subset_Icc_self hs) (hs_right _ hts)
    have hs_contAt : ∀ τ ∈ I_dom, ContinuousAt s_of_t τ := fun τ hτ => by
      have hs := hs_mem τ hτ
      rw [Metric.continuousAt_iff]; intro ε hε
      let s₁ := max a' (s_of_t τ - ε / 2)
      let s₂ := min b' (s_of_t τ + ε / 2)
      have hs₁_lt : s₁ < s_of_t τ := max_lt hs.1 (by linarith)
      have hs₂_gt : s_of_t τ < s₂ := lt_min hs.2 (by linarith)
      have ht₁_lt : t_of_s s₁ < τ := by
        rw [← hs_right τ hτ]
        exact ht_smono ⟨le_max_left _ _, (hs₁_lt.trans hs.2).le⟩ (Set.Ioo_subset_Icc_self hs) hs₁_lt
      have ht₂_gt : τ < t_of_s s₂ := by
        rw [← hs_right τ hτ]
        exact ht_smono (Set.Ioo_subset_Icc_self hs) ⟨(hs.1.trans hs₂_gt).le, min_le_left _ _⟩ hs₂_gt
      let δ := min (min (τ - t_of_s s₁) (t_of_s s₂ - τ)) (min (τ - t_of_s a') (t_of_s b' - τ))
      have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hτ.1]) (by linarith [hτ.2]))
      refine ⟨δ, hδ_pos, fun r hr => ?_⟩
      rw [Real.dist_eq, abs_lt] at hr
      have hr_dom : r ∈ I_dom := ⟨by have : δ ≤ τ - t_of_s a' := (min_le_right _ _).trans (min_le_left _ _); linarith,
        by have : δ ≤ t_of_s b' - τ := (min_le_right _ _).trans (min_le_right _ _); linarith⟩
      have hr_gt : t_of_s s₁ < r := by
        have : δ ≤ τ - t_of_s s₁ := (min_le_left _ _).trans (min_le_left _ _); linarith
      have hr_lt : r < t_of_s s₂ := by
        have : δ ≤ t_of_s s₂ - τ := (min_le_left _ _).trans (min_le_right _ _); linarith
      have hsr_gt : s₁ < s_of_t r := by
        by_contra hle; push Not at hle
        have := ht_smono.monotoneOn (Set.Ioo_subset_Icc_self (hs_mem r hr_dom))
          ⟨le_max_left _ _, (hs₁_lt.trans hs.2).le⟩ hle
        rw [hs_right r hr_dom] at this; linarith
      have hsr_lt : s_of_t r < s₂ := by
        by_contra hge; push Not at hge
        have := ht_smono.monotoneOn ⟨(hs.1.trans hs₂_gt).le, min_le_left _ _⟩
          (Set.Ioo_subset_Icc_self (hs_mem r hr_dom)) hge
        rw [hs_right r hr_dom] at this; linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by have : s_of_t τ - ε / 2 ≤ s₁ := le_max_right _ _; linarith,
        by have : s₂ ≤ s_of_t τ + ε / 2 := min_le_right _ _; linarith⟩
    have hs_deriv : ∀ τ ∈ I_dom, HasDerivAt s_of_t (4 * ‖σ_e (s_of_t τ)‖ ^ 2) τ := fun τ hτ => by
      have hs := hs_mem τ hτ
      have hne : g_inv (s_of_t τ) ≠ 0 := (inv_pos.mpr (hσ_mem _ (Set.Ioo_subset_Icc_self hs)).2).ne'
      have hinv := (ht_deriv (s_of_t τ) hs).of_local_left_inverse (hs_contAt τ hτ) hne
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun r hr => hs_right r hr)
      simpa [g_inv, inv_inv] using hinv
    let γ : ℝ → M := fun τ => φ.symm (σ_e (s_of_t τ))
    have hγ_cont : ContinuousOn γ I_dom := fun τ hτ => by
      have hs := hs_mem τ hτ
      have hball := (hσ_mem _ (Set.Ioo_subset_Icc_self hs)).1
      have htgt : σ_e (s_of_t τ) ∈ φ.target :=
        hcb (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hball))
      have hc1 : ContinuousAt (fun r => σ_e (s_of_t r)) τ :=
        (w2BypassCurve_hasDerivAt hA_deriv W_sp hu w₀ (lt_of_lt_of_le hs.2 (by dsimp [b']; linarith))).continuousAt.comp
          (hs_contAt τ hτ)
      have hc2 : ContinuousAt φ.symm (σ_e (s_of_t τ)) :=
        φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds htgt)
      exact (ContinuousAt.comp (g := φ.symm) (f := fun r => σ_e (s_of_t r)) hc2 hc1).continuousWithinAt
    have hγ_curv : (X.add Y_kick).IsIntegralCurve γ I_dom := by
      refine ⟨hγ_cont, fun τ hτ e he hsrc => ?_⟩
      have hs := hs_mem τ hτ
      have hball := (hσ_mem _ (Set.Ioo_subset_Icc_self hs)).1
      have hcb_s : σ_e (s_of_t τ) ∈ Metric.closedBall (0 : Euc5) r_m :=
        Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hball)
      have htgt : σ_e (s_of_t τ) ∈ φ.target := hcb hcb_s
      have hd_euc : HasDerivAt (fun r => σ_e (s_of_t r))
          (morseGrad2 3 (σ_e (s_of_t τ)) + H_euc (σ_e (s_of_t τ))) τ := by
        have hd_σ := w2BypassCurve_hasDerivAt hA_deriv W_sp hu w₀ (lt_of_lt_of_le hs.2 (by dsimp [b']; linarith))
        have hcomp := hd_σ.scomp τ (hs_deriv τ hτ)
        have hpos_4 := (hσ_mem _ (Set.Ioo_subset_Icc_self hs)).2
        rw [smul_smul, mul_inv_cancel₀ hpos_4.ne', one_smul] at hcomp
        exact hcomp
      have hcv_sum : chartVec φ (X.add Y_kick).toFun (σ_e (s_of_t τ)) =
          morseGrad2 3 (σ_e (s_of_t τ)) + H_euc (σ_e (s_of_t τ)) := by
        have hadd_cv : chartVec φ (X.add Y_kick).toFun (σ_e (s_of_t τ)) =
            chartVec φ X.toFun (σ_e (s_of_t τ)) + chartVec φ Y_kick.toFun (σ_e (s_of_t τ)) := by
          unfold chartVec SmoothVectorField.add; simp only [map_add]
        rw [hadd_cv, hφ_X _ hcb_s, hY_cv _ htgt]
      have hd_φ : HasDerivAt (fun r => φ (γ r)) (chartVec φ (X.add Y_kick).toFun (φ (γ τ))) τ := by
        have hev : (fun r => φ (γ r)) =ᶠ[𝓝 τ] fun r => σ_e (s_of_t r) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun r hr =>
            φ.right_inv (hcb (Metric.closedBall_subset_closedBall (by linarith)
              (Metric.ball_subset_closedBall (hσ_mem _ (Set.Ioo_subset_Icc_self (hs_mem r hr))).1)))
        rw [φ.right_inv htgt, hcv_sum]
        exact hd_euc.congr_of_eventuallyEq hev
      exact (X.add Y_kick).hasDerivAt_chart_of_chart hφ_ma he
        (hγ_cont.continuousAt (isOpen_Ioo.mem_nhds hτ)) (φ.map_target htgt) hsrc hd_φ
    refine ⟨T, γ, I_dom, t_of_s, hT_pos, isOpen_Ioo, h0T_sub, hγ_curv, ht_c₁, rfl, ?_, ?_⟩
    · intro s hs
      have hs_oo : s ∈ Set.Ioo a' b' := ⟨by dsimp [a', c₁] at *; linarith [hs.1], by dsimp [b', c₂] at *; linarith [hs.2]⟩
      have ht_lo : 0 ≤ t_of_s s := by
        rw [← ht_c₁]
        exact ht_smono.monotoneOn ⟨by dsimp [a', c₁]; linarith, by dsimp [b', c₁]; linarith⟩
          (Set.Ioo_subset_Icc_self hs_oo) hs.1
      have ht_hi : t_of_s s ≤ T :=
        ht_smono.monotoneOn (Set.Ioo_subset_Icc_self hs_oo)
          ⟨by dsimp [a', c₂]; linarith, by dsimp [b', c₂]; linarith⟩ hs.2
      exact ⟨⟨ht_lo, ht_hi⟩, by dsimp only [γ]; rw [hs_left s hs_oo], (hσ_mem s (Set.Ioo_subset_Icc_self hs_oo)).1⟩
    · intro τ hτ
      have hτ_dom := h0T_sub hτ
      have hs_oo := hs_mem τ hτ_dom
      have hs_lo : c₁ ≤ s_of_t τ := by
        by_contra hlt; push Not at hlt
        have := ht_smono (Set.Ioo_subset_Icc_self hs_oo)
          ⟨by dsimp [a', c₁]; linarith, by dsimp [b', c₁]; linarith⟩ hlt
        rw [hs_right τ hτ_dom, ht_c₁] at this; linarith [hτ.1]
      have hs_hi : s_of_t τ ≤ c₂ := by
        by_contra hgt; push Not at hgt
        have := ht_smono ⟨by dsimp [a', c₂]; linarith, by dsimp [b', c₂]; linarith⟩
          (Set.Ioo_subset_Icc_self hs_oo) hgt
        rw [hs_right τ hτ_dom] at this; linarith [hτ.2]
      exact ⟨s_of_t τ, ⟨hs_lo, hs_hi⟩, rfl, (hσ_mem _ (Set.Ioo_subset_Icc_self hs_oo)).1⟩
  -- Helper: reconstruct any `z` with `s = morseQuad 3 5 z < 0` as `w2BypassCurve`!
  have hrecon : ∀ (z : Euc5) (s : ℝ), morseQuad 3 5 z = s → s < 0 →
      ∃ u : Euc3, ‖u‖ = 1 ∧
        let w₀ := W_sp.flow (-(A_ht s)) (w2BypassWCoord z)
        w2BypassCurve W_sp A_ht u w₀ s = z := by
    intro z s hmq hs_neg
    have hneg_pos : 0 < w2MorseNegSq 3 z := by
      rw [w2MorseQuad_eq_pos_sub_neg] at hmq; linarith [w2MorsePosSq_nonneg 3 z]
    let rx : ℝ := Real.sqrt (w2MorseNegSq 3 z)
    have hrx_pos : 0 < rx := Real.sqrt_pos.mpr hneg_pos
    have hrx_sq : rx ^ 2 = w2MorseNegSq 3 z := Real.sq_sqrt hneg_pos.le
    let u : Euc3 := WithLp.toLp 2 ![z 0 / rx, z 1 / rx, z 2 / rx]
    have hu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [norm_sq_euc3]
        change (z 0 / rx) ^ 2 + (z 1 / rx) ^ 2 + (z 2 / rx) ^ 2 = 1
        rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← w2MorseNegSq_3, hrx_sq,
          div_self hneg_pos.ne']
      nlinarith [norm_nonneg u]
    refine ⟨u, hu, ?_⟩
    dsimp only
    let w₀ := W_sp.flow (-(A_ht s)) (w2BypassWCoord z)
    have hw_rec : W_sp.flow (A_ht s) w₀ = w2BypassWCoord z := by
      dsimp only [w₀]; rw [W_sp.flow_add, add_neg_cancel, W_sp.flow_zero]
    have hA_eq : (-s + Real.sqrt (s ^ 2 + 4 * ‖W_sp.flow (A_ht s) w₀‖ ^ 2)) / 2 = w2MorseNegSq 3 z := by
      rw [hw_rec, norm_sq_w2BypassWCoord, ← hmq, w2MorseQuad_eq_pos_sub_neg]
      have hsq_id : (w2MorsePosSq 3 z - w2MorseNegSq 3 z) ^ 2 + 4 * (w2MorseNegSq 3 z * w2MorsePosSq 3 z) =
          (w2MorsePosSq 3 z + w2MorseNegSq 3 z) ^ 2 := by ring
      rw [hsq_id, Real.sqrt_sq (by linarith [w2MorsePosSq_nonneg 3 z, w2MorseNegSq_nonneg 3 z])]
      ring
    ext i
    dsimp only [w2BypassCurve]
    rw [hA_eq, hw_rec]
    fin_cases i
    · change rx * (z 0 / rx) = z 0; exact mul_div_cancel₀ _ hrx_pos.ne'
    · change rx * (z 1 / rx) = z 1; exact mul_div_cancel₀ _ hrx_pos.ne'
    · change rx * (z 2 / rx) = z 2; exact mul_div_cancel₀ _ hrx_pos.ne'
    · change rx * z 3 / rx = z 3; exact mul_div_cancel_left₀ _ hrx_pos.ne'
    · change rx * z 4 / rx = z 4; exact mul_div_cancel_left₀ _ hrx_pos.ne'
  -- Assemble `W2SwarmSingleBypass5D`:
  refine ⟨{
    Y_kick := Y_kick
    K_ann := K_ann
    hKann_cpt := hKann_cpt
    hKann_sub_ball := hKann_sub_ball
    hKann_height := by
      rintro _ ⟨z, hzK, rfl⟩
      rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall (hKeuc_sub_ball hzK)))]
      exact ⟨by linarith [hzK.1.1], by linarith [hzK.1.2]⟩
    hKann_disj_q := Set.disjoint_left.mpr fun x hx1 hx2 => by
      rcases hx1 with ⟨z₁, hz₁, rfl⟩
      rcases hx2 with ⟨z₂, hz₂, hEq⟩
      have hz₂_tgt : z₂ ∈ φ.target := by
        have hlt : Real.sqrt η / 3 ≤ r_m := by
          have : Real.sqrt η < r_m / 2 := by nlinarith [Real.sq_sqrt hη_pos.le, hη_small, Real.sqrt_nonneg η, hrm_pos]
          linarith
        exact hcb (Metric.ball_subset_closedBall (Metric.ball_subset_ball hlt hz₂))
      have hzeq := φ.symm.injOn (hKeuc_tgt hz₁) hz₂_tgt hEq.symm
      exact Set.disjoint_left.mp hKeuc_disj_0 hz₁ (hzeq ▸ hz₂)
    hY_lie := hY_lie
    hY_out := hY_out
    hcross := fun z_in _ hmq_in hw_in => by
      obtain ⟨u, hu, hrec⟩ := hrecon z_in (-(5 * η / 6)) hmq_in (by linarith)
      have hA_lo : A_ht (-(5 * η / 6)) = 0 := hA_le _ (by linarith)
      have hA_hi : A_ht (-(η / 6)) = 1 := hA_ge _ (by linarith)
      let w₀ := w2BypassWCoord z_in
      have hrec' : w2BypassCurve W_sp A_ht u w₀ (-(5 * η / 6)) = z_in := by
        simpa [hA_lo, W_sp.flow_zero, w₀] using hrec
      obtain ⟨T, γ, I_dom, t_of_s, hT_pos, hI_open, h0T_sub, hγ_curv, ht0, htT, hmap, hback⟩ :=
        hreparam u w₀ hu hw_in
      let z_out := w2BypassCurve W_sp A_ht u w₀ (-(η / 6))
      obtain ⟨_, _, _, hmq_out, hw_out, _⟩ := w2BypassCurve_props W_sp A_ht hu w₀ (by linarith : -(η / 6) < 0)
      have hw_out_eq : w2BypassWCoord z_out = W_sp.flow 1 w₀ := by
        simpa [z_out, hA_hi] using hw_out
      have hw_out_le : ‖w2BypassWCoord z_out‖ ≤ 3 * ρ / 2 := by
        rw [hw_out_eq]
        have := hW_in 1 w₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hw_in)
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      have hmap_lo := hmap (-(5 * η / 6)) ⟨le_rfl, by linarith⟩
      have hmap_hi := hmap (-(η / 6)) ⟨by linarith, le_rfl⟩
      have hγ0 : γ 0 = φ.symm z_in := by have h1 := hmap_lo.2.1; rw [ht0, hrec'] at h1; exact h1
      have hγT : γ T = φ.symm z_out := by have h1 := hmap_hi.2.1; rw [htT] at h1; exact h1
      refine ⟨T, γ, I_dom, z_out, hT_pos, hI_open, h0T_sub, hγ_curv, hγ0, hγT,
        hmap_hi.2.2, hmq_out,
        by rw [hw_out_eq]; exact hW_zero_iff w₀, hw_out_le, fun t ht => ?_⟩
      obtain ⟨s, hs, hγt, hball_s⟩ := hback t ht
      obtain ⟨_, _, _, hmq_s, _, _⟩ := w2BypassCurve_props W_sp A_ht hu w₀ (lt_of_le_of_lt hs.2 (by linarith))
      refine ⟨by rw [hγt]; exact ⟨_, hball_s, rfl⟩, ?_⟩
      rw [hγt, hφ_F _ (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hball_s)), hmq_s]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    hKann_on_cross := by
      rintro _ ⟨z, hzK, rfl⟩
      let s := morseQuad 3 5 z
      obtain ⟨u, hu, hrec⟩ := hrecon z s rfl (lt_of_le_of_lt hzK.1.2 (by linarith))
      let w₀ := W_sp.flow (-(A_ht s)) (w2BypassWCoord z)
      have hw₀_le : ‖w₀‖ ≤ 3 * ρ / 2 := by
        have := hW_in (-(A_ht s)) (w2BypassWCoord z)
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hzK.2)
        simpa [Metric.mem_closedBall, dist_zero_right, w₀] using this
      obtain ⟨T, γ, I_dom, t_of_s, hT_pos, hI_open, h0T_sub, hγ_curv, ht0, htT, hmap, _⟩ :=
        hreparam u w₀ hu hw₀_le
      have hA_lo : A_ht (-(5 * η / 6)) = 0 := hA_le _ (by linarith)
      have hA_hi : A_ht (-(η / 6)) = 1 := hA_ge _ (by linarith)
      let z_in := w2BypassCurve W_sp A_ht u w₀ (-(5 * η / 6))
      let z_out := w2BypassCurve W_sp A_ht u w₀ (-(η / 6))
      obtain ⟨_, _, _, hmq_in, hw_in, _⟩ := w2BypassCurve_props W_sp A_ht hu w₀ (by linarith : -(5 * η / 6) < 0)
      obtain ⟨_, _, _, hmq_out, hw_out, _⟩ := w2BypassCurve_props W_sp A_ht hu w₀ (by linarith : -(η / 6) < 0)
      have hw_in_eq : w2BypassWCoord z_in = w₀ := by simpa [z_in, hA_lo, W_sp.flow_zero] using hw_in
      have hw_out_eq : w2BypassWCoord z_out = W_sp.flow 1 w₀ := by simpa [z_out, hA_hi] using hw_out
      have hw_out_le : ‖w2BypassWCoord z_out‖ ≤ 3 * ρ / 2 := by
        rw [hw_out_eq]
        have := hW_in 1 w₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hw₀_le)
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      have hmap_lo := hmap (-(5 * η / 6)) ⟨le_rfl, by linarith⟩
      have hmap_hi := hmap (-(η / 6)) ⟨by linarith, le_rfl⟩
      have hms := hmap s ⟨by linarith [hzK.1.1], by linarith [hzK.1.2]⟩
      refine ⟨z_in, hmap_lo.2.2, hmq_in, by rw [hw_in_eq]; exact hw₀_le,
        T, γ, I_dom, t_of_s s, z_out, hT_pos, hms.1, hI_open, h0T_sub, hγ_curv,
        by have h1 := hmap_lo.2.1; rw [ht0] at h1; exact h1,
        by rw [hms.2.1, hrec],
        by have h1 := hmap_hi.2.1; rw [htT] at h1; exact h1,
        hmap_hi.2.2, hmq_out,
        by rw [hw_out_eq, hw_in_eq]; exact hW_zero_iff w₀, hw_out_le⟩
    hzero_back := fun z_out _ hmq_out hw_out0 => by
      obtain ⟨u, hu, hrec⟩ := hrecon z_out (-(η / 6)) hmq_out (by linarith)
      have hA_lo : A_ht (-(5 * η / 6)) = 0 := hA_le _ (by linarith)
      have hA_hi : A_ht (-(η / 6)) = 1 := hA_ge _ (by linarith)
      have hW_neg1 : W_sp.flow (-1) 0 = -v := by
        have h1 : W_sp.flow 1 (-v) = 0 := (hW_zero_iff (-v)).mpr rfl
        have h2 := congrArg (W_sp.flow (-1)) h1
        rw [W_sp.flow_add, neg_add_cancel, W_sp.flow_zero] at h2
        exact h2.symm
      have hrec' : w2BypassCurve W_sp A_ht u (-v) (-(η / 6)) = z_out := by
        simpa [hA_hi, hw_out0, hW_neg1] using hrec
      have hnv_le : ‖-v‖ ≤ 3 * ρ / 2 := by rw [norm_neg]; linarith
      obtain ⟨T, γ, I_dom, t_of_s, hT_pos, hI_open, h0T_sub, hγ_curv, ht0, htT, hmap, _⟩ :=
        hreparam u (-v) hu hnv_le
      let z_in := w2BypassCurve W_sp A_ht u (-v) (-(5 * η / 6))
      obtain ⟨_, _, _, hmq_in, hw_in, _⟩ := w2BypassCurve_props W_sp A_ht hu (-v) (by linarith : -(5 * η / 6) < 0)
      have hw_in_eq : w2BypassWCoord z_in = -v := by simpa [z_in, hA_lo, W_sp.flow_zero] using hw_in
      have hmap_lo := hmap (-(5 * η / 6)) ⟨le_rfl, by linarith⟩
      have hmap_hi := hmap (-(η / 6)) ⟨by linarith, le_rfl⟩
      exact ⟨T, γ, I_dom, z_in, hT_pos, hI_open, h0T_sub, hγ_curv,
        by have h1 := hmap_lo.2.1; rw [ht0] at h1; exact h1,
        by have h1 := hmap_hi.2.1; rw [htT, hrec'] at h1; exact h1,
        hmap_lo.2.2, hmq_in, hw_in_eq⟩
  }⟩

set_option maxHeartbeats 600000 in
/-- **Exact `morseFlow 3` exit near `S_asc(q)`**:
Inside a `morseGrad2 3` chart `(φ, r_m)` where `X` is `morseGrad2 3` on `closedBall 0 r_m`, any point
`z_out` at level `morseQuad 3 5 z_out = -c_st` (`c_st ∈ [η / 8, η / 4]`) with
`0 < ‖w2BypassWCoord z_out‖ ≤ 3 * ρ / 2` flows along `w2SwarmMorseFlow 3` cleanly inside `ball 0 (r_m / 2)`
to level `morseQuad 3 5 z_top = η` with `dist z_top (w2EmbedAsc3 '' Metric.sphere 0 (Real.sqrt η))`
bounded by `3 * ρ / Real.sqrt η`! -/
lemma w2_swarm_escape_morse3_exit_near_Sasc_5d
    {η ρ r_m c_st : ℝ} (hrm_pos : 0 < r_m) (hη_pos : 0 < η) (hη_small : 4 * η < (r_m / 2) ^ 2)
    (hρ_pos : 0 < ρ) (hρ_small : 10 * ρ < η)
    (hc_lo : η / 8 ≤ c_st) (hc_hi : c_st ≤ η / 4)
    {z_out : Euc5} (hmq : morseQuad 3 5 z_out = -c_st)
    (hw_ne : w2BypassWCoord z_out ≠ 0) (hw_le : ‖w2BypassWCoord z_out‖ ≤ 3 * ρ / 2) :
    ∃ (T : ℝ) (z_top : Euc5) (u_asc : Euc2),
      0 < T ∧ z_top = w2SwarmMorseFlow 3 T z_out ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, w2SwarmMorseFlow 3 t z_out ∈ Metric.ball (0 : Euc5) (r_m / 2) ∧
        morseQuad 3 5 (w2SwarmMorseFlow 3 t z_out) ∈ Set.Icc (-c_st) η) ∧
      morseQuad 3 5 z_top = η ∧
      u_asc ∈ Metric.sphere (0 : Euc2) (Real.sqrt η) ∧
      ‖z_top - w2EmbedAsc3 u_asc‖ ≤ 3 * ρ / Real.sqrt η := by
  have hneg_ge : η / 8 ≤ w2MorseNegSq 3 z_out := by
    rw [w2MorseQuad_eq_pos_sub_neg] at hmq; linarith [w2MorsePosSq_nonneg 3 z_out]
  have hw_pos : 0 < ‖w2BypassWCoord z_out‖ := norm_pos_iff.mpr hw_ne
  have hprod_pos : 0 < w2MorseNegSq 3 z_out * w2MorsePosSq 3 z_out := by
    rw [← norm_sq_w2BypassWCoord]; positivity
  have hpos_pos : 0 < w2MorsePosSq 3 z_out := by
    by_contra hle; push Not at hle
    have h0 : w2MorsePosSq 3 z_out = 0 := le_antisymm hle (w2MorsePosSq_nonneg 3 z_out)
    rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
  -- Solve `v * e^(4T) - u * e^(-4T) = η`: let `E = (η + √(η² + 4 u v)) / (2 v) > 1`, `T = log E / 4`!
  set u₀ := w2MorseNegSq 3 z_out
  set v₀ := w2MorsePosSq 3 z_out
  have huv_le : u₀ * v₀ ≤ (3 * ρ / 2) ^ 2 := by
    rw [← norm_sq_w2BypassWCoord]; nlinarith [norm_nonneg (w2BypassWCoord z_out)]
  let D := Real.sqrt (η ^ 2 + 4 * u₀ * v₀)
  have hD_ge : η ≤ D := by
    have : η ^ 2 ≤ η ^ 2 + 4 * u₀ * v₀ := by linarith [mul_pos (by linarith : 0 < u₀) hpos_pos]
    calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη_pos.le).symm
      _ ≤ D := Real.sqrt_le_sqrt this
  let E := (η + D) / (2 * v₀)
  have hv₀_lt : v₀ < η / 2 := by
    have h1 : v₀ * (η / 8) ≤ (3 * ρ / 2) ^ 2 := by nlinarith
    nlinarith [hρ_small, hρ_pos, hη_pos]
  have hE_gt1 : 1 < E := by
    dsimp [E]; rw [one_lt_div (by positivity)]; linarith
  let T : ℝ := Real.log E / 4
  have hT_pos : 0 < T := div_pos (Real.log_pos hE_gt1) (by norm_num)
  have hexp_pos : Real.exp (4 * T) = E := by
    have h4 : 4 * T = Real.log E := by dsimp [T]; ring
    rw [h4, Real.exp_log (by linarith)]
  have hexp_neg : Real.exp (-4 * T) = E⁻¹ := by
    rw [show -4 * T = -(4 * T) by ring, Real.exp_neg, hexp_pos]
  let z_top := w2SwarmMorseFlow 3 T z_out
  have hv_top : w2MorsePosSq 3 z_top = (η + D) / 2 := by
    dsimp only [z_top]; rw [w2MorsePosSq_flow, hexp_pos]; dsimp [E]; field_simp [hpos_pos.ne']; ring
  have hu_top : w2MorseNegSq 3 z_top = (D - η) / 2 := by
    dsimp only [z_top]; rw [w2MorseNegSq_flow, hexp_neg]
    have hDsq : D ^ 2 = η ^ 2 + 4 * u₀ * v₀ := Real.sq_sqrt (by nlinarith [hprod_pos])
    dsimp [E]; field_simp [hpos_pos.ne', (show η + D ≠ 0 by linarith)]; nlinarith [hDsq]
  have hmq_top : morseQuad 3 5 z_top = η := by
    rw [w2MorseQuad_eq_pos_sub_neg, hv_top, hu_top]; ring
  have htop_prod : w2MorseNegSq 3 z_top * w2MorsePosSq 3 z_top = u₀ * v₀ := by
    rw [← norm_sq_w2BypassWCoord, w2BypassWCoord_morseFlow, norm_sq_w2BypassWCoord]
  have hu_top_le : w2MorseNegSq 3 z_top ≤ (3 * ρ / 2) ^ 2 / η := by
    have hv_ge : η ≤ w2MorsePosSq 3 z_top := by linarith [hv_top, hD_ge]
    rw [le_div_iff₀ hη_pos]
    calc w2MorseNegSq 3 z_top * η ≤ w2MorseNegSq 3 z_top * w2MorsePosSq 3 z_top :=
          mul_le_mul_of_nonneg_left hv_ge (w2MorseNegSq_nonneg 3 z_top)
      _ = u₀ * v₀ := htop_prod
      _ ≤ (3 * ρ / 2) ^ 2 := huv_le
  -- Radial projection onto `S_asc` at height `η`:
  let r_top : ℝ := Real.sqrt (w2MorsePosSq 3 z_top)
  have hrtop_ge : Real.sqrt η ≤ r_top := Real.sqrt_le_sqrt (by linarith [hv_top, hD_ge])
  have hrtop_pos : 0 < r_top := lt_of_lt_of_le (Real.sqrt_pos.mpr hη_pos) hrtop_ge
  let u_asc : Euc2 := mkEuc2 (Real.sqrt η * z_top 3 / r_top) (Real.sqrt η * z_top 4 / r_top)
  have huasc_sph : u_asc ∈ Metric.sphere (0 : Euc2) (Real.sqrt η) := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖u_asc‖ ^ 2 = (Real.sqrt η) ^ 2 := by
      rw [norm_sq_euc2]; dsimp only [u_asc, mkEuc2_zero, mkEuc2_one]
      have hrt_sq : r_top ^ 2 = z_top 3 ^ 2 + z_top 4 ^ 2 := by
        rw [← w2MorsePosSq_3]; exact Real.sq_sqrt (w2MorsePosSq_nonneg 3 z_top)
      calc (Real.sqrt η * z_top 3 / r_top) ^ 2 + (Real.sqrt η * z_top 4 / r_top) ^ 2
          = Real.sqrt η ^ 2 * (z_top 3 ^ 2 + z_top 4 ^ 2) / r_top ^ 2 := by ring
        _ = Real.sqrt η ^ 2 * r_top ^ 2 / r_top ^ 2 := by rw [hrt_sq]
        _ = Real.sqrt η ^ 2 := mul_div_cancel_right₀ _ (by positivity)
    nlinarith [norm_nonneg u_asc, Real.sqrt_nonneg η]
  have hdist_le : ‖z_top - w2EmbedAsc3 u_asc‖ ≤ 3 * ρ / Real.sqrt η := by
    have hsq_diff : ‖z_top - w2EmbedAsc3 u_asc‖ ^ 2 =
        w2MorseNegSq 3 z_top + (r_top - Real.sqrt η) ^ 2 := by
      rw [norm_sq_euc5, w2MorseNegSq_3]
      change (z_top 0 - 0) ^ 2 + (z_top 1 - 0) ^ 2 + (z_top 2 - 0) ^ 2 +
          (z_top 3 - Real.sqrt η * z_top 3 / r_top) ^ 2 +
          (z_top 4 - Real.sqrt η * z_top 4 / r_top) ^ 2 = _
      have hrt_sq : r_top ^ 2 = z_top 3 ^ 2 + z_top 4 ^ 2 := by
        rw [← w2MorsePosSq_3]; exact Real.sq_sqrt (w2MorsePosSq_nonneg 3 z_top)
      have hfactor : (z_top 3 - Real.sqrt η * z_top 3 / r_top) ^ 2 +
          (z_top 4 - Real.sqrt η * z_top 4 / r_top) ^ 2 =
          (1 - Real.sqrt η / r_top) ^ 2 * (z_top 3 ^ 2 + z_top 4 ^ 2) := by ring
      rw [sub_zero, sub_zero, sub_zero, add_assoc (z_top 0 ^ 2 + z_top 1 ^ 2 + z_top 2 ^ 2), hfactor, ← hrt_sq]
      congr 1; field_simp [hrtop_pos.ne']
    have hrt_diff : (r_top - Real.sqrt η) ^ 2 ≤ w2MorseNegSq 3 z_top := by
      have h1 : r_top ^ 2 - (Real.sqrt η) ^ 2 = w2MorseNegSq 3 z_top := by
        rw [Real.sq_sqrt (w2MorsePosSq_nonneg 3 z_top), Real.sq_sqrt hη_pos.le]
        rw [w2MorseQuad_eq_pos_sub_neg] at hmq_top; linarith
      have h2 : (r_top - Real.sqrt η) ^ 2 ≤ (r_top - Real.sqrt η) * (r_top + Real.sqrt η) := by
        nlinarith [hrtop_ge, Real.sqrt_nonneg η]
      nlinarith
    have hsq_bound : ‖z_top - w2EmbedAsc3 u_asc‖ ^ 2 ≤ (3 * ρ / Real.sqrt η) ^ 2 := by
      rw [hsq_diff, div_pow, Real.sq_sqrt hη_pos.le]
      have h2 : 2 * ((3 * ρ / 2) ^ 2 / η) ≤ (3 * ρ) ^ 2 / η := by
        rw [show 2 * ((3 * ρ / 2) ^ 2 / η) = (2 * (3 * ρ / 2) ^ 2) / η by ring,
          div_le_div_iff_of_pos_right hη_pos]
        nlinarith
      linarith
    nlinarith [norm_nonneg (z_top - w2EmbedAsc3 u_asc), div_nonneg (by positivity : (0 : ℝ) ≤ 3 * ρ) (Real.sqrt_nonneg η)]
  refine ⟨T, z_top, u_asc, hT_pos, rfl, fun t ht => ?_, hmq_top, huasc_sph, hdist_le⟩
  have hu_t : w2MorseNegSq 3 (w2SwarmMorseFlow 3 t z_out) ≤ u₀ := by
    rw [w2MorseNegSq_flow]
    exact mul_le_of_le_one_right (w2MorseNegSq_nonneg 3 z_out) (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
  have hv_t : w2MorsePosSq 3 (w2SwarmMorseFlow 3 t z_out) ≤ w2MorsePosSq 3 z_top := by
    dsimp only [z_top]; rw [w2MorsePosSq_flow, w2MorsePosSq_flow]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) (w2MorsePosSq_nonneg 3 z_out)
  have hu_t_ge : w2MorseNegSq 3 z_top ≤ w2MorseNegSq 3 (w2SwarmMorseFlow 3 t z_out) := by
    dsimp only [z_top]; rw [w2MorseNegSq_flow, w2MorseNegSq_flow]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) (w2MorseNegSq_nonneg 3 z_out)
  have hv_t_ge : v₀ ≤ w2MorsePosSq 3 (w2SwarmMorseFlow 3 t z_out) := by
    rw [w2MorsePosSq_flow]
    exact le_mul_of_one_le_right (w2MorsePosSq_nonneg 3 z_out) (Real.one_le_exp (by linarith [ht.1]))
  have hball_t : w2SwarmMorseFlow 3 t z_out ∈ Metric.ball (0 : Euc5) (r_m / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hu₀_le : u₀ ≤ η := by rw [w2MorseQuad_eq_pos_sub_neg] at hmq; linarith [hv₀_lt]
    have hvtop_le : w2MorsePosSq 3 z_top ≤ 2 * η := by
      have hD_le : D ≤ 2 * η := by
        have h1 : η ^ 2 + 4 * u₀ * v₀ ≤ (2 * η) ^ 2 := by nlinarith [huv_le, hρ_small, hρ_pos, hη_pos]
        calc D ≤ Real.sqrt ((2 * η) ^ 2) := Real.sqrt_le_sqrt h1
          _ = 2 * η := Real.sqrt_sq (by linarith)
      linarith [hv_top]
    have hnsq : ‖w2SwarmMorseFlow 3 t z_out‖ ^ 2 ≤ u₀ + w2MorsePosSq 3 z_top := by
      rw [w2NormSq_eq_neg_add_pos 3]; linarith [hu_t, hv_t]
    have hlt_sq : ‖w2SwarmMorseFlow 3 t z_out‖ ^ 2 < (r_m / 2) ^ 2 := by
      linarith [hη_small, hη_pos, hu₀_le, hvtop_le]
    have hr2_pos : 0 < r_m / 2 := half_pos hrm_pos
    nlinarith [norm_nonneg (w2SwarmMorseFlow 3 t z_out)]
  refine ⟨hball_t, ?_, ?_⟩
  · rw [w2MorseQuad_eq_pos_sub_neg]; rw [w2MorseQuad_eq_pos_sub_neg] at hmq; linarith
  · rw [w2MorseQuad_eq_pos_sub_neg]; rw [w2MorseQuad_eq_pos_sub_neg] at hmq_top; linarith

end SingleCritBypass

/-! ## Section 2 — Intrinsic Escape / Critical-Hit Relations & Open Safe Tube -/

section OpenSafeTube

/-- Intrinsic (cutoff-flow-independent) clean forward escape from `x` to `b_hi` inside `[a_lo, b_hi]`. -/
def W2SwarmReachesLevel
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (F : M → ℝ) (X : SmoothVectorField 5 M) (a_lo b_hi : ℝ) (x : M) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
    0 ≤ T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
    X.IsIntegralCurve γ I_dom ∧ γ 0 = x ∧ F (γ T) = b_hi ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, a_lo ≤ F (γ t) ∧ F (γ t) ≤ b_hi ∧ ¬ IsCriticalPt 5 F (γ t)

/-- Intrinsic forward convergence of `x` to critical point `q` inside `[a_lo, b_hi]`. -/
def W2SwarmHitsCrit
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (F : M → ℝ) (X : SmoothVectorField 5 M) (a_lo b_hi : ℝ) (x q : M) : Prop :=
  IsCriticalPt 5 F q ∧
  ∃ (γ : ℝ → M) (I_dom : Set ℝ),
    IsOpen I_dom ∧ Set.Ici (0 : ℝ) ⊆ I_dom ∧
    X.IsIntegralCurve γ I_dom ∧ γ 0 = x ∧ Tendsto γ atTop (𝓝 q) ∧
    ∀ t ≥ (0 : ℝ), a_lo ≤ F (γ t) ∧ F (γ t) ≤ b_hi

/-- Intrinsic saddle-to-saddle connection from critical `q` to distinct critical `q'` inside `[a_lo, b_hi]`. -/
def W2SwarmCritToCrit
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (F : M → ℝ) (X : SmoothVectorField 5 M) (a_lo b_hi : ℝ) (q q' : M) : Prop :=
  IsCriticalPt 5 F q ∧ IsCriticalPt 5 F q' ∧ q ≠ q' ∧
  ∃ γ : ℝ → M, X.IsIntegralCurve γ Set.univ ∧
    Tendsto γ atBot (𝓝 q) ∧ Tendsto γ atTop (𝓝 q') ∧
    ∀ t : ℝ, a_lo ≤ F (γ t) ∧ F (γ t) ≤ b_hi

/-- Uniqueness of forward critical limit for `W2SwarmHitsCrit`. -/
lemma w2_swarm_escape_hitsCrit_unique
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M} {a_lo b_hi : ℝ} {x q₁ q₂ : M}
    (h1 : W2SwarmHitsCrit F X a_lo b_hi x q₁) (h2 : W2SwarmHitsCrit F X a_lo b_hi x q₂) :
    q₁ = q₂ := by
  obtain ⟨_, γ₁, I₁, hI₁, hsub₁, hcurv₁, h0₁, hlim₁, _⟩ := h1
  obtain ⟨_, γ₂, I₂, hI₂, hsub₂, hcurv₂, h0₂, hlim₂, _⟩ := h2
  have heq : ∀ t ≥ (0 : ℝ), γ₁ t = γ₂ t := fun t ht => by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hI₁.inter hI₂) 0
      ⟨hsub₁ Set.self_mem_Ici, hsub₂ Set.self_mem_Ici⟩
    let I_oo : Set ℝ := Set.Ioo (-δ) (t + 1)
    have hIoo_sub : I_oo ⊆ I₁ ∩ I₂ := fun s hs => by
      by_cases hs0 : 0 ≤ s
      · exact ⟨hsub₁ hs0, hsub₂ hs0⟩
      · exact hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (not_le.mp hs0)]; linarith [hs.1])
    have hc₁ : X.IsIntegralCurve γ₁ I_oo :=
      ⟨hcurv₁.1.mono (hIoo_sub.trans Set.inter_subset_left),
       fun s hs => hcurv₁.2 s (hIoo_sub hs).1⟩
    have hc₂ : X.IsIntegralCurve γ₂ I_oo :=
      ⟨hcurv₂.1.mono (hIoo_sub.trans Set.inter_subset_right),
       fun s hs => hcurv₂.2 s (hIoo_sub hs).2⟩
    exact X.integralCurve_unique_of_Ioo ⟨by linarith, by linarith⟩ hc₁ hc₂ (h0₁.trans h0₂.symm)
      t ⟨by linarith, by linarith⟩
  have hlim₂' : Tendsto γ₁ atTop (𝓝 q₂) :=
    hlim₂.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (heq t ht).symm)
  exact tendsto_nhds_unique hlim₁ hlim₂'

/-- A point reaching `b_hi` cleanly (when `F q < b_hi`) cannot satisfy `W2SwarmHitsCrit F X a_lo b_hi x q`. -/
lemma w2_swarm_escape_not_hitsCrit_of_reaches
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M} (hX_nn : ∀ z, 0 ≤ X.lieDeriv F z)
    {a_lo b_hi : ℝ} {x q : M} (hq_lt : F q < b_hi)
    (hreach : W2SwarmReachesLevel F X a_lo b_hi x) :
    ¬ W2SwarmHitsCrit F X a_lo b_hi x q := by
  intro hhit
  obtain ⟨T, γ₁, I₁, hT, hI₁, hsub₁, hcurv₁, h0₁, hFT₁, _⟩ := hreach
  obtain ⟨_, γ₂, I₂, hI₂, hsub₂, hcurv₂, h0₂, hlim₂, _⟩ := hhit
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hI₁.inter hI₂) 0
    ⟨hsub₁ ⟨le_rfl, hT⟩, hsub₂ Set.self_mem_Ici⟩
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp (hI₁.inter hI₂) T
    ⟨hsub₁ ⟨hT, le_rfl⟩, hsub₂ hT⟩
  let I_oo : Set ℝ := Set.Ioo (-δ) (T + δ')
  have hIoo_sub : I_oo ⊆ I₁ ∩ I₂ := fun s hs => by
    rcases lt_or_ge s 0 with h1 | h1
    · exact hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]; linarith [hs.1])
    · rcases le_or_gt s T with h2 | h2
      · exact ⟨hsub₁ ⟨h1, h2⟩, hsub₂ h1⟩
      · exact hδ'_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]; linarith [hs.2])
  have hc₁ : X.IsIntegralCurve γ₁ I_oo :=
    ⟨hcurv₁.1.mono (hIoo_sub.trans Set.inter_subset_left), fun s hs => hcurv₁.2 s (hIoo_sub hs).1⟩
  have hc₂ : X.IsIntegralCurve γ₂ I_oo :=
    ⟨hcurv₂.1.mono (hIoo_sub.trans Set.inter_subset_right), fun s hs => hcurv₂.2 s (hIoo_sub hs).2⟩
  have hγT : γ₂ T = γ₁ T :=
    (X.integralCurve_unique_of_Ioo ⟨by linarith, by linarith⟩ hc₁ hc₂ (h0₁.trans h0₂.symm)
      T ⟨by linarith, by linarith⟩).symm
  have hmono : MonotoneOn (fun t => F (γ₂ t)) (Set.Ici (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hcol : IsPosCollinearCurve X γ₂ t₁ t₂ :=
      isPosCollinearCurve_of_isIntegralCurve
        (hcurv₂.1.mono fun s hs => hsub₂ (ht₁.trans hs.1))
        ⟨hcurv₂.1.mono fun s hs => hsub₂ (ht₁.trans hs.1.le),
         fun s hs => hcurv₂.2 s (hsub₂ (ht₁.trans hs.1.le))⟩
    exact isPosCollinearCurve_monotoneOn hcol hF hX_nn ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
  have hFlim : Tendsto (fun t => F (γ₂ t)) atTop (𝓝 (F q)) :=
    (hF.continuous.tendsto q).comp hlim₂
  have hge : ∀ᶠ t in atTop, b_hi ≤ F (γ₂ t) :=
    (eventually_ge_atTop T).mono fun t ht => by
      have h1 : F (γ₂ T) ≤ F (γ₂ t) := hmono hT (hT.trans ht) ht
      rwa [hγT, hFT₁] at h1
  have hle : b_hi ≤ F q := ge_of_tendsto hFlim hge
  linarith

/-- Forward translation invariance of `W2SwarmHitsCrit` along an `X`-integral curve segment. -/
lemma w2_swarm_escape_hitsCrit_iff_of_segment
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M} {a_lo b_hi : ℝ}
    {T : ℝ} {γ : ℝ → M} {I_dom : Set ℝ}
    (hT : 0 ≤ T) (hI_open : IsOpen I_dom) (hsub : Set.Icc (0 : ℝ) T ⊆ I_dom)
    (hcurv : X.IsIntegralCurve γ I_dom)
    (hband : ∀ t ∈ Set.Icc (0 : ℝ) T, a_lo ≤ F (γ t) ∧ F (γ t) ≤ b_hi) (q : M) :
    W2SwarmHitsCrit F X a_lo b_hi (γ 0) q ↔ W2SwarmHitsCrit F X a_lo b_hi (γ T) q := by
  constructor
  · rintro ⟨hqc, α, Iα, hIα, hαsub, hαcurv, hα0, hαlim, hαbd⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hI_open.inter hIα) 0
      ⟨hsub ⟨le_rfl, hT⟩, hαsub Set.self_mem_Ici⟩
    obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp (hI_open.inter hIα) T
      ⟨hsub ⟨hT, le_rfl⟩, hαsub hT⟩
    let I_oo : Set ℝ := Set.Ioo (-δ) (T + δ')
    have hIoo_sub : I_oo ⊆ I_dom ∩ Iα := fun s hs => by
      rcases lt_or_ge s 0 with h1 | h1
      · exact hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]; linarith [hs.1])
      · rcases le_or_gt s T with h2 | h2
        · exact ⟨hsub ⟨h1, h2⟩, hαsub h1⟩
        · exact hδ'_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]; linarith [hs.2])
    have hαT : α T = γ T :=
      X.integralCurve_unique_of_Ioo ⟨by linarith, by linarith⟩
        ⟨hαcurv.1.mono (hIoo_sub.trans Set.inter_subset_right), fun s hs => hαcurv.2 s (hIoo_sub hs).2⟩
        ⟨hcurv.1.mono (hIoo_sub.trans Set.inter_subset_left), fun s hs => hcurv.2 s (hIoo_sub hs).1⟩
        hα0 T ⟨by linarith, by linarith⟩
    let β : ℝ → M := fun t => α (t + T)
    let Iβ : Set ℝ := (fun t => t + T) ⁻¹' Iα
    have hβcurv : X.IsIntegralCurve β Iβ := by
      refine ⟨hαcurv.1.comp (continuous_id.add continuous_const).continuousOn (fun _ ht => ht),
        fun t ht e he hsrc => ?_⟩
      have hd := hαcurv.2 (t + T) ht e he hsrc
      have hlin : HasDerivAt (fun τ : ℝ => τ + T) 1 t := by simpa using (hasDerivAt_id' t).add_const T
      have hd := (hαcurv.2 (t + T) ht e he hsrc).scomp t hlin
      rw [one_smul] at hd
      exact hd
    exact ⟨hqc, β, Iβ, hIα.preimage (continuous_id.add continuous_const),
      fun t ht => hαsub (show (0 : ℝ) ≤ t + T by linarith [show (0 : ℝ) ≤ t from ht, hT]), hβcurv, by dsimp [β]; rw [zero_add, hαT],
      hαlim.comp (tendsto_atTop_add_const_right atTop T tendsto_id),
      fun t ht => hαbd (t + T) (by linarith)⟩
  · rintro ⟨hqc, β, Iβ, hIβ, hβsub, hβcurv, hβ0, hβlim, hβbd⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hI_open 0 (hsub ⟨le_rfl, hT⟩)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hI_open T (hsub ⟨hT, le_rfl⟩)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hIβ 0 (hβsub Set.self_mem_Ici)
    let d := min δ₁ δ₂
    have hd_pos : 0 < d := lt_min hδ₁_pos hδ₂_pos
    -- On `Ioo (T - d) (T + d)`, `γ` and `t ↦ β (t - T)` agree!
    have hβshift_curv : X.IsIntegralCurve (fun t => β (t - T)) (Set.Ioo (T - d) (T + d)) := by
      refine ⟨hβcurv.1.comp (continuous_id.sub continuous_const).continuousOn (fun t ht =>
          hδ₂_sub (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
            exact ⟨by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.1],
              by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.2]⟩)),
        fun t ht e he hsrc => ?_⟩
      have hmem : t - T ∈ Iβ := hδ₂_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.1],
          by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.2]⟩)
      have hlin : HasDerivAt (fun τ : ℝ => τ - T) 1 t := by simpa using (hasDerivAt_id' t).sub_const T
      have hd := (hβcurv.2 (t - T) hmem e he hsrc).scomp t hlin
      rw [one_smul] at hd
      exact hd
    have hγmid_curv : X.IsIntegralCurve γ (Set.Ioo (T - d) (T + d)) :=
      ⟨hcurv.1.mono fun t ht => hδ₁_sub (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.1],
            by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.2]⟩),
       fun t ht => hcurv.2 t (hδ₁_sub (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.1],
            by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.2]⟩))⟩
    have hag : ∀ t ∈ Set.Ioo (T - d) (T + d), γ t = β (t - T) := fun t ht =>
      X.integralCurve_unique_of_Ioo (t₀ := T) ⟨by linarith [hd_pos], by linarith [hd_pos]⟩ hγmid_curv hβshift_curv
        (by rw [sub_self, hβ0]) t ht
    let α : ℝ → M := fun t => if t ≤ T then γ t else β (t - T)
    let Iα : Set ℝ := Set.Ioi (-δ)
    have hα_ev_lo : ∀ t ∈ Iα, t < T + d → α =ᶠ[𝓝 t] γ := fun t _ ht => by
      by_cases hlt : t < T
      · exact Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs => ite_eq_left (le_of_lt hs)
      · have hmem : t ∈ Set.Ioo (T - d) (T + d) := ⟨by linarith [hd_pos], ht⟩
        exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmem) fun s hs => by
          dsimp only [α]; by_cases hle : s ≤ T
          · exact ite_eq_left hle
          · rw [ite_eq_right hle, hag s hs]
    have hα_ev_hi : ∀ t ∈ Iα, T - d < t → α =ᶠ[𝓝 t] fun s => β (s - T) := fun t _ ht => by
      by_cases hgt : T < t
      · exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs => ite_eq_right (not_le.mpr hs)
      · have hmem : t ∈ Set.Ioo (T - d) (T + d) := ⟨ht, by linarith [hd_pos]⟩
        exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmem) fun s hs => by
          dsimp only [α]; by_cases hle : s ≤ T
          · rw [ite_eq_left hle, hag s hs]
          · exact ite_eq_right hle
    have hα_curv : X.IsIntegralCurve α Iα := by
      refine ⟨fun t ht => ?_, fun t ht e he hsrc => ?_⟩
      · by_cases hlt : t < T + d
        · have ht_I : t ∈ I_dom := by
            rcases lt_or_ge t 0 with h1 | h1
            · exact hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]; linarith [show -δ < t from ht])
            · rcases le_or_gt t T with h2 | h2
              · exact hsub ⟨h1, h2⟩
              · exact hδ₁_sub (by
                  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]
                  have : d ≤ δ₁ := min_le_left _ _
                  linarith)
          exact ((hcurv.1.continuousAt (hI_open.mem_nhds ht_I)).congr (hα_ev_lo t ht hlt).symm).continuousWithinAt
        · have hgt : T - d < t := by linarith [hd_pos]
          have ht_β : t - T ∈ Iβ := hβsub (show (0 : ℝ) ≤ t - T by linarith [hd_pos])
          have hc : ContinuousAt (fun s => β (s - T)) t :=
            ContinuousAt.comp (g := β) (f := fun s => s - T) (hβcurv.1.continuousAt (hIβ.mem_nhds ht_β))
              (continuous_id.sub continuous_const).continuousAt
          exact (hc.congr (hα_ev_hi t ht hgt).symm).continuousWithinAt
      · by_cases hlt : t < T + d
        · have ht_I : t ∈ I_dom := by
            rcases lt_or_ge t 0 with h1 | h1
            · exact hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]; linarith [show -δ < t from ht])
            · rcases le_or_gt t T with h2 | h2
              · exact hsub ⟨h1, h2⟩
              · exact hδ₁_sub (by
                  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]
                  have : d ≤ δ₁ := min_le_left _ _
                  linarith)
          have hev := hα_ev_lo t ht hlt
          have hval : α t = γ t := hev.eq_of_nhds
          rw [hval] at hsrc ⊢
          exact (hcurv.2 t ht_I e he hsrc).congr_of_eventuallyEq (hev.mono fun s hs => congrArg e hs)
        · have hgt : T - d < t := by linarith [hd_pos]
          have ht_β : t - T ∈ Iβ := hβsub (show (0 : ℝ) ≤ t - T by linarith [hd_pos])
          have hev := hα_ev_hi t ht hgt
          have hval : α t = β (t - T) := hev.eq_of_nhds
          rw [hval] at hsrc ⊢
          have hlin : HasDerivAt (fun τ : ℝ => τ - T) 1 t := by simpa using (hasDerivAt_id' t).sub_const T
          have hd := (hβcurv.2 (t - T) ht_β e he hsrc).scomp t hlin
          simp only [one_smul] at hd
          exact hd.congr_of_eventuallyEq (hev.mono fun s hs => congrArg e hs)
    refine ⟨hqc, α, Iα, isOpen_Ioi, fun t ht => by show -δ < t; linarith [show (0 : ℝ) ≤ t from ht, hδ_pos], hα_curv,
      by dsimp [α]; exact ite_eq_left hT, ?_, fun t ht => ?_⟩
    · have hlim_sh : Tendsto (fun t => β (t - T)) atTop (𝓝 q) :=
        hβlim.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
      exact hlim_sh.congr' ((eventually_gt_atTop T).mono fun t ht => (ite_eq_right (not_le.mpr ht)).symm)
    · dsimp only [α]
      by_cases hle : t ≤ T
      · rw [ite_eq_left hle]; exact hband t ⟨ht, hle⟩
      · rw [ite_eq_right hle]; exact hβbd (t - T) (by linarith)

/-- **Intrinsic Forward Dichotomy (`w2_swarm_escape_dichotomy_intrinsic_5d`)**:
Under `X` with global spread `R` and compact slabs on `[a_lo, b_hi]`, where every critical point
in `[a_lo, b_hi]` lies in `(a_w, b_w)` and has an adapted `morseGrad2 3` germ, for EVERY regular
point `x` with `a_lo < F x < b_hi`:
EITHER `W2SwarmReachesLevel F X a_lo b_hi x`,
OR `∃ q, IsCriticalPt 5 F q ∧ F x < F q ∧ F q < b_w ∧ r_sm q ≤ r_sm x + R ∧ W2SwarmHitsCrit F X a_lo b_hi x q`! -/
theorem w2_swarm_escape_dichotomy_intrinsic_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ z, 0 ≤ X.lieDeriv F z)
    (hX_pos : ∀ z, 0 < X.lieDeriv F z ↔ ¬ IsCriticalPt 5 F z)
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {a_lo a_w b_w b_hi : ℝ} (_ha_lo : a_lo < a_w) (_hb_hi : b_w < b_hi)
    (hK_cpt : ∀ s : ℝ, IsCompact {z : M | a_lo ≤ F z ∧ F z ≤ b_hi ∧ r_sm z ≤ s})
    (hcrit_in : ∀ q : M, a_lo ≤ F q → F q ≤ b_hi → IsCriticalPt 5 F q →
      a_w < F q ∧ F q < b_w ∧ W2SwarmEscapeGerm5D F X q 3)
    {x : M} (hx_reg : ¬ IsCriticalPt 5 F x) (hx_lo : a_lo < F x) (hx_hi : F x < b_hi) :
    W2SwarmReachesLevel F X a_lo b_hi x ∨
    ∃ q : M, IsCriticalPt 5 F q ∧ F x < F q ∧ F q < b_w ∧ r_sm q ≤ r_sm x + R ∧
      W2SwarmHitsCrit F X a_lo b_hi x q := by
  let K_x : Set M := {z : M | a_lo ≤ F z ∧ F z ≤ b_hi ∧ r_sm z ≤ r_sm x + R}
  have hKx_cpt : IsCompact K_x := hK_cpt (r_sm x + R)
  obtain ⟨Y, W, _, Φ, hW_open, hKW, _, _, _, hY_eq, _, ⟨η_c, _, hηc_Icc, hY_smul⟩,
    hΦ0, hΦadd, hΦsm, hΦcurv⟩ :=
    exists_w2_compact_cutoff_flow_5d X hKx_cpt isOpen_univ (Set.subset_univ K_x)
  have hY_nn : ∀ z, 0 ≤ Y.lieDeriv F z := fun z => by
    unfold SmoothVectorField.lieDeriv; rw [hY_smul z, map_smul, smul_eq_mul]
    exact mul_nonneg (hηc_Icc z).1 (hX_nn z)
  have hmono : ∀ z, Monotone (fun t => F (Φ t z)) := fun z =>
    monotone_of_deriv_nonneg
      (fun t => ((hΦcurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
      (fun t => by rw [((hΦcurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hY_nn _)
  rcases w2_swarm_escape_forward_dichotomy_5d hF hX_nn hX_pos hR_nn hX_spread hY_eq hηc_Icc
      hY_smul hΦ0 hΦadd hΦsm hΦcurv hx_lo.le hx_hi hKx_cpt hKW with
    ⟨T, hT_pos, hFT, hstay⟩ | ⟨q, hq_crit, hFq_ge, hFq_le, hqr, hclust⟩
  · left
    let I_dom : Set ℝ := (fun t => Φ t x) ⁻¹' W
    have hcont : Continuous (fun t => Φ t x) :=
      hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
    have hI_open : IsOpen I_dom := hW_open.preimage hcont
    have hsub : Set.Icc (0 : ℝ) T ⊆ I_dom := fun t ht => (hstay t ht).2.2.2
    have hcurv : X.IsIntegralCurve (fun t => Φ t x) I_dom := by
      refine ⟨hcont.continuousOn, fun t ht e he hsrc => ?_⟩
      have hd := (hΦcurv x).2 t (Set.mem_univ t) e he hsrc
      have hcv : chartVec e X.toFun (e (Φ t x)) = chartVec e Y.toFun (e (Φ t x)) := by
        unfold chartVec; rw [e.left_inv hsrc, hY_eq _ ht]
      rwa [hcv]
    have hreg : ∀ t ∈ Set.Icc (0 : ℝ) T, ¬ IsCriticalPt 5 F (Φ t x) := by
      have hne : F (Φ T x) ≠ F x := by rw [hFT]; exact hx_hi.ne'
      exact w2_swarm_escape_regular_along_segment_5d hF hΦ0 hΦadd hΦcurv
        (U_big := W ∩ {z | a_lo ≤ F z ∧ F z ≤ b_hi})
        (fun z hz => hY_eq z hz.1)
        (fun z hz hzc => ⟨3, (hcrit_in z hz.2.1 hz.2.2 hzc).2.2⟩)
        hT_pos.le hne
        (fun s hs => ⟨(hstay s hs).2.2.2, hx_lo.le.trans (hstay s hs).1, (hstay s hs).2.1⟩)
    exact ⟨T, fun t => Φ t x, I_dom, hT_pos.le, hI_open, hsub, hcurv, hΦ0 x, hFT,
      fun t ht => ⟨hx_lo.le.trans (hstay t ht).1, (hstay t ht).2.1, hreg t ht⟩⟩
  · right
    -- Here `q` is a critical cluster point in `K_x`; since `x` is regular, `F x < F q`!
    obtain ⟨hFq_lo, hFq_hi, φ, r_m, hφ_ma, hq_src, hq_0, hrm_pos, hcb, hφ_F, hφ_X⟩ :=
      hcrit_in q (hx_lo.le.trans hFq_ge) hFq_le hq_crit
    have hFx_lt_Fq : F x < F q := by
      refine lt_of_le_of_ne hFq_ge fun hEq => ?_
      have hpos_x : 0 < X.lieDeriv F x := (hX_pos x).mpr hx_reg
      have hx_W : x ∈ W := hKW ⟨hx_lo.le, hx_hi.le, by linarith⟩
      have hd0 : HasDerivAt (fun t => F (Φ t x)) (X.lieDeriv F x) 0 := by
        have h1 := (hΦcurv x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ (0 : ℝ))
        rw [hΦ0] at h1
        have h2 : Y.lieDeriv F x = X.lieDeriv F x := by unfold SmoothVectorField.lieDeriv; rw [hY_eq x hx_W]
        rwa [h2] at h1
      -- By positive derivative at `0`, `∃ t > 0, F (Φ t x) > F x = F q`, contradicting `F (Φ t x) ≤ F q`!
      have hslope : Tendsto (fun t => (F (Φ t x) - F (Φ 0 x)) / t) (𝓝[>] 0) (𝓝 (X.lieDeriv F x)) := by
        have h1 := hd0.tendsto_slope_zero_right
        simpa [smul_eq_mul, inv_mul_eq_div] using h1
      obtain ⟨t, ht_gt, ht_pos⟩ := ((hslope.eventually (Ioi_mem_nhds (half_lt_self hpos_x))).and self_mem_nhdsWithin).exists
      have hF_le : F (Φ t x) ≤ F q := by
        by_contra hgt; push Not at hgt
        have hopen : IsOpen {z : M | F z < F (Φ t x)} := isOpen_lt hF.continuous continuous_const
        obtain ⟨t', ht'_lt, ht'_ge⟩ :=
          ((mapClusterPt_iff_frequently.mp hclust _ (hopen.mem_nhds hgt)).and_eventually
            (eventually_ge_atTop t)).exists
        exact not_lt.mpr (hmono x ht'_ge) ht'_lt
      rw [hΦ0, hEq] at ht_gt
      have hpos_div : 0 < (F (Φ t x) - F q) / t := lt_trans (by positivity) ht_gt
      have : 0 < F (Φ t x) - F q := (div_pos_iff_of_pos_right ht_pos).mp hpos_div
      linarith
    -- Shrink `r_m` so `φ.symm '' closedBall 0 r' ⊆ W`, pick `η > 0` with `F x < F q - η` and `2*η < (r'/2)^2`:
    have hq_W : q ∈ W := hKW ⟨hx_lo.le.trans hFq_ge, hFq_le, hqr⟩
    have hcont_symm : ContinuousAt φ.symm 0 :=
      φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hcb (Metric.mem_closedBall_self hrm_pos.le)))
    have hq_symm0 : φ.symm 0 = q := by rw [← hq_0, φ.left_inv hq_src]
    obtain ⟨r_w, hrw_pos, hrw_sub⟩ := Metric.continuousAt_iff.mp hcont_symm
      (Metric.isOpen_iff.mp hW_open q hq_W).choose (Metric.isOpen_iff.mp hW_open q hq_W).choose_spec.1
    let r' : ℝ := min r_m (r_w / 2)
    have hr'_pos : 0 < r' := lt_min hrm_pos (half_pos hrw_pos)
    have hr'_le : r' ≤ r_m := min_le_left _ _
    have hball_W : φ.symm '' Metric.closedBall (0 : Euc5) r' ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩
      have hz_lt : dist z 0 < r_w := by
        have hle : dist z 0 ≤ r' := Metric.mem_closedBall.mp hz
        have : r' ≤ r_w / 2 := min_le_right _ _
        linarith
      have hdist := hrw_sub hz_lt
      rw [hq_symm0] at hdist
      exact (Metric.isOpen_iff.mp hW_open q hq_W).choose_spec.2 hdist
    let η : ℝ := min ((F q - F x) / 2) ((r' / 2) ^ 2 / 4)
    have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
    have hη_lo : F x < F q - η := by have : η ≤ (F q - F x) / 2 := min_le_left _ _; linarith
    have hη_sm : 2 * η < (r' / 2) ^ 2 := by have : η ≤ (r' / 2) ^ 2 / 4 := min_le_right _ _; linarith
    obtain ⟨T, z_hit, hT_pos, hzhit_cb, hΦT, hzhit_v, hzhit_u, _⟩ :=
      w2_swarm_escape_morse_crit_approach_5d hF hΦ0 hΦadd hΦsm hΦcurv hmono hW_open hY_eq
        hφ_ma hq_src hq_0 hr'_pos ((Metric.closedBall_subset_closedBall hr'_le).trans hcb) hball_W
        (fun z hz => hφ_F z (Metric.closedBall_subset_closedBall hr'_le hz))
        (fun z hz => hφ_X z (Metric.closedBall_subset_closedBall hr'_le hz))
        hη_pos hη_sm hη_lo hclust
    -- For all `s ≥ 0`, `Φ (T + s) x = φ.symm (w2SwarmMorseFlow 3 s z_hit) → q`!
    have hflow_all : ∀ s ≥ (0 : ℝ), Φ (T + s) x = φ.symm (w2SwarmMorseFlow 3 s z_hit) := fun s hs => by
      have hfl_cont : Continuous (fun τ => w2SwarmMorseFlow 3 τ z_hit) :=
        continuous_iff_continuousAt.mpr fun τ => (w2SwarmMorseFlow_hasDerivAt 3 τ z_hit).continuousAt
      let I_ok : Set ℝ := (fun τ => w2SwarmMorseFlow 3 τ z_hit) ⁻¹' Metric.ball (0 : Euc5) r'
      have hIok_open : IsOpen I_ok := Metric.isOpen_ball.preimage hfl_cont
      have hIcc_ok : Set.Icc (0 : ℝ) s ⊆ I_ok := fun τ hτ => by
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
        have hv0 : w2MorsePosSq 3 (w2SwarmMorseFlow 3 τ z_hit) = 0 := by rw [w2MorsePosSq_flow, hzhit_v, zero_mul]
        have hu_le : w2MorseNegSq 3 (w2SwarmMorseFlow 3 τ z_hit) ≤ η := by
          rw [w2MorseNegSq_flow, hzhit_u]
          exact mul_le_of_le_one_right hη_pos.le (Real.exp_le_one_iff.mpr (by linarith [hτ.1]))
        have hnsq : ‖w2SwarmMorseFlow 3 τ z_hit‖ ^ 2 < r' ^ 2 := by
          rw [w2NormSq_eq_neg_add_pos 3, hv0, add_zero]; nlinarith [hη_sm, hr'_pos]
        nlinarith [norm_nonneg (w2SwarmMorseFlow 3 τ z_hit), hr'_pos]
      have hcurv_m := w2_swarm_escape_morseFlow_isIntegralCurve_5d hφ_ma
        ((Metric.closedBall_subset_closedBall hr'_le).trans hcb)
        (fun z hz => hφ_X z (Metric.closedBall_subset_closedBall hr'_le hz)) hIok_open fun τ hτ => hτ
      have hag := w2_flow_agrees_on_segment_5d hW_open hY_eq Φ hΦ0 hΦcurv hIok_open hcurv_m
        (by rw [Set.uIcc_of_le hs]; exact hIcc_ok)
        (fun τ hτ => by
          rw [Set.uIcc_of_le hs] at hτ
          exact hball_W ⟨_, Metric.ball_subset_closedBall (hIcc_ok hτ), rfl⟩)
        s Set.right_mem_uIcc
      rw [w2SwarmMorseFlow_zero, ← hΦT, hΦadd, add_comm] at hag
      exact hag
    have hlim_q : Tendsto (fun t => Φ t x) atTop (𝓝 q) := by
      have hlim_z : Tendsto (fun s => w2SwarmMorseFlow 3 s z_hit) atTop (𝓝 (0 : Euc5)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        refine ⟨max 0 (Real.log (η / (ε / 2) ^ 2) / 4 + 1), fun s hs => ?_⟩
        rw [dist_zero_right]
        have hs0 : 0 ≤ s := (le_max_left _ _).trans hs
        have hv0 : w2MorsePosSq 3 (w2SwarmMorseFlow 3 s z_hit) = 0 := by rw [w2MorsePosSq_flow, hzhit_v, zero_mul]
        have hexp_lt : η * Real.exp (-4 * s) < ε ^ 2 := by
          have hs_gt : Real.log (η / (ε / 2) ^ 2) / 4 < s := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hs)
          have hlog : Real.log (η / (ε / 2) ^ 2) < 4 * s := by linarith
          have h1 : η / (ε / 2) ^ 2 < Real.exp (4 * s) := by
            rw [← Real.exp_log (div_pos hη_pos (by positivity))]
            exact Real.exp_lt_exp.mpr hlog
          have h2 : η * Real.exp (-4 * s) < (ε / 2) ^ 2 := by
            rw [show -4 * s = -(4 * s) by ring, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
            have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (ε / 2) ^ 2)).mp h1
            linarith
          nlinarith
        have hnsq : ‖w2SwarmMorseFlow 3 s z_hit‖ ^ 2 < ε ^ 2 := by
          rw [w2NormSq_eq_neg_add_pos 3, hv0, add_zero, w2MorseNegSq_flow, hzhit_u]; exact hexp_lt
        nlinarith [norm_nonneg (w2SwarmMorseFlow 3 s z_hit)]
      have hlim_s : Tendsto (fun s => Φ (T + s) x) atTop (𝓝 q) := by
        have h1 : Tendsto (fun s => φ.symm (w2SwarmMorseFlow 3 s z_hit)) atTop (𝓝 q) := by
          rw [← hq_symm0]; exact hcont_symm.tendsto.comp hlim_z
        exact h1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => (hflow_all s hs).symm)
      have h2 := hlim_s.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
      exact h2.congr fun t => by dsimp; congr 1; ring
    -- Every `Φ t x` (`t ≥ 0`) stays in `K_x ⊆ W`:
    have hstay_all : ∀ t ≥ (0 : ℝ), a_lo ≤ F (Φ t x) ∧ F (Φ t x) ≤ b_hi ∧ Φ t x ∈ W := fun t ht => by
      have hge : a_lo ≤ F (Φ t x) := hx_lo.le.trans (by simpa [hΦ0] using hmono x ht)
      have hle : F (Φ t x) ≤ F q := by
        by_contra hgt; push Not at hgt
        have hopen : IsOpen {z : M | F z < F (Φ t x)} := isOpen_lt hF.continuous continuous_const
        obtain ⟨t', ht'_lt, ht'_ge⟩ :=
          ((mapClusterPt_iff_frequently.mp hclust _ (hopen.mem_nhds hgt)).and_eventually
            (eventually_ge_atTop t)).exists
        exact not_lt.mpr (hmono x ht'_ge) ht'_lt
      have hrad : |r_sm (Φ t x) - r_sm x| ≤ R := by
        simpa [hΦ0] using w2_nonnegative_smul_flow_spread_5d η_c (fun z => (hηc_Icc z).1) hY_smul
          r_sm R hR_nn hX_spread Φ hΦ0 hΦadd hΦcurv x 0 t ht
      exact ⟨hge, hle.trans hFq_le, hKW ⟨hge, hle.trans hFq_le, by linarith [(abs_le.mp hrad).2]⟩⟩
    let I_dom : Set ℝ := (fun t => Φ t x) ⁻¹' W
    have hcont : Continuous (fun t => Φ t x) :=
      hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
    have hcurv_X : X.IsIntegralCurve (fun t => Φ t x) I_dom := by
      refine ⟨hcont.continuousOn, fun t ht e he hsrc => ?_⟩
      have hd := (hΦcurv x).2 t (Set.mem_univ t) e he hsrc
      have hcv : chartVec e X.toFun (e (Φ t x)) = chartVec e Y.toFun (e (Φ t x)) := by
        unfold chartVec; rw [e.left_inv hsrc, hY_eq _ ht]
      rwa [hcv]
    exact ⟨q, hq_crit, hFx_lt_Fq, hFq_hi, hqr,
      hq_crit, fun t => Φ t x, I_dom, hW_open.preimage hcont, fun t ht => (hstay_all t ht).2.2,
      hcurv_X, hΦ0 x, hlim_q, fun t ht => ⟨(hstay_all t ht).1, (hstay_all t ht).2.1⟩⟩

/-- **Connecting a point on `S_asc(q)` to a critical limit `q'` gives `W2SwarmCritToCrit F X a_lo b_hi q q'`**. -/
lemma w2_swarm_escape_critToCrit_of_Sasc_hit
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M} (hX_nn : ∀ z, 0 ≤ X.lieDeriv F z)
    {a_lo b_hi : ℝ} {q q' : M}
    (hq_crit : IsCriticalPt 5 F q) (hq_lo : a_lo ≤ F q)
    {φ : OpenPartialHomeomorph M Euc5} {r_m : ℝ}
    (hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hq_src : q ∈ φ.source) (hq_0 : φ q = 0)
    (hrm_pos : 0 < r_m) (hcb : Metric.closedBall (0 : Euc5) r_m ⊆ φ.target)
    (hφ_F : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, F (φ.symm z) = F q + morseQuad 3 5 z)
    (hφ_X : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, chartVec φ X.toFun z = morseGrad2 3 z)
    {η : ℝ} (hη_pos : 0 < η) (hη_sm : 2 * η < (r_m / 2) ^ 2)
    {u : Euc2} (hu : u ∈ Metric.sphere (0 : Euc2) (Real.sqrt η))
    (hhit : W2SwarmHitsCrit F X a_lo b_hi (φ.symm (w2EmbedAsc3 u)) q') :
    W2SwarmCritToCrit F X a_lo b_hi q q' := by
  obtain ⟨hq'_crit, γ_pos, I_pos, hIpos_open, hIpos_sub, hγpos_curv, hγpos_0, hγpos_lim, hγpos_bd⟩ := hhit
  let z₀ : Euc5 := w2EmbedAsc3 u
  have hz₀_u : w2MorseNegSq 3 z₀ = 0 := by rw [w2MorseNegSq_3]; simp [z₀, w2EmbedAsc3]
  have hz₀_v : w2MorsePosSq 3 z₀ = η := by
    rw [w2MorsePosSq_3]; simp only [z₀, w2EmbedAsc3, mkEuc5_three, mkEuc5_four]
    rw [← norm_sq_euc2, show ‖u‖ = Real.sqrt η by simpa [Metric.mem_sphere, dist_zero_right] using hu,
      Real.sq_sqrt hη_pos.le]
  have hz₀_ball : z₀ ∈ Metric.ball (0 : Euc5) r_m := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖z₀‖ ^ 2 < r_m ^ 2 := by rw [w2NormSq_eq_neg_add_pos 3, hz₀_u, hz₀_v, zero_add]; nlinarith [hη_sm, hrm_pos]
    nlinarith [norm_nonneg z₀, hrm_pos]
  have hFz₀ : F (φ.symm z₀) = F q + η := by
    rw [hφ_F z₀ (Metric.ball_subset_closedBall hz₀_ball), w2MorseQuad_eq_pos_sub_neg, hz₀_v, hz₀_u]; ring
  have hq_ne : q ≠ q' := by
    rintro rfl
    have hmono : MonotoneOn (fun t => F (γ_pos t)) (Set.Ici (0 : ℝ)) := fun t₁ ht₁ t₂ ht₂ h12 =>
      isPosCollinearCurve_monotoneOn
        (isPosCollinearCurve_of_isIntegralCurve
          (hγpos_curv.1.mono fun s hs => hIpos_sub (ht₁.trans hs.1))
          ⟨hγpos_curv.1.mono fun s hs => hIpos_sub (ht₁.trans hs.1.le),
           fun s hs => hγpos_curv.2 s (hIpos_sub (ht₁.trans hs.1.le))⟩)
        hF hX_nn ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
    have hge : ∀ᶠ t in atTop, F q + η ≤ F (γ_pos t) :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by
        have h1 : F (γ_pos 0) ≤ F (γ_pos t) := hmono Set.self_mem_Ici ht ht
        rwa [hγpos_0, hFz₀] at h1
    have hle := ge_of_tendsto ((hF.continuous.tendsto q).comp hγpos_lim) hge
    linarith
  -- Glue negative ray `t ↦ φ.symm (w2SwarmMorseFlow 3 t z₀)` (`t ≤ 0`) with `γ_pos` (`t ≥ 0`)!
  have hfl_cont : Continuous (fun t => w2SwarmMorseFlow 3 t z₀) :=
    continuous_iff_continuousAt.mpr fun t => (w2SwarmMorseFlow_hasDerivAt 3 t z₀).continuousAt
  let I_neg : Set ℝ := (fun t => w2SwarmMorseFlow 3 t z₀) ⁻¹' Metric.ball (0 : Euc5) r_m
  have hIneg_open : IsOpen I_neg := Metric.isOpen_ball.preimage hfl_cont
  have hIneg_sub : Set.Iic (0 : ℝ) ⊆ I_neg := fun t ht => by
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    have hu0 : w2MorseNegSq 3 (w2SwarmMorseFlow 3 t z₀) = 0 := by rw [w2MorseNegSq_flow, hz₀_u, zero_mul]
    have hv_le : w2MorsePosSq 3 (w2SwarmMorseFlow 3 t z₀) ≤ η := by
      rw [w2MorsePosSq_flow, hz₀_v]
      exact mul_le_of_le_one_right hη_pos.le (Real.exp_le_one_iff.mpr (by linarith [show t ≤ 0 from ht]))
    have hsq : ‖w2SwarmMorseFlow 3 t z₀‖ ^ 2 < r_m ^ 2 := by
      rw [w2NormSq_eq_neg_add_pos 3, hu0, zero_add]; nlinarith [hη_sm, hrm_pos]
    nlinarith [norm_nonneg (w2SwarmMorseFlow 3 t z₀), hrm_pos]
  have hneg_curv := w2_swarm_escape_morseFlow_isIntegralCurve_5d hφ_ma hcb hφ_X hIneg_open fun t ht => ht
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hIneg_open.inter hIpos_open) 0
    ⟨hIneg_sub Set.self_mem_Iic, hIpos_sub Set.self_mem_Ici⟩
  have hIoo_sub : Set.Ioo (-δ) δ ⊆ I_neg ∩ I_pos := fun t ht =>
    hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
  have hag : ∀ t ∈ Set.Ioo (-δ) δ, φ.symm (w2SwarmMorseFlow 3 t z₀) = γ_pos t := fun t ht =>
    X.integralCurve_unique_of_Ioo ⟨by linarith, hδ_pos⟩
      ⟨hneg_curv.1.mono (hIoo_sub.trans Set.inter_subset_left), fun s hs => hneg_curv.2 s (hIoo_sub hs).1⟩
      ⟨hγpos_curv.1.mono (hIoo_sub.trans Set.inter_subset_right), fun s hs => hγpos_curv.2 s (hIoo_sub hs).2⟩
      (by rw [w2SwarmMorseFlow_zero, hγpos_0]) t ht
  let γ : ℝ → M := fun t => if t ≤ 0 then φ.symm (w2SwarmMorseFlow 3 t z₀) else γ_pos t
  have hγ_ev_neg : ∀ t < δ, γ =ᶠ[𝓝 t] fun s => φ.symm (w2SwarmMorseFlow 3 s z₀) := fun t ht => by
    by_cases hlt : t < 0
    · exact Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs => ite_eq_left (le_of_lt hs)
    · have ht_mem : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [hδ_pos], ht⟩
      exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun s hs => by
        dsimp only [γ]; by_cases hle : s ≤ 0
        · exact ite_eq_left hle
        · rw [ite_eq_right hle, hag s hs]
  have hγ_ev_pos : ∀ t > -δ, γ =ᶠ[𝓝 t] γ_pos := fun t ht => by
    by_cases hgt : 0 < t
    · exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs => ite_eq_right (not_le.mpr hs)
    · have ht_mem : t ∈ Set.Ioo (-δ) δ := ⟨ht, by linarith [hδ_pos]⟩
      exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun s hs => by
        dsimp only [γ]; by_cases hle : s ≤ 0
        · rw [ite_eq_left hle, hag s hs]
        · exact ite_eq_right hle
  have hγ_curv : X.IsIntegralCurve γ Set.univ := by
    refine ⟨fun t _ => ?_, fun t _ e he hsrc => ?_⟩
    · by_cases hlt : t < δ
      · have ht_I : t ∈ I_neg := by
          rcases le_or_gt t 0 with h | h
          · exact hIneg_sub h
          · exact (hIoo_sub ⟨by linarith [hδ_pos], hlt⟩).1
        exact ((hneg_curv.1.continuousAt (hIneg_open.mem_nhds ht_I)).congr (hγ_ev_neg t hlt).symm).continuousWithinAt
      · have hgt : -δ < t := by linarith [hδ_pos]
        exact ((hγpos_curv.1.continuousAt (hIpos_open.mem_nhds (hIpos_sub (show (0 : ℝ) ≤ t by linarith [hδ_pos])))).congr
          (hγ_ev_pos t hgt).symm).continuousWithinAt
    · by_cases hlt : t < δ
      · have ht_I : t ∈ I_neg := by
          rcases le_or_gt t 0 with h | h
          · exact hIneg_sub h
          · exact (hIoo_sub ⟨by linarith [hδ_pos], hlt⟩).1
        have hev := hγ_ev_neg t hlt
        rw [hev.eq_of_nhds] at hsrc ⊢
        exact (hneg_curv.2 t ht_I e he hsrc).congr_of_eventuallyEq (hev.mono fun s hs => congrArg e hs)
      · have hgt : -δ < t := by linarith [hδ_pos]
        have hev := hγ_ev_pos t hgt
        rw [hev.eq_of_nhds] at hsrc ⊢
        exact (hγpos_curv.2 t (hIpos_sub (show (0 : ℝ) ≤ t by linarith [hδ_pos])) e he hsrc).congr_of_eventuallyEq
          (hev.mono fun s hs => congrArg e hs)
  have hlim_bot : Tendsto γ atBot (𝓝 q) := by
    have hlim_z : Tendsto (fun t => w2SwarmMorseFlow 3 t z₀) atBot (𝓝 (0 : Euc5)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [Filter.eventually_atBot]
      refine ⟨min 0 (-(Real.log (η / (ε / 2) ^ 2) / 4 + 1)), fun t ht => ?_⟩
      rw [dist_zero_right]
      have hu0 : w2MorseNegSq 3 (w2SwarmMorseFlow 3 t z₀) = 0 := by rw [w2MorseNegSq_flow, hz₀_u, zero_mul]
      have ht_lt : t < -(Real.log (η / (ε / 2) ^ 2) / 4) := lt_of_le_of_lt (ht.trans (min_le_right _ _)) (by linarith)
      have h1 : η / (ε / 2) ^ 2 < Real.exp (-4 * t) := by
        rw [← Real.exp_log (div_pos hη_pos (by positivity))]
        exact Real.exp_lt_exp.mpr (by linarith)
      have h2 : η * Real.exp (4 * t) < (ε / 2) ^ 2 := by
        have : Real.exp (4 * t) = (Real.exp (-4 * t))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
        rw [this, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
        have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (ε / 2) ^ 2)).mp h1
        linarith
      have hnsq : ‖w2SwarmMorseFlow 3 t z₀‖ ^ 2 < ε ^ 2 := by
        rw [w2NormSq_eq_neg_add_pos 3, hu0, zero_add, w2MorsePosSq_flow, hz₀_v]; nlinarith
      nlinarith [norm_nonneg (w2SwarmMorseFlow 3 t z₀)]
    have hcont_symm : ContinuousAt φ.symm 0 :=
      φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hcb (Metric.mem_closedBall_self hrm_pos.le)))
    have h1 : Tendsto (fun t => φ.symm (w2SwarmMorseFlow 3 t z₀)) atBot (𝓝 q) := by
      rw [← show φ.symm 0 = q by rw [← hq_0, φ.left_inv hq_src]]
      exact hcont_symm.tendsto.comp hlim_z
    exact h1.congr' ((eventually_le_atBot (0 : ℝ)).mono fun t ht => (ite_eq_left ht).symm)
  have hlim_top : Tendsto γ atTop (𝓝 q') :=
    hγpos_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (ite_eq_right (not_le.mpr ht)).symm)
  refine ⟨hq_crit, hq'_crit, hq_ne, γ, hγ_curv, hlim_bot, hlim_top, fun t => ?_⟩
  by_cases hle : t ≤ 0
  · dsimp only [γ]; rw [ite_eq_left hle]
    rw [hφ_F _ (Metric.ball_subset_closedBall (hIneg_sub hle)), w2MorseQuad_eq_pos_sub_neg,
      w2MorseNegSq_flow, hz₀_u, zero_mul, sub_zero, w2MorsePosSq_flow, hz₀_v]
    have h1 : 0 ≤ η * Real.exp (4 * t) := by positivity
    have h2 : η * Real.exp (4 * t) ≤ η := mul_le_of_le_one_right hη_pos.le (Real.exp_le_one_iff.mpr (by linarith))
    have h3 : F q + η ≤ b_hi := by have := (hγpos_bd 0 le_rfl).2; rwa [hγpos_0, hFz₀] at this
    exact ⟨by linarith, by linarith⟩
  · dsimp only [γ]; rw [ite_eq_right hle]
    exact hγpos_bd t (le_of_lt (not_le.mp hle))

set_option maxHeartbeats 1200000 in
/-- **Open Safe Tube Lemma (`w2_swarm_escape_open_safe_tube_5d`)**:
Suppose no index-3 critical point in `(a_w, b_w)` has a saddle-to-saddle connection to any point of
`S_cleared`. Then for EVERY regular point `x` with `a_lo < F x < b_hi` avoiding `S_cleared`
(`∀ q' ∈ S_cleared, ¬ W2SwarmHitsCrit F X a_lo b_hi x q'`), there exists an OPEN neighborhood `V`
of `x` such that EVERY `z ∈ V` avoids `S_cleared`! -/
theorem w2_swarm_escape_open_safe_tube_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (hr_cont : Continuous r_sm)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ z, 0 ≤ X.lieDeriv F z)
    (hX_pos : ∀ z, 0 < X.lieDeriv F z ↔ ¬ IsCriticalPt 5 F z)
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {a_lo a_w b_w b_hi : ℝ} (ha_lo : a_lo < a_w) (hb_hi : b_w < b_hi)
    (hK_cpt : ∀ s : ℝ, IsCompact {z : M | a_lo ≤ F z ∧ F z ≤ b_hi ∧ r_sm z ≤ s})
    (hcrit_in : ∀ q : M, a_lo ≤ F q → F q ≤ b_hi → IsCriticalPt 5 F q →
      a_w < F q ∧ F q < b_w ∧ W2SwarmEscapeGerm5D F X q 3)
    {S_cleared : Set M}
    (hno_conn : ∀ q q' : M, IsCriticalPt 5 F q → a_w < F q → F q < b_w → q' ∈ S_cleared →
      ¬ W2SwarmCritToCrit F X a_lo b_hi q q')
    {x : M} (hx_reg : ¬ IsCriticalPt 5 F x) (hx_lo : a_lo < F x) (hx_hi : F x < b_hi)
    (hx_avoid : ∀ q' ∈ S_cleared, ¬ W2SwarmHitsCrit F X a_lo b_hi x q') :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ z ∈ V, ∀ q' ∈ S_cleared, ¬ W2SwarmHitsCrit F X a_lo b_hi z q' := by
  classical
  -- Fix `s_max := r_sm x + R + 1` and run strong induction on the finite number of critical points
  -- above `F y` inside `K_max := {a_lo ≤ F ≤ b_hi ∧ r_sm ≤ s_max}` for trajectories staying in `K_max`!
  let s_max : ℝ := r_sm x + R + 1
  let K_max : Set M := {z : M | a_lo ≤ F z ∧ F z ≤ b_hi ∧ r_sm z ≤ s_max}
  let HitsIn : M → M → Prop := fun z q' =>
    IsCriticalPt 5 F q' ∧
    ∃ (γ : ℝ → M) (I_dom : Set ℝ),
      IsOpen I_dom ∧ Set.Ici (0 : ℝ) ⊆ I_dom ∧
      X.IsIntegralCurve γ I_dom ∧ γ 0 = z ∧ Tendsto γ atTop (𝓝 q') ∧
      ∀ t ≥ (0 : ℝ), a_lo ≤ F (γ t) ∧ F (γ t) ≤ b_hi ∧ r_sm (γ t) ≤ s_max
  have hHitsIn_imp : ∀ z q', HitsIn z q' → W2SwarmHitsCrit F X a_lo b_hi z q' := fun _ _ h =>
    ⟨h.1, let ⟨γ, I, hI, hs, hc, h0, hl, hb⟩ := h.2; ⟨γ, I, hI, hs, hc, h0, hl, fun t ht => ⟨(hb t ht).1, (hb t ht).2.1⟩⟩⟩
  have hHitsIn_of_rad : ∀ z q', r_sm z + R ≤ s_max → W2SwarmHitsCrit F X a_lo b_hi z q' → HitsIn z q' := by
    intro z q' hz ⟨hqc, γ, I, hI, hsub, hcurv, h0, hlim, hbd⟩
    refine ⟨hqc, γ, I, hI, hsub, hcurv, h0, hlim, fun t ht => ⟨(hbd t ht).1, (hbd t ht).2, ?_⟩⟩
    have hcol : IsPosCollinearCurve X γ 0 t :=
      isPosCollinearCurve_of_isIntegralCurve
        (hcurv.1.mono fun s hs => hsub hs.1)
        ⟨hcurv.1.mono fun s hs => hsub hs.1.le, fun s hs => hcurv.2 s (hsub hs.1.le)⟩
    have hsp := hX_spread 0 t ht γ hcol
    rw [h0] at hsp
    linarith [(abs_le.mp hsp).2]
  have hHitsIn_seg : ∀ {T : ℝ} {γ : ℝ → M} {I_dom : Set ℝ},
      0 ≤ T → IsOpen I_dom → Set.Icc (0 : ℝ) T ⊆ I_dom → X.IsIntegralCurve γ I_dom →
      ∀ q', HitsIn (γ 0) q' → HitsIn (γ T) q' := by
    intro T γ I_dom hT hI hsub hcurv q' ⟨hqc, α, Iα, hIα, hαsub, hαcurv, hα0, hαlim, hαbd⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hI.inter hIα) 0
      ⟨hsub ⟨le_rfl, hT⟩, hαsub Set.self_mem_Ici⟩
    obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp (hI.inter hIα) T
      ⟨hsub ⟨hT, le_rfl⟩, hαsub hT⟩
    let I_oo : Set ℝ := Set.Ioo (-δ) (T + δ')
    have hIoo_sub : I_oo ⊆ I_dom ∩ Iα := fun s hs => by
      rcases lt_or_ge s 0 with h1 | h1
      · exact hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]; linarith [hs.1])
      · rcases le_or_gt s T with h2 | h2
        · exact ⟨hsub ⟨h1, h2⟩, hαsub h1⟩
        · exact hδ'_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]; linarith [hs.2])
    have hαT : α T = γ T :=
      X.integralCurve_unique_of_Ioo ⟨by linarith, by linarith⟩
        ⟨hαcurv.1.mono (hIoo_sub.trans Set.inter_subset_right), fun s hs => hαcurv.2 s (hIoo_sub hs).2⟩
        ⟨hcurv.1.mono (hIoo_sub.trans Set.inter_subset_left), fun s hs => hcurv.2 s (hIoo_sub hs).1⟩
        hα0 T ⟨by linarith, by linarith⟩
    let β : ℝ → M := fun t => α (t + T)
    let Iβ : Set ℝ := (fun t => t + T) ⁻¹' Iα
    have hβcurv : X.IsIntegralCurve β Iβ := by
      refine ⟨hαcurv.1.comp (continuous_id.add continuous_const).continuousOn (fun _ ht => ht),
        fun t ht e he hsrc => ?_⟩
      have hlin : HasDerivAt (fun τ : ℝ => τ + T) 1 t := by simpa using (hasDerivAt_id' t).add_const T
      have hd := (hαcurv.2 (t + T) ht e he hsrc).scomp t hlin
      rw [one_smul] at hd
      exact hd
    exact ⟨hqc, β, Iβ, hIα.preimage (continuous_id.add continuous_const),
      fun t ht => hαsub (show (0 : ℝ) ≤ t + T by linarith [show (0 : ℝ) ≤ t from ht, hT]), hβcurv,
      by dsimp [β]; rw [zero_add, hαT],
      hαlim.comp (tendsto_atTop_add_const_right atTop T tendsto_id),
      fun t ht => hαbd (t + T) (by linarith [show (0 : ℝ) ≤ t from ht, hT])⟩
  have hmain : ∀ (n : ℕ) (y : M),
      ¬ IsCriticalPt 5 F y → a_lo < F y → F y < b_hi →
      (∀ q' ∈ S_cleared, ¬ W2SwarmHitsCrit F X a_lo b_hi y q') →
      (∀ (C_fin : Finset M), (∀ q ∈ C_fin, IsCriticalPt 5 F q ∧ F y < F q ∧ F q ≤ b_hi ∧ r_sm q ≤ s_max) →
        C_fin.card ≤ n) →
      ∃ V : Set M, IsOpen V ∧ y ∈ V ∧
        ∀ z ∈ V, ∀ q' ∈ S_cleared, ¬ HitsIn z q' := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hy_reg hy_lo hy_hi hy_avoid hcard
      rcases w2_swarm_escape_dichotomy_intrinsic_5d hF hX_nn hX_pos hR_nn hX_spread ha_lo hb_hi
          hK_cpt hcrit_in hy_reg hy_lo hy_hi with
        hreach | ⟨q₁, hq₁_crit, hFy_q₁, hq₁_hi, hq₁_rad, hhit_q₁⟩
      · -- Case 1: `y` reaches `b_hi` cleanly! Openness of regular hitting gives open `V ∋ y`!
        let K_y : Set M := {z : M | a_lo ≤ F z ∧ F z ≤ b_hi ∧ r_sm z ≤ r_sm y + R + 1}
        have hKy_cpt : IsCompact K_y := hK_cpt (r_sm y + R + 1)
        obtain ⟨Y, W, _, Φ, hW_open, hKW, _, _, _, hY_eq, _, ⟨η_c, _, hηc_Icc, hY_smul⟩,
          hΦ0, hΦadd, hΦsm, hΦcurv⟩ :=
          exists_w2_compact_cutoff_flow_5d X hKy_cpt isOpen_univ (Set.subset_univ K_y)
        have hY_nn : ∀ z, 0 ≤ Y.lieDeriv F z := fun z => by
          unfold SmoothVectorField.lieDeriv; rw [hY_smul z, map_smul, smul_eq_mul]
          exact mul_nonneg (hηc_Icc z).1 (hX_nn z)
        have hmono : ∀ z, Monotone (fun t => F (Φ t z)) := fun z =>
          monotone_of_deriv_nonneg
            (fun t => ((hΦcurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
            (fun t => by rw [((hΦcurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hY_nn _)
        obtain ⟨hG_open, τ, _, hτ_hit, _, _⟩ :=
          w2_swarm_regular_hit_time_smooth_5d Y Φ hΦ0 hΦadd hΦsm hΦcurv F hF hmono b_hi
        let G : Set M := {z : M | ∃ t : ℝ, F (Φ t z) = b_hi ∧ 0 < Y.lieDeriv F (Φ t z)}
        obtain ⟨T, γ, I_dom, hT, hI_open, hsub, hcurv, hγ0, hγT, hmem⟩ := hreach
        have hγ_W : ∀ t ∈ Set.Icc (0 : ℝ) T, γ t ∈ W := fun t ht => by
          have hcol := isPosCollinearCurve_of_isIntegralCurve
            (hcurv.1.mono fun s hs => hsub ⟨hs.1, hs.2.trans ht.2⟩)
            ⟨hcurv.1.mono fun s hs => hsub ⟨hs.1.le, hs.2.le.trans ht.2⟩,
             fun s hs => hcurv.2 s (hsub ⟨hs.1.le, hs.2.le.trans ht.2⟩)⟩
          have hsp := hX_spread 0 t ht.1 γ hcol
          rw [hγ0] at hsp
          exact hKW ⟨(hmem t ht).1, (hmem t ht).2.1, by linarith [(abs_le.mp hsp).2]⟩
        have hΦT : Φ T y = γ T := by
          have h := w2_flow_agrees_on_segment_5d hW_open hY_eq Φ hΦ0 hΦcurv hI_open hcurv
            (by rw [Set.uIcc_of_le hT]; exact hsub)
            (by rw [Set.uIcc_of_le hT]; exact hγ_W) T Set.right_mem_uIcc
          rwa [hγ0] at h
        have hyG : y ∈ G := by
          refine ⟨T, by rw [hΦT]; exact hγT, ?_⟩
          rw [hΦT]; unfold SmoothVectorField.lieDeriv; rw [hY_eq _ (hγ_W T ⟨hT, le_rfl⟩)]
          exact (hX_pos _).mpr (hmem T ⟨hT, le_rfl⟩).2.2
        let V : Set M := G ∩ {z : M | a_lo < F z ∧ F z < b_hi ∧ r_sm z < r_sm y + 1}
        have hV_open : IsOpen V := hG_open.inter
          ((isOpen_lt continuous_const hF.continuous).inter
            ((isOpen_lt hF.continuous continuous_const).inter (isOpen_lt hr_cont continuous_const)))
        refine ⟨V, hV_open, ⟨hyG, hy_lo, hy_hi, by linarith⟩, fun z hz q' _ hhit_z => ?_⟩
        have hτz_nn : 0 ≤ τ z := by
          by_contra hlt; push Not at hlt
          have h1 : F (Φ (τ z) z) ≤ F (Φ 0 z) := hmono z hlt.le
          rw [hΦ0, (hτ_hit z hz.1).1] at h1; linarith [hz.2.2.1]
        have hstay_z : ∀ t ∈ Set.Icc (0 : ℝ) (τ z), a_lo ≤ F (Φ t z) ∧ F (Φ t z) ≤ b_hi ∧ Φ t z ∈ W := fun t ht => by
          have h1 : a_lo ≤ F (Φ t z) := hz.2.1.le.trans (by simpa [hΦ0] using hmono z ht.1)
          have h2 : F (Φ t z) ≤ b_hi := by rw [← (hτ_hit z hz.1).1]; exact hmono z ht.2
          have hrad : |r_sm (Φ t z) - r_sm z| ≤ R := by
            simpa [hΦ0] using w2_nonnegative_smul_flow_spread_5d η_c (fun w => (hηc_Icc w).1) hY_smul
              r_sm R hR_nn hX_spread Φ hΦ0 hΦadd hΦcurv z 0 t ht.1
          exact ⟨h1, h2, hKW ⟨h1, h2, by linarith [(abs_le.mp hrad).2, hz.2.2.2]⟩⟩
        have hFq'_lt : F q' < b_hi := by
          obtain ⟨hq'_c, γ_z, _, _, _, _, _, hlim_z, hbd_z⟩ := hhit_z
          have hbd_q' : a_lo ≤ F q' ∧ F q' ≤ b_hi :=
            ⟨ge_of_tendsto ((hF.continuous.tendsto q').comp hlim_z) ((eventually_ge_atTop 0).mono fun t ht => (hbd_z t ht).1),
             le_of_tendsto ((hF.continuous.tendsto q').comp hlim_z) ((eventually_ge_atTop 0).mono fun t ht => (hbd_z t ht).2.1)⟩
          exact (hcrit_in q' hbd_q'.1 hbd_q'.2 hq'_c).2.1.trans hb_hi
        have hreach_z : W2SwarmReachesLevel F X a_lo b_hi z := by
          let Iz := (fun t => Φ t z) ⁻¹' W
          have hcz : Continuous (fun t => Φ t z) := hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
          have hcurv_z : X.IsIntegralCurve (fun t => Φ t z) Iz := by
            refine ⟨hcz.continuousOn, fun t ht e he hsrc => ?_⟩
            have hd := (hΦcurv z).2 t (Set.mem_univ t) e he hsrc
            have hcv : chartVec e X.toFun (e (Φ t z)) = chartVec e Y.toFun (e (Φ t z)) := by
              unfold chartVec; rw [e.left_inv hsrc, hY_eq _ ht]
            rwa [hcv]
          have hne : F (Φ (τ z) z) ≠ F z := by rw [(hτ_hit z hz.1).1]; exact hz.2.2.1.ne'
          have hreg_z := w2_swarm_escape_regular_along_segment_5d hF hΦ0 hΦadd hΦcurv
            (U_big := W ∩ {w | a_lo ≤ F w ∧ F w ≤ b_hi})
            (fun w hw => hY_eq w hw.1)
            (fun w hw hwc => ⟨3, (hcrit_in w hw.2.1 hw.2.2 hwc).2.2⟩)
            hτz_nn hne
            (fun t ht => ⟨(hstay_z t ht).2.2, (hstay_z t ht).1, (hstay_z t ht).2.1⟩)
          exact ⟨τ z, fun t => Φ t z, Iz, hτz_nn, hW_open.preimage hcz,
            fun t ht => (hstay_z t ht).2.2, hcurv_z, hΦ0 z, (hτ_hit z hz.1).1,
            fun t ht => ⟨(hstay_z t ht).1, (hstay_z t ht).2.1, hreg_z t ht⟩⟩
        exact w2_swarm_escape_not_hitsCrit_of_reaches hF hX_nn hFq'_lt hreach_z (hHitsIn_imp z q' hhit_z)
      · -- Case 2: `y` hits a critical point `q₁ ∉ S_cleared` with `F y < F q₁ < b_w`!
        have hq₁_not : q₁ ∉ S_cleared := fun hmem => hy_avoid q₁ hmem hhit_q₁
        by_cases hq₁_out : s_max < r_sm q₁
        · -- Subcase 2a: `r_sm q₁ > s_max`, so a finite segment of `y`'s trajectory enters `{r_sm > s_max}`!
          obtain ⟨_, γ, Iγ, hIγ, hγsub, hγcurv, hγ0, hγlim, hγbd⟩ := hhit_q₁
          obtain ⟨T, hT_gt, hT_nn⟩ := ((hγlim.eventually ((isOpen_lt continuous_const hr_cont).mem_nhds hq₁_out)).and
            (eventually_ge_atTop (0 : ℝ))).exists
          let K_y : Set M := {z : M | a_lo ≤ F z ∧ F z ≤ b_hi ∧ r_sm z ≤ r_sm y + R + 1}
          obtain ⟨Y, W, _, Φ, hW_open, hKW, _, _, _, hY_eq, _, _, hΦ0, _, hΦsm, hΦcurv⟩ :=
            exists_w2_compact_cutoff_flow_5d X (hK_cpt (r_sm y + R + 1)) isOpen_univ (Set.subset_univ K_y)
          have hγ_W : ∀ t ∈ Set.Icc (0 : ℝ) T, γ t ∈ W := fun t ht => by
            have hcol : IsPosCollinearCurve X γ 0 t := isPosCollinearCurve_of_isIntegralCurve
              (hγcurv.1.mono fun s hs => hγsub hs.1)
              ⟨hγcurv.1.mono fun s hs => hγsub hs.1.le, fun s hs => hγcurv.2 s (hγsub hs.1.le)⟩
            have hsp := hX_spread 0 t ht.1 γ hcol; rw [hγ0] at hsp
            exact hKW ⟨(hγbd t ht.1).1, (hγbd t ht.1).2, by linarith [(abs_le.mp hsp).2]⟩
          have hΦ_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, Φ t y = γ t := fun t ht => by
            have h := w2_flow_agrees_on_segment_5d hW_open hY_eq Φ hΦ0 hΦcurv hIγ hγcurv
              (by rw [Set.uIcc_of_le hT_nn]; exact fun s hs => hγsub hs.1)
              (by rw [Set.uIcc_of_le hT_nn]; exact hγ_W) t (by rw [Set.uIcc_of_le hT_nn]; exact ht)
            rwa [hγ0] at h
          -- Compactness of `[0, T]` gives open `V ∋ y` with `Φ ([0, T] × V) ⊆ W` and `s_max < r_sm (Φ T z)`!
          have htube : Set.Icc (0 : ℝ) T ×ˢ {y} ⊆ (Function.uncurry Φ) ⁻¹' W := by
            rintro ⟨t, z⟩ ⟨ht, hz⟩; rw [Set.mem_singleton_iff] at hz; dsimp only at hz
            show Φ t z ∈ W; rw [hz, hΦ_eq t ht]; exact hγ_W t ht
          obtain ⟨U₁, V₁, _, hV₁_open, hIcc_U₁, hyV₁, htube_sub⟩ :=
            generalized_tube_lemma isCompact_Icc isCompact_singleton (hW_open.preimage hΦsm.continuous) htube
          let V : Set M := V₁ ∩ (fun z => Φ T z) ⁻¹' {w : M | s_max < r_sm w}
          have hV_open : IsOpen V := hV₁_open.inter
            ((isOpen_lt continuous_const hr_cont).preimage (hΦsm.continuous.comp (continuous_const.prodMk continuous_id)))
          have hyV : y ∈ V := ⟨hyV₁ rfl, by show s_max < r_sm (Φ T y); rw [hΦ_eq T ⟨hT_nn, le_rfl⟩]; exact hT_gt⟩
          refine ⟨V, hV_open, hyV, fun z hz q' _ hhit_z => ?_⟩
          obtain ⟨_, α, Iα, hIα, hαsub, hαcurv, hα0, _, hαbd⟩ := hhit_z
          have hΦz_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, Φ t z = α t := fun t ht => by
            -- Wait: `Φ t z` agrees with `α t` if `α t ∈ W` — instead check `t ↦ Φ t z` IS an `X`-integral curve!
            have hcurv_Φz : X.IsIntegralCurve (fun s => Φ s z) ((fun s => Φ s z) ⁻¹' W) := by
              refine ⟨(hΦsm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn,
                fun s hs e he hsrc => ?_⟩
              have hd := (hΦcurv z).2 s (Set.mem_univ s) e he hsrc
              have hcv : chartVec e X.toFun (e (Φ s z)) = chartVec e Y.toFun (e (Φ s z)) := by
                unfold chartVec; rw [e.left_inv hsrc, hY_eq _ hs]
              rwa [hcv]
            have hI_Φ_open : IsOpen ((fun s => Φ s z) ⁻¹' W) :=
              hW_open.preimage (hΦsm.continuous.comp (continuous_id.prodMk continuous_const))
            have hI_Φ_sub : Set.Icc (0 : ℝ) T ⊆ (fun s => Φ s z) ⁻¹' W :=
              fun s hs => htube_sub (show (s, z) ∈ U₁ ×ˢ V₁ from ⟨hIcc_U₁ hs, hz.1⟩)
            obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hI_Φ_open.inter hIα) 0
              ⟨hI_Φ_sub ⟨le_rfl, hT_nn⟩, hαsub Set.self_mem_Ici⟩
            obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp (hI_Φ_open.inter hIα) T
              ⟨hI_Φ_sub ⟨hT_nn, le_rfl⟩, hαsub hT_nn⟩
            let I_oo : Set ℝ := Set.Ioo (-δ) (T + δ')
            have hIoo_sub : I_oo ⊆ ((fun s => Φ s z) ⁻¹' W) ∩ Iα := fun s hs => by
              rcases lt_or_ge s 0 with h1 | h1
              · exact hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]; linarith [hs.1])
              · rcases le_or_gt s T with h2 | h2
                · exact ⟨hI_Φ_sub ⟨h1, h2⟩, hαsub h1⟩
                · exact hδ'_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]; linarith [hs.2])
            exact X.integralCurve_unique_of_Ioo ⟨by linarith, by linarith⟩
              ⟨hcurv_Φz.1.mono (hIoo_sub.trans Set.inter_subset_left), fun s hs => hcurv_Φz.2 s (hIoo_sub hs).1⟩
              ⟨hαcurv.1.mono (hIoo_sub.trans Set.inter_subset_right), fun s hs => hαcurv.2 s (hIoo_sub hs).2⟩
              ((hΦ0 z).trans hα0.symm) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hbad : s_max < r_sm (α T) := by rw [← hΦz_eq T ⟨hT_nn, le_rfl⟩]; exact hz.2
          exact not_le.mpr hbad (hαbd T hT_nn).2.2
        · -- Subcase 2b: `r_sm q₁ ≤ s_max`, so `q₁ ∈ K_max` and every point of `S_asc(q₁)` strictly lowers `n`!
          push Not at hq₁_out
          obtain ⟨hq₁_lo, _, φ, r_m, hφ_ma, hq₁_src, hq₁_0, hrm_pos, hcb, hφ_F, hφ_X⟩ :=
            hcrit_in q₁ (hy_lo.le.trans hFy_q₁.le) (hq₁_hi.le.trans hb_hi.le) hq₁_crit
          let η : ℝ := min (min ((F q₁ - F y) / 2) ((b_hi - F q₁) / 2)) ((r_m / 2) ^ 2 / 8)
          have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by linarith [hq₁_hi, hb_hi])) (by positivity)
          have hη_lo : F y < F q₁ - η := by have : η ≤ (F q₁ - F y) / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
          have hη_hi : F q₁ + η < b_hi := by have : η ≤ (b_hi - F q₁) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
          have hη_sm : 4 * η < (r_m / 2) ^ 2 := by have : η ≤ (r_m / 2) ^ 2 / 8 := min_le_right _ _; linarith
          -- For every `u ∈ sphere 0 √η`, apply `ih` (with `n - 1 < n`) to `w = φ.symm (w2EmbedAsc3 u)`!
          have hn_pos : 0 < n := by
            have h1 := hcard {q₁} (by simp [hq₁_crit, hFy_q₁, hq₁_hi.le.trans hb_hi.le, hq₁_out])
            rw [Finset.card_singleton] at h1; omega
          have hSasc_open : ∀ u ∈ Metric.sphere (0 : Euc2) (Real.sqrt η),
              ∃ U_u : Set M, IsOpen U_u ∧ φ.symm (w2EmbedAsc3 u) ∈ U_u ∧
                ∀ z ∈ U_u, ∀ q' ∈ S_cleared, ¬ HitsIn z q' := by
            intro u hu
            let w := φ.symm (w2EmbedAsc3 u)
            have hw_ball : w2EmbedAsc3 u ∈ Metric.ball (0 : Euc5) (r_m / 2) := by
              rw [Metric.mem_ball, dist_zero_right, norm_w2EmbedAsc3,
                show ‖u‖ = Real.sqrt η by simpa [Metric.mem_sphere, dist_zero_right] using hu]
              nlinarith [Real.sq_sqrt hη_pos.le, hη_sm, Real.sqrt_nonneg η, hrm_pos]
            have hw_F : F w = F q₁ + η := by
              rw [hφ_F _ (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw_ball)),
                w2MorseQuad_eq_pos_sub_neg, w2MorseNegSq_3, w2MorsePosSq_3]
              simp only [w2EmbedAsc3, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
              rw [← norm_sq_euc2, show ‖u‖ = Real.sqrt η by simpa [Metric.mem_sphere, dist_zero_right] using hu,
                Real.sq_sqrt hη_pos.le]; ring
            have hw_reg : ¬ IsCriticalPt 5 F w := fun hc => by
              have heq := w2_swarm_escape_crit_unique_in_ball_5d hF hX_pos hφ_ma hq₁_src hq₁_0 hrm_pos hcb hφ_F hφ_X
                (Metric.ball_subset_ball (by linarith) hw_ball) hc
              have hFeq := congrArg F heq; rw [hw_F] at hFeq; linarith
            have hw_avoid : ∀ q' ∈ S_cleared, ¬ W2SwarmHitsCrit F X a_lo b_hi w q' := fun q' hq' hhit =>
              hno_conn q₁ q' hq₁_crit hq₁_lo hq₁_hi hq'
                (w2_swarm_escape_critToCrit_of_Sasc_hit hF hX_nn hq₁_crit (hy_lo.le.trans hFy_q₁.le)
                  hφ_ma hq₁_src hq₁_0 hrm_pos hcb hφ_F hφ_X hη_pos (by linarith) hu hhit)
            refine ih (n - 1) (by omega) w hw_reg (by linarith [hy_lo, hFy_q₁, hη_pos])
              (by rw [hw_F]; exact hη_hi) hw_avoid fun C_fin hC => ?_
            have hq₁_not_C : q₁ ∉ C_fin := fun hmem => by linarith [(hC q₁ hmem).2.1, hw_F, hη_pos]
            have h1 := hcard (insert q₁ C_fin) fun q hq => by
              rcases Finset.mem_insert.mp hq with rfl | hqC
              · exact ⟨hq₁_crit, hFy_q₁, hq₁_hi.le.trans hb_hi.le, hq₁_out⟩
              · have hc := hC q hqC
                exact ⟨hc.1, by linarith [hc.2.1, hw_F, hFy_q₁, hη_pos], hc.2.2.1, hc.2.2.2⟩
            rw [Finset.card_insert_of_notMem hq₁_not_C] at h1
            omega
          let U₁ : Set M := ⋃ (u : Euc2) (hu : u ∈ Metric.sphere (0 : Euc2) (Real.sqrt η)),
            (hSasc_open u hu).choose
          have hU₁_open : IsOpen U₁ := isOpen_iUnion fun u => isOpen_iUnion fun hu => (hSasc_open u hu).choose_spec.1
          have hU₁_avoid : ∀ z ∈ U₁, ∀ q' ∈ S_cleared, ¬ HitsIn z q' := fun z hz q' hq' => by
            simp only [U₁, Set.mem_iUnion] at hz
            rcases hz with ⟨u, hu, hzu⟩
            exact (hSasc_open u hu).choose_spec.2.2 z hzu q' hq'
          -- Find uniform `δ_euc > 0` around `w2EmbedAsc3 '' sphere 0 √η` inside `φ.target ∩ φ.symm ⁻¹' U₁`:
          let S_euc : Set Euc5 := w2EmbedAsc3 '' Metric.sphere (0 : Euc2) (Real.sqrt η)
          have hSeuc_cpt : IsCompact S_euc := (isCompact_sphere 0 (Real.sqrt η)).image contDiff_w2EmbedAsc3.continuous
          let W_euc : Set Euc5 := Metric.ball (0 : Euc5) (r_m / 2) ∩ φ.symm ⁻¹' U₁
          have hWeuc_open : IsOpen W_euc :=
            (φ.continuousOn_symm.mono (Metric.ball_subset_closedBall.trans
              ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb))).isOpen_inter_preimage
              Metric.isOpen_ball hU₁_open
          have hSeuc_sub : S_euc ⊆ W_euc := by
            rintro _ ⟨u, hu, rfl⟩
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_ball, dist_zero_right, norm_w2EmbedAsc3,
                show ‖u‖ = Real.sqrt η by simpa [Metric.mem_sphere, dist_zero_right] using hu]
              nlinarith [Real.sq_sqrt hη_pos.le, hη_sm, Real.sqrt_nonneg η, hrm_pos]
            · simp only [Set.mem_preimage, U₁, Set.mem_iUnion]
              exact ⟨u, hu, (hSasc_open u hu).choose_spec.2.1⟩
          -- Metric thickening radius `δ_euc > 0` for compact `S_euc ⊆ W_euc`:
          have hthick : ∃ δ_euc > 0, ∀ z : Euc5, (∃ u ∈ Metric.sphere (0 : Euc2) (Real.sqrt η),
              ‖z - w2EmbedAsc3 u‖ ≤ δ_euc) → z ∈ W_euc := by
            have hball_u : ∀ z ∈ S_euc, ∃ r > 0, Metric.ball z r ⊆ W_euc := fun z hz =>
              Metric.isOpen_iff.mp hWeuc_open z (hSeuc_sub hz)
            obtain ⟨t, ht_cov⟩ := hSeuc_cpt.elim_finite_subcover
              (fun z : S_euc => Metric.ball z.1 ((hball_u z.1 z.2).choose / 2))
              (fun _ => Metric.isOpen_ball)
              (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hball_u z hz).choose_spec.1)⟩)
            have ht_ne : t.Nonempty := by
              by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
              let u0 : Euc2 := mkEuc2 (Real.sqrt η) 0
              have hu0 : u0 ∈ Metric.sphere (0 : Euc2) (Real.sqrt η) := by
                rw [Metric.mem_sphere, dist_zero_right]
                have hsq : ‖u0‖ ^ 2 = (Real.sqrt η) ^ 2 := by rw [norm_sq_euc2]; simp [u0, mkEuc2_zero, mkEuc2_one]
                nlinarith [norm_nonneg u0, Real.sqrt_nonneg η]
              have hmem := ht_cov ⟨u0, hu0, rfl⟩
              simp [hmt] at hmem
            let δ_raw := t.inf' ht_ne fun z => (hball_u z.1 z.2).choose / 2
            have hδraw_pos : 0 < δ_raw := (Finset.lt_inf'_iff ht_ne).mpr fun z _ =>
              half_pos (hball_u z.1 z.2).choose_spec.1
            refine ⟨δ_raw / 2, half_pos hδraw_pos, fun z ⟨u, hu, hdist⟩ => ?_⟩
            obtain ⟨p, hpt, hp_ball⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨u, hu, rfl⟩)
            have hle : δ_raw ≤ (hball_u p.1 p.2).choose / 2 := Finset.inf'_le _ hpt
            have htri : dist z p.1 < (hball_u p.1 p.2).choose := by
              have h1 : dist z (w2EmbedAsc3 u) ≤ δ_raw / 2 := by rwa [dist_eq_norm]
              have h2 : dist (w2EmbedAsc3 u) p.1 < (hball_u p.1 p.2).choose / 2 := Metric.mem_ball.mp hp_ball
              linarith [dist_triangle z (w2EmbedAsc3 u) p.1]
            exact (hball_u p.1 p.2).choose_spec.2 htri
          obtain ⟨δ_euc, hδeuc_pos, hδeuc_sub⟩ := hthick
          let ρ : ℝ := min (η / 12) (δ_euc * Real.sqrt η / 4)
          have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
          have hρ_small : 10 * ρ < η := by have : ρ ≤ η / 12 := min_le_left _ _; linarith
          have hρ_δ : 3 * ρ / Real.sqrt η ≤ δ_euc := by
            have h1 : ρ ≤ δ_euc * Real.sqrt η / 4 := min_le_right _ _
            rw [div_le_iff₀ (Real.sqrt_pos.mpr hη_pos)]
            linarith
          -- Build a cutoff flow `(Y, Φ)` covering `y`'s trajectory to `q₁` AND `φ.symm '' closedBall 0 r_m`!
          let K_big : Set M := {z : M | a_lo ≤ F z ∧ F z ≤ b_hi ∧ r_sm z ≤ r_sm y + R + 1} ∪
            φ.symm '' Metric.closedBall (0 : Euc5) (r_m / 2)
          have hKbig_cpt : IsCompact K_big := (hK_cpt (r_sm y + R + 1)).union
            ((isCompact_closedBall (0 : Euc5) (r_m / 2)).image_of_continuousOn
              (φ.continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb)))
          obtain ⟨Y, W, _, Φ, hW_open, hKW, _, _, _, hY_eq, _, ⟨η_c, _, hηc_Icc, hY_smul⟩,
            hΦ0, hΦadd, hΦsm, hΦcurv⟩ :=
            exists_w2_compact_cutoff_flow_5d X hKbig_cpt isOpen_univ (Set.subset_univ K_big)
          have hY_nn : ∀ z, 0 ≤ Y.lieDeriv F z := fun z => by
            unfold SmoothVectorField.lieDeriv; rw [hY_smul z, map_smul, smul_eq_mul]
            exact mul_nonneg (hηc_Icc z).1 (hX_nn z)
          have hmono : ∀ z, Monotone (fun t => F (Φ t z)) := fun z =>
            monotone_of_deriv_nonneg
              (fun t => ((hΦcurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
              (fun t => by rw [((hΦcurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hY_nn _)
          -- Since `y` hits `q₁`, `Φ t y → q₁`, so by `morse_crit_approach_5d` (with `η / 4`),
          -- `Φ T₀ y = φ.symm z_hit` at `F = F q₁ - η / 4` with `w2BypassWCoord z_hit = 0`!
          have hΦy_lim : Tendsto (fun t => Φ t y) atTop (𝓝 q₁) := by
            obtain ⟨_, γ, Iγ, hIγ, hγsub, hγcurv, hγ0, hγlim, hγbd⟩ := hhit_q₁
            have hag : ∀ t ≥ (0 : ℝ), Φ t y = γ t := fun t ht => by
              have hγW : ∀ s ∈ Set.Icc (0 : ℝ) t, γ s ∈ W := fun s hs => by
                have hcol : IsPosCollinearCurve X γ 0 s := isPosCollinearCurve_of_isIntegralCurve
                  (hγcurv.1.mono fun r hr => hγsub hr.1)
                  ⟨hγcurv.1.mono fun r hr => hγsub hr.1.le, fun r hr => hγcurv.2 r (hγsub hr.1.le)⟩
                have hsp := hX_spread 0 s hs.1 γ hcol; rw [hγ0] at hsp
                exact hKW (Or.inl ⟨(hγbd s hs.1).1, (hγbd s hs.1).2, by linarith [(abs_le.mp hsp).2]⟩)
              have h := w2_flow_agrees_on_segment_5d hW_open hY_eq Φ hΦ0 hΦcurv hIγ hγcurv
                (by rw [Set.uIcc_of_le ht]; exact fun s hs => hγsub hs.1)
                (by rw [Set.uIcc_of_le ht]; exact hγW) t Set.right_mem_uIcc
              rwa [hγ0] at h
            exact hγlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hag t ht).symm)
          obtain ⟨T₀, z_hit, hT₀_pos, hzhit_cb, hΦT₀, hzhit_v, hzhit_u, hFT₀⟩ :=
            w2_swarm_escape_morse_crit_approach_5d hF hΦ0 hΦadd hΦsm hΦcurv hmono hW_open hY_eq
              hφ_ma hq₁_src hq₁_0 (by positivity : (0 : ℝ) < r_m / 2)
              ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb)
              (fun w hw => hKW (Or.inr hw))
              (fun z hz => hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz))
              (fun z hz => hφ_X z (Metric.closedBall_subset_closedBall (by linarith) hz))
              (by positivity : (0 : ℝ) < η / 4) (by linarith [hη_sm]) (by linarith [hη_lo])
              hΦy_lim.mapClusterPt
          -- Open regular hit set `G` at `F q₁ - η / 4`:
          obtain ⟨hG_open, τ, hτ_sm, hτ_hit, _, _⟩ :=
            w2_swarm_regular_hit_time_smooth_5d Y Φ hΦ0 hΦadd hΦsm hΦcurv F hF hmono (F q₁ - η / 4)
          let G : Set M := {z : M | ∃ t : ℝ, F (Φ t z) = F q₁ - η / 4 ∧ 0 < Y.lieDeriv F (Φ t z)}
          have hzhit_ball : z_hit ∈ Metric.ball (0 : Euc5) (r_m / 2) := by
            rw [Metric.mem_ball, dist_zero_right]
            have hsq : ‖z_hit‖ ^ 2 < (r_m / 2) ^ 2 := by
              rw [w2NormSq_eq_neg_add_pos 3, hzhit_u, hzhit_v, add_zero]; linarith [hη_sm, hη_pos]
            nlinarith [norm_nonneg z_hit, hrm_pos]
          have hzhit_W : Φ T₀ y ∈ W := hKW (Or.inr ⟨z_hit, Metric.ball_subset_closedBall hzhit_ball, hΦT₀.symm⟩)
          have hzhit_lie : 0 < Y.lieDeriv F (Φ T₀ y) := by
            have hYX_lie : Y.lieDeriv F (Φ T₀ y) = X.lieDeriv F (Φ T₀ y) := by
              unfold SmoothVectorField.lieDeriv; rw [hY_eq _ hzhit_W]
            rw [hYX_lie, hΦT₀,
              w2_swarm_escape_germ_lieDeriv_eq_5d hF hφ_ma hrm_pos hcb hφ_F hφ_X
                (Metric.ball_subset_ball (by linarith) hzhit_ball)]
            have hnsq : 0 < ‖z_hit‖ ^ 2 := by rw [w2NormSq_eq_neg_add_pos 3, hzhit_u, hzhit_v]; linarith
            linarith
          have hyG : y ∈ G := ⟨T₀, hFT₀, hzhit_lie⟩
          let hit_map : M → M := fun z => Φ (τ z) z
          have hhit_cont : ContinuousOn hit_map G :=
            (hΦsm.comp_contMDiffOn (hτ_sm.prodMk contMDiffOn_id)).continuousOn
          let SliceOpen : Set M :=
            φ.source ∩ φ ⁻¹' (Metric.ball (0 : Euc5) (r_m / 2) ∩ {z : Euc5 | ‖w2BypassWCoord z‖ ^ 2 < (3 * ρ / 2) ^ 2})
          have hSlice_open : IsOpen SliceOpen := by
            have h1 : IsOpen {z : Euc5 | ‖w2BypassWCoord z‖ ^ 2 < (3 * ρ / 2) ^ 2} := by
              have hEq : (fun z => ‖w2BypassWCoord z‖ ^ 2) = fun z => w2MorseNegSq 3 z * w2MorsePosSq 3 z :=
                funext norm_sq_w2BypassWCoord
              exact isOpen_lt (by rw [hEq]; exact contDiff_w2MorseNegSq_3.continuous.mul contDiff_w2MorsePosSq_3.continuous)
                continuous_const
            exact φ.continuousOn.isOpen_inter_preimage φ.open_source (Metric.isOpen_ball.inter h1)
          have hy_slice : hit_map y ∈ SliceOpen := by
            have hτy : τ y = T₀ := by
              have h1 : F (Φ (τ y) y) = F q₁ - η / 4 := (hτ_hit y hyG).1
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hmono_y := hmono y hlt.le
                have hpos_d : 0 < Y.lieDeriv F (Φ (τ y) y) := (hτ_hit y hyG).2
                have hd := (hΦcurv y).hasDerivAt_comp isOpen_univ hF (Set.mem_univ (τ y))
                have hslope := hd.tendsto_slope_zero_right
                obtain ⟨s, hs_gt, hs_pos⟩ :=
                  ((hslope.eventually (Ioi_mem_nhds (half_lt_self hpos_d))).and
                    (Ioo_mem_nhdsGT (sub_pos.mpr hlt))).exists
                have hs_le : τ y + s ≤ T₀ := by linarith [hs_pos.2]
                have h1' : F (Φ (τ y + s) y) ≤ F (Φ T₀ y) := hmono y hs_le
                have h2' : 0 < (F (Φ (τ y + s) y) - F (Φ (τ y) y)) / s := by
                  simpa [smul_eq_mul, inv_mul_eq_div] using lt_trans (half_pos hpos_d) hs_gt
                have h3' : 0 < F (Φ (τ y + s) y) - F (Φ (τ y) y) :=
                  (div_pos_iff_of_pos_right hs_pos.1).mp h2'
                linarith
              · have hd := (hΦcurv y).hasDerivAt_comp isOpen_univ hF (Set.mem_univ T₀)
                have hslope := hd.tendsto_slope_zero_right
                obtain ⟨s, hs_gt, hs_pos⟩ :=
                  ((hslope.eventually (Ioi_mem_nhds (half_lt_self hzhit_lie))).and
                    (Ioo_mem_nhdsGT (sub_pos.mpr hgt))).exists
                have h1' : F (Φ (T₀ + s) y) ≤ F (Φ (τ y) y) := hmono y (by linarith [hs_pos.2])
                have h2' : 0 < (F (Φ (T₀ + s) y) - F (Φ T₀ y)) / s := by
                  simpa [smul_eq_mul, inv_mul_eq_div] using lt_trans (half_pos hzhit_lie) hs_gt
                have h3' : 0 < F (Φ (T₀ + s) y) - F (Φ T₀ y) :=
                  (div_pos_iff_of_pos_right hs_pos.1).mp h2'
                linarith
            change Φ (τ y) y ∈ SliceOpen
            rw [hτy, hΦT₀]
            have htgt : z_hit ∈ φ.target := hcb (Metric.closedBall_subset_closedBall (by linarith)
              (Metric.ball_subset_closedBall hzhit_ball))
            refine ⟨φ.map_target htgt, ?_, ?_⟩
            · rwa [φ.right_inv htgt]
            · change ‖w2BypassWCoord (φ (φ.symm z_hit))‖ ^ 2 < _
              rw [φ.right_inv htgt, norm_sq_w2BypassWCoord, hzhit_v, mul_zero]; positivity
          let V : Set M := (G ∩ hit_map ⁻¹' SliceOpen) ∩
            {z : M | a_lo < F z ∧ F z < F q₁ - η / 4 ∧ r_sm z < r_sm y + 1}
          have hV_open : IsOpen V := (hhit_cont.isOpen_inter_preimage hG_open hSlice_open).inter
            ((isOpen_lt continuous_const hF.continuous).inter
              ((isOpen_lt hF.continuous continuous_const).inter (isOpen_lt hr_cont continuous_const)))
          have hyV : y ∈ V := ⟨⟨hyG, hy_slice⟩, hy_lo, by linarith [hη_lo, hη_pos], by linarith⟩
          refine ⟨V, hV_open, hyV, fun z hz q' hq' hhit_z => ?_⟩
          -- `z ∈ V` flows cleanly to `φ.symm z_out ∈ SliceOpen` at height `F q₁ - η / 4`!
          have hτz_nn : 0 ≤ τ z := by
            by_contra hlt; push Not at hlt
            have h1 : F (Φ (τ z) z) ≤ F (Φ 0 z) := hmono z hlt.le
            rw [hΦ0, (hτ_hit z hz.1.1).1] at h1; linarith [hz.2.2.1]
          have hstay_z : ∀ t ∈ Set.Icc (0 : ℝ) (τ z), Φ t z ∈ W := fun t ht => by
            have h1 : a_lo ≤ F (Φ t z) := hz.2.1.le.trans (by simpa [hΦ0] using hmono z ht.1)
            have h2 : F (Φ t z) ≤ b_hi := by
              have hle_t : F (Φ t z) ≤ F (Φ (τ z) z) := hmono z ht.2
              rw [(hτ_hit z hz.1.1).1] at hle_t; linarith [hq₁_hi, hb_hi, hη_pos]
            have hrad : |r_sm (Φ t z) - r_sm z| ≤ R := by
              simpa [hΦ0] using w2_nonnegative_smul_flow_spread_5d η_c (fun w => (hηc_Icc w).1) hY_smul
                r_sm R hR_nn hX_spread Φ hΦ0 hΦadd hΦcurv z 0 t ht.1
            exact hKW (Or.inl ⟨h1, h2, by linarith [(abs_le.mp hrad).2, hz.2.2.2]⟩)
          have hcz : Continuous (fun t => Φ t z) := hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
          have hcurv_z : X.IsIntegralCurve (fun t => Φ t z) ((fun t => Φ t z) ⁻¹' W) := by
            refine ⟨hcz.continuousOn, fun t ht e he hsrc => ?_⟩
            have hd := (hΦcurv z).2 t (Set.mem_univ t) e he hsrc
            have hcv : chartVec e X.toFun (e (Φ t z)) = chartVec e Y.toFun (e (Φ t z)) := by
              unfold chartVec; rw [e.left_inv hsrc, hY_eq _ ht]
            rwa [hcv]
          -- By `hHitsIn_seg`, `HitsIn (hit_map z) q'`!
          have hhit_out : HitsIn (hit_map z) q' := by
            have h := hHitsIn_seg hτz_nn (hW_open.preimage hcz) hstay_z hcurv_z q' (by rwa [hΦ0])
            exact h
          let z_out : Euc5 := φ (hit_map z)
          have hzout_symm : φ.symm z_out = hit_map z := φ.left_inv hz.1.2.1
          have hzout_ball : z_out ∈ Metric.ball (0 : Euc5) (r_m / 2) := hz.1.2.2.1
          have hzout_mq : morseQuad 3 5 z_out = -(η / 4) := by
            have h1 := hφ_F z_out (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hzout_ball))
            rw [hzout_symm, (hτ_hit z hz.1.1).1] at h1; linarith
          have hzout_w : ‖w2BypassWCoord z_out‖ ≤ 3 * ρ / 2 := by
            have hlt : ‖w2BypassWCoord z_out‖ ^ 2 < (3 * ρ / 2) ^ 2 := hz.1.2.2.2
            nlinarith [norm_nonneg (w2BypassWCoord z_out), hρ_pos]
          by_cases hw0 : w2BypassWCoord z_out = 0
          · -- `w2BypassWCoord z_out = 0` ⇒ `z_out` flows directly along `w2SwarmMorseFlow 3` to `q₁`!
            have hv0 : w2MorsePosSq 3 z_out = 0 := by
              have hprod : w2MorseNegSq 3 z_out * w2MorsePosSq 3 z_out = 0 := by
                rw [← norm_sq_w2BypassWCoord, hw0, norm_zero, zero_pow two_ne_zero]
              have hu_pos : 0 < w2MorseNegSq 3 z_out := by
                rw [w2MorseQuad_eq_pos_sub_neg] at hzout_mq; linarith [w2MorsePosSq_nonneg 3 z_out]
              exact (mul_eq_zero.mp hprod).resolve_left hu_pos.ne'
            have hu_eq : w2MorseNegSq 3 z_out = η / 4 := by
              rw [w2MorseQuad_eq_pos_sub_neg, hv0] at hzout_mq; linarith
            have hfl_c : Continuous (fun t => w2SwarmMorseFlow 3 t z_out) :=
              continuous_iff_continuousAt.mpr fun t => (w2SwarmMorseFlow_hasDerivAt 3 t z_out).continuousAt
            let Im := (fun t => w2SwarmMorseFlow 3 t z_out) ⁻¹' Metric.ball (0 : Euc5) r_m
            have hIm_sub : Set.Ici (0 : ℝ) ⊆ Im := fun t ht => by
              rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
              have hv_t : w2MorsePosSq 3 (w2SwarmMorseFlow 3 t z_out) = 0 := by rw [w2MorsePosSq_flow, hv0, zero_mul]
              have hu_t : w2MorseNegSq 3 (w2SwarmMorseFlow 3 t z_out) ≤ η / 4 := by
                rw [w2MorseNegSq_flow, hu_eq]
                exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ t from ht]))
              have hsq : ‖w2SwarmMorseFlow 3 t z_out‖ ^ 2 < r_m ^ 2 := by
                rw [w2NormSq_eq_neg_add_pos 3, hv_t, add_zero]; nlinarith [hη_sm, hrm_pos]
              nlinarith [norm_nonneg (w2SwarmMorseFlow 3 t z_out), hrm_pos]
            have hm_curv := w2_swarm_escape_morseFlow_isIntegralCurve_5d hφ_ma hcb hφ_X
              (Metric.isOpen_ball.preimage hfl_c) fun t ht => ht
            have hm_lim : Tendsto (fun t => φ.symm (w2SwarmMorseFlow 3 t z_out)) atTop (𝓝 q₁) := by
              have hlim_z : Tendsto (fun t => w2SwarmMorseFlow 3 t z_out) atTop (𝓝 (0 : Euc5)) := by
                rw [Metric.tendsto_atTop]; intro ε hε
                refine ⟨max 0 (Real.log ((η / 4) / (ε / 2) ^ 2) / 4 + 1), fun t ht => ?_⟩
                rw [dist_zero_right]
                have hv_t : w2MorsePosSq 3 (w2SwarmMorseFlow 3 t z_out) = 0 := by rw [w2MorsePosSq_flow, hv0, zero_mul]
                have ht_gt : Real.log ((η / 4) / (ε / 2) ^ 2) / 4 < t := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans ht)
                have h1 : (η / 4) / (ε / 2) ^ 2 < Real.exp (4 * t) := by
                  rw [← Real.exp_log (div_pos (by positivity) (by positivity))]
                  exact Real.exp_lt_exp.mpr (by linarith)
                have h2 : (η / 4) * Real.exp (-4 * t) < (ε / 2) ^ 2 := by
                  rw [show -4 * t = -(4 * t) by ring, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
                  have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (ε / 2) ^ 2)).mp h1
                  linarith
                have hnsq : ‖w2SwarmMorseFlow 3 t z_out‖ ^ 2 < ε ^ 2 := by
                  rw [w2NormSq_eq_neg_add_pos 3, hv_t, add_zero, w2MorseNegSq_flow, hu_eq]; nlinarith
                nlinarith [norm_nonneg (w2SwarmMorseFlow 3 t z_out)]
              have hc0 : ContinuousAt φ.symm 0 :=
                φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hcb (Metric.mem_closedBall_self hrm_pos.le)))
              rw [← show φ.symm 0 = q₁ by rw [← hq₁_0, φ.left_inv hq₁_src]]
              exact hc0.tendsto.comp hlim_z
            have hhit_q₁_out : W2SwarmHitsCrit F X a_lo b_hi (hit_map z) q₁ :=
              ⟨hq₁_crit, fun t => φ.symm (w2SwarmMorseFlow 3 t z_out), Im, Metric.isOpen_ball.preimage hfl_c,
                hIm_sub, hm_curv, by dsimp only; rw [w2SwarmMorseFlow_zero, hzout_symm], hm_lim, fun t ht => by
                  rw [hφ_F _ (Metric.ball_subset_closedBall (hIm_sub ht)), w2MorseQuad_eq_pos_sub_neg,
                    w2MorsePosSq_flow, hv0, zero_mul, zero_sub, w2MorseNegSq_flow, hu_eq]
                  have h1 : 0 ≤ (η / 4) * Real.exp (-4 * t) := by positivity
                  have h2 : (η / 4) * Real.exp (-4 * t) ≤ η / 4 :=
                    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ t from ht]))
                  exact ⟨by linarith [hy_lo, hη_lo], by linarith [hq₁_hi, hb_hi]⟩⟩
            have hEq := w2_swarm_escape_hitsCrit_unique hhit_q₁_out (hHitsIn_imp _ _ hhit_out)
            exact hq₁_not (hEq ▸ hq')
          · -- `w2BypassWCoord z_out ≠ 0` ⇒ exits near `S_asc(q₁)` inside `U₁`, contradicting `hU₁_avoid`!
            obtain ⟨T₁, z_top, u_asc, hT₁_pos, hztop_eq, hstay_m, _, huasc_sph, hdist_top⟩ :=
              w2_swarm_escape_morse3_exit_near_Sasc_5d hrm_pos hη_pos hη_sm hρ_pos hρ_small
                (by linarith : η / 8 ≤ η / 4) le_rfl hzout_mq hw0 hzout_w
            have hfl_c : Continuous (fun t => w2SwarmMorseFlow 3 t z_out) :=
              continuous_iff_continuousAt.mpr fun t => (w2SwarmMorseFlow_hasDerivAt 3 t z_out).continuousAt
            let Im := (fun t => w2SwarmMorseFlow 3 t z_out) ⁻¹' Metric.ball (0 : Euc5) r_m
            have hIm_sub : Set.Icc (0 : ℝ) T₁ ⊆ Im := fun t ht =>
              Metric.ball_subset_ball (by linarith) (hstay_m t ht).1
            have hm_curv := w2_swarm_escape_morseFlow_isIntegralCurve_5d hφ_ma hcb hφ_X
              (Metric.isOpen_ball.preimage hfl_c) fun t ht => ht
            have hhit_top : HitsIn (φ.symm z_top) q' := by
              have h := hHitsIn_seg hT₁_pos.le (Metric.isOpen_ball.preimage hfl_c) hIm_sub hm_curv q'
                (by rwa [w2SwarmMorseFlow_zero, hzout_symm])
              rwa [← hztop_eq] at h
            have htop_U₁ : φ.symm z_top ∈ U₁ :=
              (hδeuc_sub z_top ⟨u_asc, huasc_sph, hdist_top.trans hρ_δ⟩).2
            exact hU₁_avoid (φ.symm z_top) htop_U₁ q' hq' hhit_top
  -- Invoke `hmain` with `n := card {q ∈ K_max | IsCriticalPt 5 F q}`:
  have hfin := w2_swarm_escape_crit_finite_in_compact_5d hF hX_pos (hK_cpt s_max)
    fun z hz hzc => ⟨3, (hcrit_in z hz.1 hz.2.1 hzc).2.2⟩
  obtain ⟨V₀, hV₀_open, hxV₀, hV₀_avoid⟩ := hmain hfin.toFinset.card x hx_reg hx_lo hx_hi hx_avoid
    fun C_fin hC => Finset.card_le_card fun q hq => by
      rw [Set.Finite.mem_toFinset]
      have hc := hC q hq
      exact ⟨⟨hx_lo.le.trans hc.2.1.le, hc.2.2.1, hc.2.2.2⟩, hc.1⟩
  let V : Set M := V₀ ∩ {z : M | r_sm z < r_sm x + 1}
  refine ⟨V, hV₀_open.inter (isOpen_lt hr_cont continuous_const), ⟨hxV₀, by change r_sm x < r_sm x + 1; linarith⟩,
    fun z hz q' hq' hhit_z => hV₀_avoid z hz.1 q' hq'
      (hHitsIn_of_rad z q' (by have hz' : r_sm z < r_sm x + 1 := hz.2; dsimp [s_max]; linarith) hhit_z)⟩

end OpenSafeTube

end Poincare4DModern.Outer
