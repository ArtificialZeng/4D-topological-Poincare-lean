import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality
import Submission.P4D.Poincare4DModern.DiffTop.TubularAndMorse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global `C^∞` Orthonormal Normal Framing & Immersed Tubular Neighborhoods of 2-Discs in `ℝ⁴`
(Hirsch *Differential Topology* Ch. 4; Freedman–Quinn §1.2; BKKPR Chapter 11)

This module proves **UNCONDITIONALLY** that EVERY smooth `C^∞` immersion `g : U ⊆ Euc 2 → Euc 4`
defined on an open neighborhood `U` of the closed unit 2-disc `Metric.closedBall (0 : Euc 2) 1`
admits a **GLOBAL `C^∞` ORTHONORMAL NORMAL 2-FRAME** `(ν₀, ν₁ : Euc 2 → Euc 4)` and a genuine
**`C^∞` IMMERSED FRAMED TUBULAR NEIGHBORHOOD** `E(x, y) = g x + δ • (y 0 • ν₀ x + y 1 • ν₁ x)`:

1. **Part 1 — Smooth Tangent Orthonormalization & Normal Orthogonal Projection**:
   - Explicitly applies `C^∞` Gram–Schmidt to `(∂₀ g x, ∂₁ g x)` on `U`, constructing smooth
     orthonormal tangent vectors `t₀ x, t₁ x` and the smooth normal projection
     `normalProj g x v := v - ⟪t₀ x, v⟫ • t₀ x - ⟪t₁ x, v⟫ • t₁ x`.
   - Proves exact orthogonality, idempotence, non-expansiveness (`‖P x v‖ ≤ ‖v‖`), and explicit
     Lipschitz perturbation bound `‖P x v - P y v‖ ≤ 2 * (‖t₀ x - t₀ y‖ + ‖t₁ x - t₁ y‖) * ‖v‖`.

2. **Part 2 — Discrete Kato Parallel Transport Step (Projection + Gram–Schmidt)**:
   - Proves that whenever `(v₀, v₁)` is an orthonormal basis of `Im(P_old)` and
     `‖P_new vᵢ - vᵢ‖ < 1 / 4`, the explicit projection + Gram–Schmidt map
     `katoStep P_new (v₀, v₁)` NEVER divides by zero (`‖a₀‖ > 3 / 4`, `‖b₁‖ > √17 / 12 > 0`),
     is `C^∞` in `x`, and yields an **exact orthonormal pair** in `Im(P_new)`!

3. **Part 3 — Global `C^∞` Orthonormal Normal 2-Frame & Framed Immersed Tubular Neighborhood
   (`exists_smooth_normal_frame_2_4` & `exists_smooth_framed_immersion_tubular_2_4`)**:
   - Picks an initial orthonormal basis `(w₀, w₁)` of `(Tg(0))⊥` (`finrank = 4 - 2 = 2`),
   - Iterates `katoStep` along `N` radial steps `t_j = j / N` (`j = 0, ..., N`) from `0` to `x`
     on a compact ball `Metric.closedBall 0 R ⊆ U` (`1 < R`),
   - Produces a global `C^∞` orthonormal normal 2-frame `(ν₀, ν₁)` on `Metric.ball 0 R ⊇ ClosedD2`
     such that `(u, v) ↦ Dg(x) u + v 0 • ν₀ x + v 1 • ν₁ x` is **BIJECTIVE** at EVERY point
     `x ∈ Metric.closedBall 0 1`, hence `E(x, y) = g x + δ • (y 0 • ν₀ x + y 1 • ν₁ x)` is a
     **`C^∞` 4D IMMERSION (`Bijective (fderiv ℝ E p)`) ON ALL OF `ClosedD2 × ClosedD2`** for
     sufficiently small `δ > 0`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Function Filter
open scoped RealInnerProductSpace BigOperators ContDiff

/-! ## Part 1 — Smooth Tangent Orthonormalization & Normal Orthogonal Projection -/

section SmoothTangentAndNormalProj

private def nf_e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private def nf_e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private def nf_d0 (g : Euc 2 → Euc 4) (x : Euc 2) : Euc 4 := fderiv ℝ g x nf_e0
private def nf_d1 (g : Euc 2 → Euc 4) (x : Euc 2) : Euc 4 := fderiv ℝ g x nf_e1

private lemma nf_euc2_decomp (h : Euc 2) : h = (h 0) • nf_e0 + (h 1) • nf_e1 := by
  ext i; fin_cases i <;> simp [nf_e0, nf_e1, EuclideanSpace.single]

private lemma contDiffOn_normalize {k n : ℕ} {U : Set (Euc k)} {v : Euc k → Euc n}
    (hv : ContDiffOn ℝ ∞ v U) (hne : ∀ x ∈ U, v x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => ‖v x‖⁻¹ • v x) U := by
  have hnorm : ContDiffOn ℝ ∞ (fun x => ‖v x‖) U := fun x hx =>
    (contDiffAt_norm ℝ (hne x hx)).comp_contDiffWithinAt x (hv x hx)
  exact (hnorm.inv (fun x hx => norm_ne_zero_iff.mpr (hne x hx))).smul hv

/-- First smooth unit tangent vector `t₀ g x := ‖∂₀ g x‖⁻¹ • ∂₀ g x`. -/
def smoothTan0 (g : Euc 2 → Euc 4) (x : Euc 2) : Euc 4 :=
  ‖nf_d0 g x‖⁻¹ • nf_d0 g x

/-- Orthogonalized second tangent vector `w₁ g x := ∂₁ g x - ⟪t₀ g x, ∂₁ g x⟫ • t₀ g x`. -/
def smoothTanW1 (g : Euc 2 → Euc 4) (x : Euc 2) : Euc 4 :=
  nf_d1 g x - ⟪smoothTan0 g x, nf_d1 g x⟫ • smoothTan0 g x

/-- Second smooth unit tangent vector `t₁ g x := ‖w₁ g x‖⁻¹ • w₁ g x`. -/
def smoothTan1 (g : Euc 2 → Euc 4) (x : Euc 2) : Euc 4 :=
  ‖smoothTanW1 g x‖⁻¹ • smoothTanW1 g x

/-- Smooth normal orthogonal projection `P g x v := v - ⟪t₀, v⟫ • t₀ - ⟪t₁, v⟫ • t₁`. -/
def smoothNormalProj (g : Euc 2 → Euc 4) (x : Euc 2) (v : Euc 4) : Euc 4 :=
  v - ⟪smoothTan0 g x, v⟫ • smoothTan0 g x - ⟪smoothTan1 g x, v⟫ • smoothTan1 g x

private lemma nf_d0_ne_zero {g : Euc 2 → Euc 4} {x : Euc 2}
    (himm : Function.Injective (fderiv ℝ g x)) : nf_d0 g x ≠ 0 := by
  intro h0
  have he : nf_e0 = 0 := (injective_iff_map_eq_zero _).mp himm nf_e0 h0
  have h1 : nf_e0 0 = 0 := congrArg (fun u : Euc 2 => u 0) he
  simp [nf_e0, EuclideanSpace.single] at h1

private lemma smoothTanW1_ne_zero {g : Euc 2 → Euc 4} {x : Euc 2}
    (himm : Function.Injective (fderiv ℝ g x)) : smoothTanW1 g x ≠ 0 := by
  intro h0
  have hcomb : fderiv ℝ g x (nf_e1 - (⟪smoothTan0 g x, nf_d1 g x⟫ * ‖nf_d0 g x‖⁻¹) • nf_e0) = 0 := by
    rw [map_sub, map_smul]
    change nf_d1 g x - (⟪smoothTan0 g x, nf_d1 g x⟫ * ‖nf_d0 g x‖⁻¹) • nf_d0 g x = 0
    rw [mul_smul]
    exact h0
  have he : nf_e1 - (⟪smoothTan0 g x, nf_d1 g x⟫ * ‖nf_d0 g x‖⁻¹) • nf_e0 = 0 :=
    (injective_iff_map_eq_zero _).mp himm _ hcomb
  have h1 := congrArg (fun u : Euc 2 => u 1) he
  simp [nf_e0, nf_e1, EuclideanSpace.single] at h1

private lemma smoothTan_orthonormal {g : Euc 2 → Euc 4} {x : Euc 2}
    (himm : Function.Injective (fderiv ℝ g x)) :
    ‖smoothTan0 g x‖ = 1 ∧ ‖smoothTan1 g x‖ = 1 ∧ ⟪smoothTan0 g x, smoothTan1 g x⟫ = 0 := by
  have hd0 := nf_d0_ne_zero himm
  have hw1 := smoothTanW1_ne_zero himm
  have hn0 : ‖smoothTan0 g x‖ = 1 := by
    unfold smoothTan0
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hd0),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd0)]
  have hn1 : ‖smoothTan1 g x‖ = 1 := by
    unfold smoothTan1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw1),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw1)]
  have hperp : ⟪smoothTan0 g x, smoothTan1 g x⟫ = 0 := by
    unfold smoothTan1 smoothTanW1
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn0,
      one_pow, mul_one, sub_self, mul_zero]
  exact ⟨hn0, hn1, hperp⟩

private lemma smoothTan_contDiffOn {g : Euc 2 → Euc 4} {U : Set (Euc 2)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ g x)) :
    ContDiffOn ℝ ∞ (smoothTan0 g) U ∧ ContDiffOn ℝ ∞ (smoothTan1 g) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ g) U :=
    hg.fderiv_of_isOpen hU (by simp)
  have hd0 : ContDiffOn ℝ ∞ (nf_d0 g) U :=
    (ContinuousLinearMap.apply ℝ (Euc 4) nf_e0).contDiff.comp_contDiffOn hfd
  have hd1 : ContDiffOn ℝ ∞ (nf_d1 g) U :=
    (ContinuousLinearMap.apply ℝ (Euc 4) nf_e1).contDiff.comp_contDiffOn hfd
  have ht0 : ContDiffOn ℝ ∞ (smoothTan0 g) U :=
    contDiffOn_normalize hd0 (fun x hx => nf_d0_ne_zero (himm x hx))
  have hw1 : ContDiffOn ℝ ∞ (smoothTanW1 g) U :=
    hd1.sub ((ht0.inner ℝ hd1).smul ht0)
  have ht1 : ContDiffOn ℝ ∞ (smoothTan1 g) U :=
    contDiffOn_normalize hw1 (fun x hx => smoothTanW1_ne_zero (himm x hx))
  exact ⟨ht0, ht1⟩

private lemma smoothNormalProj_orth {g : Euc 2 → Euc 4} {x : Euc 2}
    (himm : Function.Injective (fderiv ℝ g x)) (v : Euc 4) :
    ⟪smoothTan0 g x, smoothNormalProj g x v⟫ = 0 ∧
    ⟪smoothTan1 g x, smoothNormalProj g x v⟫ = 0 ∧
    ∀ h : Euc 2, ⟪fderiv ℝ g x h, smoothNormalProj g x v⟫ = 0 := by
  rcases smoothTan_orthonormal himm with ⟨hn0, hn1, h01⟩
  have h10 : ⟪smoothTan1 g x, smoothTan0 g x⟫ = 0 := by rw [real_inner_comm, h01]
  have hp0 : ⟪smoothTan0 g x, smoothNormalProj g x v⟫ = 0 := by
    unfold smoothNormalProj
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn0, h01]
    ring
  have hp1 : ⟪smoothTan1 g x, smoothNormalProj g x v⟫ = 0 := by
    unfold smoothNormalProj
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn1, h10]
    ring
  refine ⟨hp0, hp1, fun h => ?_⟩
  have hd0_eq : nf_d0 g x = ‖nf_d0 g x‖ • smoothTan0 g x := by
    unfold smoothTan0
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nf_d0_ne_zero himm)), one_smul]
  have hd1_eq : nf_d1 g x = ‖smoothTanW1 g x‖ • smoothTan1 g x +
      ⟪smoothTan0 g x, nf_d1 g x⟫ • smoothTan0 g x := by
    have h1 : smoothTanW1 g x = ‖smoothTanW1 g x‖ • smoothTan1 g x := by
      unfold smoothTan1
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (smoothTanW1_ne_zero himm)), one_smul]
    unfold smoothTanW1 at h1
    exact eq_add_of_sub_eq h1
  have hdecomp : fderiv ℝ g x h = (h 0) • nf_d0 g x + (h 1) • nf_d1 g x := by
    conv_lhs => rw [nf_euc2_decomp h]
    simp [map_add, map_smul, nf_d0, nf_d1]
  rw [hdecomp, hd0_eq, hd1_eq, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_add_left, inner_smul_left, inner_smul_left, hp0, hp1]
  simp

private lemma smoothNormalProj_self_of_orth {g : Euc 2 → Euc 4} {x : Euc 2} {v : Euc 4}
    (h0 : ⟪smoothTan0 g x, v⟫ = 0) (h1 : ⟪smoothTan1 g x, v⟫ = 0) :
    smoothNormalProj g x v = v := by
  unfold smoothNormalProj
  rw [h0, h1, zero_smul, zero_smul, sub_zero, sub_zero]

private lemma norm_smoothNormalProj_le {g : Euc 2 → Euc 4} {x : Euc 2}
    (himm : Function.Injective (fderiv ℝ g x)) (v : Euc 4) :
    ‖smoothNormalProj g x v‖ ≤ ‖v‖ := by
  rcases smoothTan_orthonormal himm with ⟨hn0, hn1, h01⟩
  rcases smoothNormalProj_orth himm v with ⟨hp0, hp1, _⟩
  have hv_eq : v = smoothNormalProj g x v + ⟪smoothTan0 g x, v⟫ • smoothTan0 g x +
      ⟪smoothTan1 g x, v⟫ • smoothTan1 g x := by
    unfold smoothNormalProj; abel
  have hsq : ‖v‖ ^ 2 = ‖smoothNormalProj g x v‖ ^ 2 +
      ⟪smoothTan0 g x, v⟫ ^ 2 + ⟪smoothTan1 g x, v⟫ ^ 2 := by
    let p : Euc 4 := smoothNormalProj g x v
    let c0 : ℝ := ⟪smoothTan0 g x, v⟫
    let c1 : ℝ := ⟪smoothTan1 g x, v⟫
    have hp0p : ⟪smoothTan0 g x, p⟫ = 0 := hp0
    have hp1p : ⟪smoothTan1 g x, p⟫ = 0 := hp1
    have hp0' : ⟪p, smoothTan0 g x⟫ = 0 := by rw [real_inner_comm]; exact hp0
    have hp1' : ⟪p, smoothTan1 g x⟫ = 0 := by rw [real_inner_comm]; exact hp1
    have h10 : ⟪smoothTan1 g x, smoothTan0 g x⟫ = 0 := by rw [real_inner_comm]; exact h01
    have hv_eq' : v = p + c0 • smoothTan0 g x + c1 • smoothTan1 g x := hv_eq
    calc ‖v‖ ^ 2 = ⟪v, v⟫ := (real_inner_self_eq_norm_sq v).symm
      _ = ⟪p + c0 • smoothTan0 g x + c1 • smoothTan1 g x,
           p + c0 • smoothTan0 g x + c1 • smoothTan1 g x⟫ := by rw [hv_eq']
      _ = ‖p‖ ^ 2 + c0 ^ 2 + c1 ^ 2 := by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn0, hn1, h01, h10, hp0p, hp1p, hp0', hp1']
        ring
  have hle_sq : ‖smoothNormalProj g x v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg ⟪smoothTan0 g x, v⟫, sq_nonneg ⟪smoothTan1 g x, v⟫]
  nlinarith [norm_nonneg v, norm_nonneg (smoothNormalProj g x v)]

private lemma norm_smoothNormalProj_sub_le {g : Euc 2 → Euc 4} {x y : Euc 2}
    (hx : Function.Injective (fderiv ℝ g x)) (hy : Function.Injective (fderiv ℝ g y)) (v : Euc 4) :
    ‖smoothNormalProj g x v - smoothNormalProj g y v‖ ≤
      (2 * ‖smoothTan0 g x - smoothTan0 g y‖ + 2 * ‖smoothTan1 g x - smoothTan1 g y‖) * ‖v‖ := by
  have hterm : ∀ (a b : Euc 4), ‖a‖ = 1 → ‖b‖ = 1 →
      ‖⟪a, v⟫ • a - ⟪b, v⟫ • b‖ ≤ 2 * ‖a - b‖ * ‖v‖ := fun a b ha hb => by
    have hsplit : ⟪a, v⟫ • a - ⟪b, v⟫ • b = ⟪a - b, v⟫ • a + ⟪b, v⟫ • (a - b) := by
      rw [inner_sub_left, sub_smul, smul_sub]; abel
    rw [hsplit]
    calc ‖⟪a - b, v⟫ • a + ⟪b, v⟫ • (a - b)‖
        ≤ ‖⟪a - b, v⟫ • a‖ + ‖⟪b, v⟫ • (a - b)‖ := norm_add_le _ _
      _ = |⟪a - b, v⟫| * ‖a‖ + |⟪b, v⟫| * ‖a - b‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (‖a - b‖ * ‖v‖) * 1 + (‖b‖ * ‖v‖) * ‖a - b‖ := by
          rw [ha]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) zero_le_one)
            (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
      _ = 2 * ‖a - b‖ * ‖v‖ := by rw [hb]; ring
  have hsplitP : smoothNormalProj g x v - smoothNormalProj g y v =
      -(⟪smoothTan0 g x, v⟫ • smoothTan0 g x - ⟪smoothTan0 g y, v⟫ • smoothTan0 g y) -
      (⟪smoothTan1 g x, v⟫ • smoothTan1 g x - ⟪smoothTan1 g y, v⟫ • smoothTan1 g y) := by
    unfold smoothNormalProj; abel
  rw [hsplitP]
  have h1 := hterm (smoothTan0 g x) (smoothTan0 g y)
    (smoothTan_orthonormal hx).1 (smoothTan_orthonormal hy).1
  have h2 := hterm (smoothTan1 g x) (smoothTan1 g y)
    (smoothTan_orthonormal hx).2.1 (smoothTan_orthonormal hy).2.1
  calc ‖-(⟪smoothTan0 g x, v⟫ • smoothTan0 g x - ⟪smoothTan0 g y, v⟫ • smoothTan0 g y) -
          (⟪smoothTan1 g x, v⟫ • smoothTan1 g x - ⟪smoothTan1 g y, v⟫ • smoothTan1 g y)‖
      ≤ ‖-(⟪smoothTan0 g x, v⟫ • smoothTan0 g x - ⟪smoothTan0 g y, v⟫ • smoothTan0 g y)‖ +
        ‖⟪smoothTan1 g x, v⟫ • smoothTan1 g x - ⟪smoothTan1 g y, v⟫ • smoothTan1 g y‖ := norm_sub_le _ _
    _ = ‖⟪smoothTan0 g x, v⟫ • smoothTan0 g x - ⟪smoothTan0 g y, v⟫ • smoothTan0 g y‖ +
        ‖⟪smoothTan1 g x, v⟫ • smoothTan1 g x - ⟪smoothTan1 g y, v⟫ • smoothTan1 g y‖ := by
          rw [norm_neg]
    _ ≤ 2 * ‖smoothTan0 g x - smoothTan0 g y‖ * ‖v‖ +
        2 * ‖smoothTan1 g x - smoothTan1 g y‖ * ‖v‖ := add_le_add h1 h2
    _ = (2 * ‖smoothTan0 g x - smoothTan0 g y‖ + 2 * ‖smoothTan1 g x - smoothTan1 g y‖) * ‖v‖ := by ring

end SmoothTangentAndNormalProj

/-! ## Part 2 — Discrete Kato Parallel Transport Step (Projection + Gram–Schmidt) -/

section KatoTransportStep

/-- One discrete Kato parallel-transport step projecting `(v₀, v₁)` onto `(Tg(y))⊥` and
applying 2-vector Gram–Schmidt! -/
def katoStep (g : Euc 2 → Euc 4) (y : Euc 2) (p : Euc 4 × Euc 4) : Euc 4 × Euc 4 :=
  let a0 : Euc 4 := smoothNormalProj g y p.1
  let a1 : Euc 4 := smoothNormalProj g y p.2
  let u0 : Euc 4 := ‖a0‖⁻¹ • a0
  let b1 : Euc 4 := a1 - ⟪u0, a1⟫ • u0
  let u1 : Euc 4 := ‖b1‖⁻¹ • b1
  (u0, u1)

/-- Quantitative non-degeneracy & exact orthonormality preservation of `katoStep` whenever
`‖P_y v₀ - v₀‖ < 1 / 4` and `‖P_y v₁ - v₁‖ < 1 / 4`! -/
private lemma katoStep_good {g : Euc 2 → Euc 4} {y : Euc 2}
    (hy : Function.Injective (fderiv ℝ g y))
    {v₀ v₁ : Euc 4}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv01 : ⟪v₀, v₁⟫ = 0)
    (hd0 : ‖smoothNormalProj g y v₀ - v₀‖ < 1 / 4)
    (hd1 : ‖smoothNormalProj g y v₁ - v₁‖ < 1 / 4) :
    let a0 := smoothNormalProj g y v₀
    let a1 := smoothNormalProj g y v₁
    let u0 := ‖a0‖⁻¹ • a0
    let b1 := a1 - ⟪u0, a1⟫ • u0
    a0 ≠ 0 ∧ b1 ≠ 0 ∧
    ‖(katoStep g y (v₀, v₁)).1‖ = 1 ∧
    ‖(katoStep g y (v₀, v₁)).2‖ = 1 ∧
    ⟪(katoStep g y (v₀, v₁)).1, (katoStep g y (v₀, v₁)).2⟫ = 0 ∧
    ⟪smoothTan0 g y, (katoStep g y (v₀, v₁)).1⟫ = 0 ∧
    ⟪smoothTan1 g y, (katoStep g y (v₀, v₁)).1⟫ = 0 ∧
    ⟪smoothTan0 g y, (katoStep g y (v₀, v₁)).2⟫ = 0 ∧
    ⟪smoothTan1 g y, (katoStep g y (v₀, v₁)).2⟫ = 0 := by
  intro a0 a1 u0 b1
  have ha0_ge : 3 / 4 < ‖a0‖ := by
    have htri : ‖v₀‖ ≤ ‖a0‖ + ‖a0 - v₀‖ := by
      have := norm_add_le a0 (v₀ - a0)
      simpa [norm_sub_rev] using this
    linarith
  have ha1_ge : 3 / 4 < ‖a1‖ := by
    have htri : ‖v₁‖ ≤ ‖a1‖ + ‖a1 - v₁‖ := by
      have := norm_add_le a1 (v₁ - a1)
      simpa [norm_sub_rev] using this
    linarith
  have ha1_le : ‖a1‖ ≤ 1 := (norm_smoothNormalProj_le hy v₁).trans hv₁.le
  have ha0_ne : a0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu0_norm : ‖u0‖ = 1 := by
    dsimp only [u0]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr ha0_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0_ne)]
  have hinner_a : |⟪a0, a1⟫| < 1 / 2 := by
    have hsplit : ⟪a0, a1⟫ = ⟪a0 - v₀, a1⟫ + ⟪v₀, a1 - v₁⟫ := by
      rw [inner_sub_left, inner_sub_right, hv01]; ring
    rw [hsplit]
    calc |⟪a0 - v₀, a1⟫ + ⟪v₀, a1 - v₁⟫|
        ≤ |⟪a0 - v₀, a1⟫| + |⟪v₀, a1 - v₁⟫| := abs_add_le _ _
      _ ≤ ‖a0 - v₀‖ * ‖a1‖ + ‖v₀‖ * ‖a1 - v₁‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ < (1 / 4) * 1 + 1 * (1 / 4) := by
          have h1 : ‖a0 - v₀‖ * ‖a1‖ ≤ ‖a0 - v₀‖ * 1 :=
            mul_le_mul_of_nonneg_left ha1_le (norm_nonneg _)
          rw [hv₀]; linarith
      _ = 1 / 2 := by norm_num
  have hinner_u0_a1 : |⟪u0, a1⟫| < 2 / 3 := by
    have h1 : |⟪u0, a1⟫| = |⟪a0, a1⟫| / ‖a0‖ := by
      dsimp only [u0]
      rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_inv,
        abs_of_pos (norm_pos_iff.mpr ha0_ne), inv_mul_eq_div]
    rw [h1, div_lt_iff₀ (norm_pos_iff.mpr ha0_ne)]
    linarith
  have hb1_sq : ‖b1‖ ^ 2 = ‖a1‖ ^ 2 - ⟪u0, a1⟫ ^ 2 := by
    let c : ℝ := ⟪u0, a1⟫
    have h1 : ‖a1 - c • u0‖ ^ 2 = ‖a1‖ ^ 2 - 2 * ⟪a1, c • u0⟫ + ‖c • u0‖ ^ 2 :=
      norm_sub_sq_real a1 (c • u0)
    have h2 : ⟪a1, c • u0⟫ = c * c := by
      rw [inner_smul_right, real_inner_comm u0 a1]
    have h3 : ‖c • u0‖ ^ 2 = c ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hu0_norm, mul_one, sq_abs]
    change ‖a1 - c • u0‖ ^ 2 = ‖a1‖ ^ 2 - c ^ 2
    rw [h1, h2, h3]; ring
  have hb1_pos : 0 < ‖b1‖ ^ 2 := by
    have hsq1 : (3 / 4 : ℝ) ^ 2 < ‖a1‖ ^ 2 := by nlinarith
    have hsq2 : ⟪u0, a1⟫ ^ 2 < (2 / 3 : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]; exact hinner_u0_a1)
    nlinarith
  have hb1_ne : b1 ≠ 0 := fun h => by rw [h, norm_zero] at hb1_pos; norm_num at hb1_pos
  have hu1_norm : ‖(katoStep g y (v₀, v₁)).2‖ = 1 := by
    change ‖‖b1‖⁻¹ • b1‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hb1_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb1_ne)]
  have hu01 : ⟪(katoStep g y (v₀, v₁)).1, (katoStep g y (v₀, v₁)).2⟫ = 0 := by
    change ⟪u0, ‖b1‖⁻¹ • b1⟫ = 0
    dsimp only [b1]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu0_norm]
    ring
  rcases smoothNormalProj_orth hy v₀ with ⟨hp00, hp01, _⟩
  rcases smoothNormalProj_orth hy v₁ with ⟨hp10, hp11, _⟩
  have ht0_u0 : ⟪smoothTan0 g y, u0⟫ = 0 := by
    dsimp only [u0]; rw [inner_smul_right, hp00, mul_zero]
  have ht1_u0 : ⟪smoothTan1 g y, u0⟫ = 0 := by
    dsimp only [u0]; rw [inner_smul_right, hp01, mul_zero]
  have ht0_u1 : ⟪smoothTan0 g y, (katoStep g y (v₀, v₁)).2⟫ = 0 := by
    change ⟪smoothTan0 g y, ‖b1‖⁻¹ • b1⟫ = 0
    dsimp only [b1]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hp10, ht0_u0]
    ring
  have ht1_u1 : ⟪smoothTan1 g y, (katoStep g y (v₀, v₁)).2⟫ = 0 := by
    change ⟪smoothTan1 g y, ‖b1‖⁻¹ • b1⟫ = 0
    dsimp only [b1]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hp11, ht1_u0]
    ring
  exact ⟨ha0_ne, hb1_ne, hu0_norm, hu1_norm, hu01, ht0_u0, ht1_u0, ht0_u1, ht1_u1⟩

end KatoTransportStep

/-! ## Part 3 — Global `C^∞` Normal 2-Frame & Framed Immersed Tubular Neighborhood in `ℝ⁴` -/

section GlobalSmoothNormalFrame24

/-- Existence of an initial orthonormal 2-frame `(w₀, w₁)` orthogonal to `span(t₀, t₁)` in `ℝ⁴`. -/
private lemma exists_initial_normal_basis_4 (t₀ t₁ : Euc 4) :
    ∃ w₀ w₁ : Euc 4, ‖w₀‖ = 1 ∧ ‖w₁‖ = 1 ∧ ⟪w₀, w₁⟫ = 0 ∧
      ⟪t₀, w₀⟫ = 0 ∧ ⟪t₁, w₀⟫ = 0 ∧ ⟪t₀, w₁⟫ = 0 ∧ ⟪t₁, w₁⟫ = 0 := by
  let S : Submodule ℝ (Euc 4) := Submodule.span ℝ ({t₀, t₁} : Set (Euc 4))
  have hS_le : Module.finrank ℝ S ≤ 2 := by
    have hEq : S = Submodule.span ℝ (Set.range ![t₀, t₁]) := by
      dsimp only [S]
      congr 1; ext v; simp [or_comm]
    rw [hEq]
    exact (finrank_span_le_card (Set.range ![t₀, t₁])).trans (by
      simpa using Fintype.card_range_le ![t₀, t₁])
  have htot : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = 4 := by
    have := Submodule.finrank_add_finrank_orthogonal S
    simpa [finrank_euclideanSpace_fin] using this
  have hperp_ge : 2 ≤ Module.finrank ℝ Sᗮ := by omega
  let b := stdOrthonormalBasis ℝ Sᗮ
  let w₀ : Euc 4 := (b ⟨0, by omega⟩).1
  let w₁ : Euc 4 := (b ⟨1, by omega⟩).1
  have hw_orth : ∀ i : Fin (Module.finrank ℝ Sᗮ), ⟪t₀, (b i).1⟫ = 0 ∧ ⟪t₁, (b i).1⟫ = 0 := by
    intro i
    have hmem : (b i).1 ∈ Sᗮ := (b i).2
    rw [Submodule.mem_orthogonal] at hmem
    exact ⟨hmem t₀ (Submodule.subset_span (by simp)), hmem t₁ (Submodule.subset_span (by simp))⟩
  have h0_norm : ‖w₀‖ = 1 := by
    change ‖b ⟨0, by omega⟩‖ = 1
    exact b.orthonormal.1 ⟨0, by omega⟩
  have h1_norm : ‖w₁‖ = 1 := by
    change ‖b ⟨1, by omega⟩‖ = 1
    exact b.orthonormal.1 ⟨1, by omega⟩
  have h01_w : ⟪w₀, w₁⟫ = 0 := by
    have hne : (⟨0, by omega⟩ : Fin (Module.finrank ℝ Sᗮ)) ≠ ⟨1, by omega⟩ := by
      intro h
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h
      exact Nat.zero_ne_one hval
    change ⟪b ⟨0, by omega⟩, b ⟨1, by omega⟩⟫ = 0
    exact b.orthonormal.2 hne
  exact ⟨w₀, w₁, h0_norm, h1_norm, h01_w,
    (hw_orth ⟨0, by omega⟩).1, (hw_orth ⟨0, by omega⟩).2,
    (hw_orth ⟨1, by omega⟩).1, (hw_orth ⟨1, by omega⟩).2⟩

/-- **GLOBAL `C^∞` ORTHONORMAL NORMAL 2-FRAME THEOREM FOR IMMERSED 2-DISCS IN `ℝ⁴`
(`exists_smooth_normal_frame_2_4`)**:
For EVERY `C^∞` immersion `g : U ⊆ Euc 2 → Euc 4` defined on an open neighborhood `U` of
`Metric.closedBall (0 : Euc 2) 1`, unconditionally constructs a radius `R > 1`
(`Metric.closedBall 0 R ⊆ U`) and a global **`C^∞` orthonormal normal 2-frame**
`ν₀, ν₁ : Euc 2 → Euc 4` (`ContDiffOn ℝ ∞` on `Metric.ball 0 R ⊇ Metric.closedBall 0 1`)
such that at EVERY `x ∈ Metric.ball 0 R`:
1. `‖ν₀ x‖ = 1`, `‖ν₁ x‖ = 1`, `⟪ν₀ x, ν₁ x⟫ = 0`,
2. `∀ h : Euc 2, ⟪fderiv ℝ g x h, ν₀ x⟫ = 0 ∧ ⟪fderiv ℝ g x h, ν₁ x⟫ = 0`, and
3. `(p : Euc 2 × Euc 2) ↦ fderiv ℝ g x p.1 + (p.2 0) • ν₀ x + (p.2 1) • ν₁ x` is **BIJECTIVE**! -/
theorem exists_smooth_normal_frame_2_4
    {g : Euc 2 → Euc 4} {U : Set (Euc 2)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ g x))
    (hD2 : Metric.closedBall (0 : Euc 2) 1 ⊆ U) :
    ∃ (R : ℝ) (ν₀ ν₁ : Euc 2 → Euc 4),
      1 < R ∧ Metric.closedBall (0 : Euc 2) R ⊆ U ∧
      ContDiffOn ℝ ∞ ν₀ (Metric.ball (0 : Euc 2) R) ∧
      ContDiffOn ℝ ∞ ν₁ (Metric.ball (0 : Euc 2) R) ∧
      (∀ x ∈ Metric.ball (0 : Euc 2) R,
        ‖ν₀ x‖ = 1 ∧ ‖ν₁ x‖ = 1 ∧ ⟪ν₀ x, ν₁ x⟫ = 0 ∧
        (∀ h : Euc 2, ⟪fderiv ℝ g x h, ν₀ x⟫ = 0 ∧ ⟪fderiv ℝ g x h, ν₁ x⟫ = 0) ∧
        Function.Bijective (fun p : Euc 2 × Euc 2 =>
          fderiv ℝ g x p.1 + (p.2 0) • ν₀ x + (p.2 1) • ν₁ x)) := by
  classical
  -- Step 1: Enlarge `closedBall 0 1` slightly to `closedBall 0 R ⊆ U` (`1 < R`) via compactness.
  have hmargin : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, Metric.ball x δ ⊆ U := by
    have hrad : ∀ x : Euc 2, ∃ r : ℝ, 0 < r ∧ (x ∈ Metric.closedBall 0 1 → Metric.ball x (2 * r) ⊆ U) := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : Euc 2) 1
      · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x (hD2 hx)
        exact ⟨r / 2, half_pos hr_pos, fun _ => by simpa [mul_div_cancel₀] using hr_sub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
    choose r hr_pos hr_sub using hrad
    have hcov : Metric.closedBall (0 : Euc 2) 1 ⊆ ⋃ x ∈ Metric.closedBall (0 : Euc 2) 1, Metric.ball x (r x) :=
      fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr_pos x)⟩
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_closedBall (0 : Euc 2) 1).elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) hcov
    have hs_ne : s.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov (Metric.mem_closedBall_self zero_le_one)) with ⟨x, hx, _⟩
      exact ⟨x, hx⟩
    let sFin : Finset (Euc 2) := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by
      rcases hs_ne with ⟨x, hx⟩; exact ⟨x, hs_fin.mem_toFinset.mpr hx⟩
    let δ := sFin.inf' hsFin_ne r
    refine ⟨δ, (Finset.lt_inf'_iff hsFin_ne).mpr fun x _ => hr_pos x, fun x hx y hy => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨c, hcs, hxc⟩
    have hδc : δ ≤ r c := Finset.inf'_le r (hs_fin.mem_toFinset.mpr hcs)
    have hyc : y ∈ Metric.ball c (2 * r c) := by
      rw [Metric.mem_ball] at hy hxc ⊢
      calc dist y c ≤ dist y x + dist x c := dist_triangle _ _ _
        _ < δ + r c := add_lt_add hy hxc
        _ ≤ 2 * r c := by linarith
    exact hr_sub c (hs_sub hcs) hyc
  obtain ⟨δ_U, hδ_U_pos, hδ_U⟩ := hmargin
  let R : ℝ := 1 + δ_U / 2
  have hR_gt1 : 1 < R := by dsimp only [R]; linarith
  have hR_sub : Metric.closedBall (0 : Euc 2) R ⊆ U := by
    intro x hx
    by_cases h1 : ‖x‖ ≤ 1
    · exact hD2 (mem_closedBall_zero_iff.mpr h1)
    · push Not at h1
      let y : Euc 2 := ‖x‖⁻¹ • x
      have hy1 : y ∈ Metric.closedBall (0 : Euc 2) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
      have hxy : x ∈ Metric.ball y δ_U := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x - y = (1 - ‖x‖⁻¹) • x := by dsimp only [y]; rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have hinv : ‖x‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
        rw [abs_of_pos (by linarith), sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
        dsimp only [R] at hxR; linarith
      exact hδ_U y hy1 hxy
  -- Step 2: Uniform continuity of `(smoothTan0 g, smoothTan1 g)` on compact `closedBall 0 R` gives
  -- `N ≥ 1` such that step size `R / N` keeps `‖t₀(next) - t₀(prev)‖ < 1 / 20` and `‖t₁(next) - t₁(prev)‖ < 1 / 20`.
  obtain ⟨ht0_sm, ht1_sm⟩ := smoothTan_contDiffOn hU hg himm
  have ht0_uc : UniformContinuousOn (smoothTan0 g) (Metric.closedBall (0 : Euc 2) R) :=
    (isCompact_closedBall (0 : Euc 2) R).uniformContinuousOn_of_continuous
      (ht0_sm.continuousOn.mono hR_sub)
  have ht1_uc : UniformContinuousOn (smoothTan1 g) (Metric.closedBall (0 : Euc 2) R) :=
    (isCompact_closedBall (0 : Euc 2) R).uniformContinuousOn_of_continuous
      (ht1_sm.continuousOn.mono hR_sub)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp ht0_uc (1 / 20) (by norm_num)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp ht1_uc (1 / 20) (by norm_num)
  let δ_step : ℝ := min δ₀ δ₁
  have hδ_step_pos : 0 < δ_step := lt_min hδ₀_pos hδ₁_pos
  obtain ⟨N0, hN0⟩ := exists_nat_gt (R / δ_step)
  let N : ℕ := max N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_max_right _ _; exact_mod_cast (by omega : 0 < N)
  have hRN_lt : R / (N : ℝ) < δ_step := by
    have hle : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 1
    have hgt : R / δ_step < (N : ℝ) := lt_of_lt_of_le hN0 hle
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hδ_step_pos] at hgt
    linarith
  -- Step 3: Initial orthonormal basis `(w₀, w₁)` of `(Tg(0))⊥`.
  obtain ⟨w₀, w₁, hw0_n, hw1_n, hw01, htw00, htw01, htw10, htw11⟩ :=
    exists_initial_normal_basis_4 (smoothTan0 g 0) (smoothTan1 g 0)
  -- Step 4: Discrete `N`-step radial Kato parallel transport `F j x` (`j ≤ N`) on `Metric.ball 0 R`!
  let ray (j : ℕ) (x : Euc 2) : Euc 2 := ((j : ℝ) / (N : ℝ)) • x
  have hray_in_cb : ∀ j ≤ N, ∀ x ∈ Metric.closedBall (0 : Euc 2) R,
      ray j x ∈ Metric.closedBall (0 : Euc 2) R := fun j hj x hx => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    have hj_nn : 0 ≤ (j : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg j) hN_pos.le
    have hj_le1 : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hj)
    rw [abs_of_nonneg hj_nn]
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    nlinarith [norm_nonneg x]
  have hray_in_ball : ∀ j ≤ N, ∀ x ∈ Metric.ball (0 : Euc 2) R,
      ray j x ∈ Metric.ball (0 : Euc 2) R := fun j hj x hx => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    have hj_nn : 0 ≤ (j : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg j) hN_pos.le
    have hj_le1 : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hj)
    rw [abs_of_nonneg hj_nn]
    have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hx
    nlinarith [norm_nonneg x]
  have hray_dist : ∀ j < N, ∀ x ∈ Metric.closedBall (0 : Euc 2) R,
      dist (ray (j + 1) x) (ray j x) < δ_step := fun j _ x hx => by
    rw [dist_eq_norm]
    have hsub : ray (j + 1) x - ray j x = (1 / (N : ℝ)) • x := by
      dsimp only [ray]
      rw [← sub_smul]
      congr 1
      rw [Nat.cast_succ, add_div, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hN_pos)]
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    calc (1 / (N : ℝ)) * ‖x‖ ≤ (1 / (N : ℝ)) * R :=
          mul_le_mul_of_nonneg_left hxR (one_div_pos.mpr hN_pos).le
      _ = R / (N : ℝ) := by ring
      _ < δ_step := hRN_lt
  let F : ℕ → Euc 2 → Euc 4 × Euc 4 := fun j =>
    Nat.rec (fun _ => (w₀, w₁)) (fun k prev x => katoStep g (ray (k + 1) x) (prev x)) j
  have hF_ind : ∀ j ≤ N,
      ContDiffOn ℝ ∞ (fun x => (F j x).1) (Metric.ball (0 : Euc 2) R) ∧
      ContDiffOn ℝ ∞ (fun x => (F j x).2) (Metric.ball (0 : Euc 2) R) ∧
      ∀ x ∈ Metric.ball (0 : Euc 2) R,
        ‖(F j x).1‖ = 1 ∧ ‖(F j x).2‖ = 1 ∧ ⟪(F j x).1, (F j x).2⟫ = 0 ∧
        ⟪smoothTan0 g (ray j x), (F j x).1⟫ = 0 ∧ ⟪smoothTan1 g (ray j x), (F j x).1⟫ = 0 ∧
        ⟪smoothTan0 g (ray j x), (F j x).2⟫ = 0 ∧ ⟪smoothTan1 g (ray j x), (F j x).2⟫ = 0 := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨contDiffOn_const, contDiffOn_const, fun x _ => ?_⟩
      have hr0 : ray 0 x = 0 := by simp [ray]
      rw [hr0]
      exact ⟨hw0_n, hw1_n, hw01, htw00, htw01, htw10, htw11⟩
    | succ k ih =>
      obtain ⟨hsm0, hsm1, hinv⟩ := ih (Nat.le_of_succ_le hj)
      have hray_sm : ContDiff ℝ ∞ (ray (k + 1)) :=
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Euc 2 => (((k + 1 : ℕ) : ℝ) / (N : ℝ)))).smul contDiff_id
      have hmaps_U : MapsTo (ray (k + 1)) (Metric.ball (0 : Euc 2) R) U := fun x hx =>
        hR_sub (Metric.ball_subset_closedBall (hray_in_ball (k + 1) hj x hx))
      have ht0_comp : ContDiffOn ℝ ∞ (fun x => smoothTan0 g (ray (k + 1) x)) (Metric.ball (0 : Euc 2) R) :=
        ht0_sm.comp hray_sm.contDiffOn hmaps_U
      have ht1_comp : ContDiffOn ℝ ∞ (fun x => smoothTan1 g (ray (k + 1) x)) (Metric.ball (0 : Euc 2) R) :=
        ht1_sm.comp hray_sm.contDiffOn hmaps_U
      have hproj_sm : ∀ (v : Euc 2 → Euc 4), ContDiffOn ℝ ∞ v (Metric.ball (0 : Euc 2) R) →
          ContDiffOn ℝ ∞ (fun x => smoothNormalProj g (ray (k + 1) x) (v x)) (Metric.ball (0 : Euc 2) R) :=
        fun v hv => (hv.sub ((ht0_comp.inner ℝ hv).smul ht0_comp)).sub
          ((ht1_comp.inner ℝ hv).smul ht1_comp)
      have hstep_pt : ∀ x ∈ Metric.ball (0 : Euc 2) R,
          let a0 := smoothNormalProj g (ray (k + 1) x) (F k x).1
          let a1 := smoothNormalProj g (ray (k + 1) x) (F k x).2
          let u0 := ‖a0‖⁻¹ • a0
          let b1 := a1 - ⟪u0, a1⟫ • u0
          a0 ≠ 0 ∧ b1 ≠ 0 ∧
          ‖(F (k + 1) x).1‖ = 1 ∧ ‖(F (k + 1) x).2‖ = 1 ∧
          ⟪(F (k + 1) x).1, (F (k + 1) x).2⟫ = 0 ∧
          ⟪smoothTan0 g (ray (k + 1) x), (F (k + 1) x).1⟫ = 0 ∧
          ⟪smoothTan1 g (ray (k + 1) x), (F (k + 1) x).1⟫ = 0 ∧
          ⟪smoothTan0 g (ray (k + 1) x), (F (k + 1) x).2⟫ = 0 ∧
          ⟪smoothTan1 g (ray (k + 1) x), (F (k + 1) x).2⟫ = 0 := by
        intro x hx
        rcases hinv x hx with ⟨hn0, hn1, h01, ho00, ho01, ho10, ho11⟩
        have hcb_k := hray_in_cb k (Nat.le_of_succ_le hj) x (Metric.ball_subset_closedBall hx)
        have hcb_k1 := hray_in_cb (k + 1) hj x (Metric.ball_subset_closedBall hx)
        have hdist := hray_dist k hj x (Metric.ball_subset_closedBall hx)
        have hdt0 : ‖smoothTan0 g (ray (k + 1) x) - smoothTan0 g (ray k x)‖ < 1 / 20 := by
          simpa [dist_eq_norm] using hδ₀ _ hcb_k1 _ hcb_k (lt_of_lt_of_le hdist (min_le_left _ _))
        have hdt1 : ‖smoothTan1 g (ray (k + 1) x) - smoothTan1 g (ray k x)‖ < 1 / 20 := by
          simpa [dist_eq_norm] using hδ₁ _ hcb_k1 _ hcb_k (lt_of_lt_of_le hdist (min_le_right _ _))
        have hP_diff : ∀ v : Euc 4, ‖v‖ = 1 →
            ⟪smoothTan0 g (ray k x), v⟫ = 0 → ⟪smoothTan1 g (ray k x), v⟫ = 0 →
            ‖smoothNormalProj g (ray (k + 1) x) v - v‖ < 1 / 4 := by
          intro v hvn hvo0 hvo1
          have hv_eq : smoothNormalProj g (ray k x) v = v :=
            smoothNormalProj_self_of_orth hvo0 hvo1
          have hle := norm_smoothNormalProj_sub_le (himm _ (hR_sub hcb_k1)) (himm _ (hR_sub hcb_k)) v
          rw [hv_eq, hvn, mul_one] at hle
          linarith
        exact katoStep_good (himm _ (hR_sub hcb_k1)) hn0 hn1 h01
          (hP_diff _ hn0 ho00 ho01) (hP_diff _ hn1 ho10 ho11)
      have ha0_sm : ContDiffOn ℝ ∞ (fun x => smoothNormalProj g (ray (k + 1) x) (F k x).1)
          (Metric.ball (0 : Euc 2) R) := hproj_sm _ hsm0
      have ha1_sm : ContDiffOn ℝ ∞ (fun x => smoothNormalProj g (ray (k + 1) x) (F k x).2)
          (Metric.ball (0 : Euc 2) R) := hproj_sm _ hsm1
      have hu0_sm : ContDiffOn ℝ ∞ (fun x => (F (k + 1) x).1) (Metric.ball (0 : Euc 2) R) :=
        contDiffOn_normalize ha0_sm fun x hx => (hstep_pt x hx).1
      have hb1_sm : ContDiffOn ℝ ∞ (fun x =>
          smoothNormalProj g (ray (k + 1) x) (F k x).2 -
            ⟪(F (k + 1) x).1, smoothNormalProj g (ray (k + 1) x) (F k x).2⟫ • (F (k + 1) x).1)
          (Metric.ball (0 : Euc 2) R) :=
        ha1_sm.sub ((hu0_sm.inner ℝ ha1_sm).smul hu0_sm)
      have hu1_sm : ContDiffOn ℝ ∞ (fun x => (F (k + 1) x).2) (Metric.ball (0 : Euc 2) R) :=
        contDiffOn_normalize hb1_sm fun x hx => (hstep_pt x hx).2.1
      exact ⟨hu0_sm, hu1_sm, fun x hx => (hstep_pt x hx).2.2⟩
  -- Step 5: Evaluate at `j = N` (`ray N x = x`) and verify global bijectivity of `Dg(x) ⊕ ν(x)`!
  obtain ⟨hν0_sm, hν1_sm, hν_props⟩ := hF_ind N le_rfl
  let ν₀ : Euc 2 → Euc 4 := fun x => (F N x).1
  let ν₁ : Euc 2 → Euc 4 := fun x => (F N x).2
  have hrayN : ∀ x : Euc 2, ray N x = x := fun x => by
    dsimp only [ray]; rw [div_self hN_pos.ne', one_smul]
  refine ⟨R, ν₀, ν₁, hR_gt1, hR_sub, hν0_sm, hν1_sm, fun x hx => ?_⟩
  rcases hν_props x hx with ⟨hn0, hn1, h01, ho00, ho01, ho10, ho11⟩
  rw [hrayN x] at ho00 ho01 ho10 ho11
  change ‖ν₀ x‖ = 1 at hn0
  change ‖ν₁ x‖ = 1 at hn1
  change ⟪ν₀ x, ν₁ x⟫ = 0 at h01
  change ⟪smoothTan0 g x, ν₀ x⟫ = 0 at ho00
  change ⟪smoothTan1 g x, ν₀ x⟫ = 0 at ho01
  change ⟪smoothTan0 g x, ν₁ x⟫ = 0 at ho10
  change ⟪smoothTan1 g x, ν₁ x⟫ = 0 at ho11
  have himm_x : Function.Injective (fderiv ℝ g x) := himm x (hR_sub (Metric.ball_subset_closedBall hx))
  have horth_df : ∀ h : Euc 2, ⟪fderiv ℝ g x h, ν₀ x⟫ = 0 ∧ ⟪fderiv ℝ g x h, ν₁ x⟫ = 0 := by
    intro h
    have h0 := smoothNormalProj_self_of_orth ho00 ho01
    have h1 := smoothNormalProj_self_of_orth ho10 ho11
    rw [← h0, ← h1]
    exact ⟨(smoothNormalProj_orth himm_x (ν₀ x)).2.2 h,
           (smoothNormalProj_orth himm_x (ν₁ x)).2.2 h⟩
  -- Bijectivity of `(p : Euc 2 × Euc 2) ↦ fderiv ℝ g x p.1 + (p.2 0) • ν₀ x + (p.2 1) • ν₁ x`:
  -- Linear map between finite-dimensional spaces of equal dimension `4 = 4`, so injectivity suffices!
  let L : (Euc 2 × Euc 2) →ₗ[ℝ] Euc 4 :=
    { toFun := fun p => fderiv ℝ g x p.1 + (p.2 0) • ν₀ x + (p.2 1) • ν₁ x
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, PiLp.add_apply, add_smul]; abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply, smul_add, smul_smul] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    change fderiv ℝ g x u + (v 0) • ν₀ x + (v 1) • ν₁ x = 0 at huv
    have hv0 : v 0 = 0 := by
      have h10 : ⟪ν₁ x, ν₀ x⟫ = 0 := by rw [real_inner_comm]; exact h01
      have h := congrArg (fun z : Euc 4 => ⟪z, ν₀ x⟫) huv
      simp only [inner_zero_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        (horth_df u).1, real_inner_self_eq_norm_sq, hn0, h10] at h
      linarith
    have hv1 : v 1 = 0 := by
      have h := congrArg (fun z : Euc 4 => ⟪z, ν₁ x⟫) huv
      simp only [inner_zero_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        (horth_df u).2, real_inner_self_eq_norm_sq, hn1, h01] at h
      linarith
    have hv_eq : v = 0 := by ext i; fin_cases i <;> assumption
    rw [hv0, hv1, zero_smul, zero_smul, add_zero, add_zero] at huv
    have hu_eq : u = 0 := (injective_iff_map_eq_zero _).mp himm_x u huv
    exact Prod.ext hu_eq hv_eq
  have hdim : Module.finrank ℝ (Euc 2 × Euc 2) = Module.finrank ℝ (Euc 4) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hL_bij : Function.Bijective L :=
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL_inj⟩
  exact ⟨hn0, hn1, h01, horth_df, hL_bij⟩

/-- **Smooth Framed Immersed Tubular Neighborhood of ANY Immersed 2-Disc in `ℝ⁴`
(`exists_smooth_framed_immersion_tubular_2_4`)**:
Given ANY `C^∞` immersion `g : U ⊆ Euc 2 → Euc 4` (`Metric.closedBall 0 1 ⊆ U`), produces a
radius `δ > 0`, a `C^∞` normal framing `(ν₀, ν₁)`, and the explicit normal exponential map
`E(x, y) := g x + δ • (y 0 • ν₀ x + y 1 • ν₁ x)` that is a **`C^∞` 4D IMMERSION AT EVERY POINT
OF `Metric.closedBall 0 1 × Metric.closedBall 0 1`** (`Function.Bijective (fderiv ℝ E p)`)! -/
theorem exists_smooth_framed_immersion_tubular_2_4
    {g : Euc 2 → Euc 4} {U : Set (Euc 2)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ g x))
    (hD2 : Metric.closedBall (0 : Euc 2) 1 ⊆ U) :
    ∃ (δ : ℝ) (ν₀ ν₁ : Euc 2 → Euc 4),
      0 < δ ∧
      let E : Euc 2 × Euc 2 → Euc 4 := fun p =>
        g p.1 + δ • ((p.2 0) • ν₀ p.1 + (p.2 1) • ν₁ p.1)
      ContDiffOn ℝ ∞ E (Metric.ball (0 : Euc 2) 1 ×ˢ Set.univ) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, E (x, 0) = g x) ∧
      (∀ p ∈ Metric.closedBall (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1,
        Function.Bijective (fderiv ℝ E p)) := by
  obtain ⟨R, ν₀, ν₁, hR_gt1, hR_sub, hν0_sm, hν1_sm, hν_props⟩ :=
    exists_smooth_normal_frame_2_4 hU hg himm hD2
  -- Define the unscaled normal exponential `E₁(x, y) = g x + y 0 • ν₀ x + y 1 • ν₁ x` on `ball 0 R × ℝ²`.
  let νCLM : Euc 2 → (Euc 2 →L[ℝ] Euc 4) := fun x =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (ν₀ x) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ν₁ x)
  have hνCLM_sm : ContDiffOn ℝ ∞ νCLM (Metric.ball (0 : Euc 2) R) := by
    have h0 : ContDiffOn ℝ ∞ (fun x => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (ν₀ x))
        (Metric.ball (0 : Euc 2) R) :=
      (ContinuousLinearMap.smulRightL ℝ (Euc 2) (Euc 4) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).contDiff.comp_contDiffOn hν0_sm
    have h1 : ContDiffOn ℝ ∞ (fun x => (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ν₁ x))
        (Metric.ball (0 : Euc 2) R) :=
      (ContinuousLinearMap.smulRightL ℝ (Euc 2) (Euc 4) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).contDiff.comp_contDiffOn hν1_sm
    exact h0.add h1
  let E₁ : Euc 2 × Euc 2 → Euc 4 := normalExp g νCLM
  have hg_R : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) R) :=
    hg.mono (Metric.ball_subset_closedBall.trans hR_sub)
  have hE₁_c1 : ContDiffOn ℝ 1 E₁ (Metric.ball (0 : Euc 2) R ×ˢ (Set.univ : Set (Euc 2))) :=
    contDiffOn_normalExp (hg_R.of_le (by simp)) (hνCLM_sm.of_le (by simp))
  have hU₀_open : IsOpen (Metric.ball (0 : Euc 2) R ×ˢ (Set.univ : Set (Euc 2))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hE₁_fd_cont : ContinuousOn (fderiv ℝ E₁) (Metric.ball (0 : Euc 2) R ×ˢ (Set.univ : Set (Euc 2))) :=
    (hE₁_c1.fderiv_of_isOpen hU₀_open (m := 0) (by norm_num)).continuousOn
  -- By `TubularAndMorse.isOpen_bijective_clm_on`, the regular locus `U_reg` of `E₁` is OPEN and
  -- contains the compact disc `closedBall 0 1 × {0}`!
  let U_reg : Set (Euc 2 × Euc 2) :=
    {p ∈ Metric.ball (0 : Euc 2) R ×ˢ (Set.univ : Set (Euc 2)) | Function.Bijective (fderiv ℝ E₁ p)}
  have hU_reg_open : IsOpen U_reg := isOpen_bijective_clm_on hU₀_open hE₁_fd_cont
  have hK₀_sub : Metric.closedBall (0 : Euc 2) 1 ×ˢ ({(0 : Euc 2)} : Set (Euc 2)) ⊆ U_reg := by
    rintro ⟨x, y⟩ ⟨hx1, hy0⟩
    rw [mem_singleton_iff] at hy0; subst hy0
    have hxR : x ∈ Metric.ball (0 : Euc 2) R := Metric.closedBall_subset_ball hR_gt1 hx1
    refine ⟨⟨hxR, mem_univ _⟩, ?_⟩
    have hd := hasFDerivAt_normalExp_zero Metric.isOpen_ball (hg_R.of_le (by simp))
      (hνCLM_sm.of_le (by simp)) hxR
    rw [hd.fderiv]
    have hfun : (⇑((fderiv ℝ g x).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) +
        (νCLM x).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))) =
        fun p : Euc 2 × Euc 2 => fderiv ℝ g x p.1 + (p.2 0) • ν₀ x + (p.2 1) • ν₁ x := by
      funext ⟨u, v⟩
      change fderiv ℝ g x u + (v 0 • ν₀ x + v 1 • ν₁ x) =
        fderiv ℝ g x u + v 0 • ν₀ x + v 1 • ν₁ x
      abel
    rw [hfun]
    exact (hν_props x hxR).2.2.2.2
  -- Extract a uniform radius `δ > 0` so `closedBall 0 1 × closedBall 0 δ ⊆ U_reg`!
  have hrad : ∀ x : Euc 2, ∃ r : ℝ, 0 < r ∧
      (x ∈ Metric.closedBall 0 1 → Metric.ball x r ×ˢ Metric.ball (0 : Euc 2) r ⊆ U_reg) := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Euc 2) 1
    · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU_reg_open (x, 0) (hK₀_sub ⟨hx, rfl⟩)
      refine ⟨ρ, hρ_pos, fun _ p hp => hρ_sub ?_⟩
      change max (dist p.1 x) (dist p.2 0) < ρ
      exact max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2)
    · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
  choose r hr_pos hr_sub using hrad
  have hcov : Metric.closedBall (0 : Euc 2) 1 ⊆ ⋃ x ∈ Metric.closedBall (0 : Euc 2) 1, Metric.ball x (r x) :=
    fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr_pos x)⟩
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_closedBall (0 : Euc 2) 1).elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    rcases mem_iUnion₂.mp (hs_cov (Metric.mem_closedBall_self zero_le_one)) with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  let sFin : Finset (Euc 2) := hs_fin.toFinset
  have hsFin_ne : sFin.Nonempty := by
    rcases hs_ne with ⟨x, hx⟩; exact ⟨x, hs_fin.mem_toFinset.mpr hx⟩
  let δ : ℝ := (sFin.inf' hsFin_ne r) / 2
  have hδ_pos : 0 < δ := half_pos ((Finset.lt_inf'_iff hsFin_ne).mpr fun x _ => hr_pos x)
  -- Rescale the fiber by `δ`: `E(x, y) = E₁(x, δ • y)`.
  let scale : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2) :=
    { toFun := fun p => (p.1, δ • p.2)
      invFun := fun p => (p.1, δ⁻¹ • p.2)
      left_inv := fun ⟨x, y⟩ => Prod.ext rfl (inv_smul_smul₀ hδ_pos.ne' y)
      right_inv := fun ⟨x, y⟩ => Prod.ext rfl (smul_inv_smul₀ hδ_pos.ne' y)
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => Prod.ext rfl (smul_add δ y₁ y₂)
      map_smul' := fun c ⟨x, y⟩ => Prod.ext rfl (smul_comm δ c y)
      continuous_toFun := continuous_fst.prodMk
        ((continuous_const : Continuous (fun _ : Euc 2 × Euc 2 => δ)).smul continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        ((continuous_const : Continuous (fun _ : Euc 2 × Euc 2 => δ⁻¹)).smul continuous_snd) }
  let E : Euc 2 × Euc 2 → Euc 4 := fun p => g p.1 + δ • ((p.2 0) • ν₀ p.1 + (p.2 1) • ν₁ p.1)
  have hE_eq : E = E₁ ∘ scale := by
    funext ⟨x, y⟩
    change g x + δ • (y 0 • ν₀ x + y 1 • ν₁ x) =
      g x + ((δ • y) 0 • ν₀ x + (δ • y) 1 • ν₁ x)
    simp only [PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
  have hE_smooth : ContDiffOn ℝ ∞ E (Metric.ball (0 : Euc 2) 1 ×ˢ Set.univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => g p.1) (Metric.ball (0 : Euc 2) 1 ×ˢ Set.univ) :=
      (hg_R.mono (Metric.ball_subset_ball hR_gt1.le)).comp contDiffOn_fst (fun _ hp => hp.1)
    have h2 : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => ν₀ p.1) (Metric.ball (0 : Euc 2) 1 ×ˢ Set.univ) :=
      (hν0_sm.mono (Metric.ball_subset_ball hR_gt1.le)).comp contDiffOn_fst (fun _ hp => hp.1)
    have h3 : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => ν₁ p.1) (Metric.ball (0 : Euc 2) 1 ×ˢ Set.univ) :=
      (hν1_sm.mono (Metric.ball_subset_ball hR_gt1.le)).comp contDiffOn_fst (fun _ hp => hp.1)
    have hy0 : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => p.2 0) (Metric.ball (0 : Euc 2) 1 ×ˢ Set.univ) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn
    have hy1 : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => p.2 1) (Metric.ball (0 : Euc 2) 1 ×ˢ Set.univ) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn
    exact h1.add ((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Euc 2 × Euc 2 => δ) _).smul
      ((hy0.smul h2).add (hy1.smul h3)))
  refine ⟨δ, ν₀, ν₁, hδ_pos, hE_smooth, fun x _ => by simp, fun p hp => ?_⟩
  rcases mem_iUnion₂.mp (hs_cov hp.1) with ⟨c, hcs, hpc⟩
  have hδ_lt : δ < r c := by
    have hle : sFin.inf' hsFin_ne r ≤ r c := Finset.inf'_le r (hs_fin.mem_toFinset.mpr hcs)
    dsimp only [δ]; linarith [hr_pos c]
  have hsp_reg : scale p ∈ U_reg := by
    refine hr_sub c (hs_sub hcs) ⟨hpc, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    change ‖δ • p.2‖ < r c
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have hp2 : ‖p.2‖ ≤ 1 := mem_closedBall_zero_iff.mp hp.2
    nlinarith [norm_nonneg p.2]
  have hE1_diff : DifferentiableAt ℝ E₁ (scale p) :=
    (hE₁_c1.contDiffAt (hU₀_open.mem_nhds hsp_reg.1)).differentiableAt one_ne_zero
  have hfd_eq : fderiv ℝ E p = (fderiv ℝ E₁ (scale p)).comp scale.toContinuousLinearMap := by
    rw [hE_eq]
    exact (hE1_diff.hasFDerivAt.comp p scale.hasFDerivAt).fderiv
  rw [hfd_eq]
  exact hsp_reg.2.comp scale.bijective

end GlobalSmoothNormalFrame24

end Poincare4DModern.DiffTop
