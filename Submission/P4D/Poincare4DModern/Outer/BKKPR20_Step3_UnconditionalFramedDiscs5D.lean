import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalDuals5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Unconditional Kink-Framed Inner Whitney Discs (`CInfFramedDisc`)

This module completes the unconditional construction of smooth normally framed immersed inner
Whitney discs `discCInf k : CInfFramedDisc (C.b_int k)` matching a prescribed outer Whitney collar
`C.φ k : Euc4 → M` on `63/64 ≤ ‖u‖ ≤ 1`, avoiding `S_big.ObsAll` on `‖u‖ ≤ 63/64` (hence avoiding
`C.φ l '' thinBox (1/4096)` for all `l ≠ k` and intersecting `C.φ k ∘ thinSuperEllipsoidSphere4D`
in the unique transverse interior point `(0, 1023/1024)`):

1. **Part 1 — Upper-Triangular Winding Invariance, `kinkMap` Tangent/Normal Linear Independence,
   and Punctured-Disc Circle Homotopy**:
   - `windingInt_upperTriangular_pos_eq`: positive-diagonal upper-triangular distortion preserves
     `windingInt`.
   - `kinkTauHat_ne_e0_of_norm_le_three_quarters`, `kinkTauHat_ne_neg_e0_of_ne_zero`,
     `kinkMap_norm_le_of_norm_le_four`, `kinkMap_tangent_lift_linIndep`.
   - `isPreconnected_ball_diff_singleton_2d`, `windingInt_punctured_disk_circle_eq`,
     `windingInt_eq_zero_of_disk_ext_center`.

2. **Part 2 — Exact Single-Kink Insertion (`insert_single_kink_shifts_winding_4d`)**:
   - Straightens `g` identically at a non-double point `u₀ ∈ ball 0 (1/2)` inside the existing
     `CompactSubmanifoldTube T` via `Ψ(a, b, c, d) = T.π (T.Φ (g (u₀ + (a, b))) + c • ν₀ + d • ν₁)`,
     inserts `ε • kinkMap s (ε⁻¹ • (u - u₀))`, and computes the exact `∓2` winding shift via
     the pushed-forward Householder frames `(ηP₀, ηP₁)` and `(ηN₀, ηN₁)` — with ZERO `ε → 0`
     limits and ZERO frame splicing!

3. **Part 3 — Even-Winding Reduction & Unconditional Inner Framed Whitney Disc Builder
   (`exists_zero_winding_immersion_of_even_4d`, `exists_cinfFramedDisc_rel_inward_collar_4d`)**:
   - Iterates `insert_single_kink_shifts_winding_4d` `|m|` times to reduce any even relative normal
     winding `w = 2 * m` to `0`, then invokes `cinfFramedDisc_of_zero_winding_4d` to discharge EVERY
     `disc_*` field of `BKKPR20Step34AnnularGeomData`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Part 1 — Upper-Triangular Winding Invariance, `kinkMap` Linear Independence & Punctured Discs -/

section Part1KinkWindingHelpers

/-- **Upper-Triangular Positive-Diagonal Winding Invariance (`windingInt_upperTriangular_pos_eq`)**:
Multiplying a `2π`-periodic `C¹` unit loop `(c(t), s(t))` by a `2π`-periodic `C¹` upper-triangular
matrix `[[r11(t), r12(t)], [0, r22(t)]]` with `r11(t) > 0, r22(t) > 0` and renormalizing preserves
`windingInt` identically! -/
theorem windingInt_upperTriangular_pos_eq
    {c s r11 r12 r22 : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c) (hs : ContDiff ℝ 1 s)
    (hr11 : ContDiff ℝ 1 r11) (hr12 : ContDiff ℝ 1 r12) (hr22 : ContDiff ℝ 1 r22)
    (hunit : ∀ t, c t ^ 2 + s t ^ 2 = 1)
    (h11_pos : ∀ t, 0 < r11 t) (h22_pos : ∀ t, 0 < r22 t)
    (hc_per : c (2 * Real.pi) = c 0) (hs_per : s (2 * Real.pi) = s 0)
    (hr11_per : r11 (2 * Real.pi) = r11 0) (hr12_per : r12 (2 * Real.pi) = r12 0)
    (hr22_per : r22 (2 * Real.pi) = r22 0) :
    windingInt (fun t =>
      let v : Euc 2 := WithLp.toLp 2 ![r11 t * c t + r12 t * s t, r22 t * s t]
      ‖v‖⁻¹ • v) =
    windingInt (fun t => WithLp.toLp 2 ![c t, s t]) := by
  let vH : ℝ × ℝ → Euc 2 := fun st =>
    let lam := trigClamp01 st.1
    WithLp.toLp 2 ![((1 - lam) + lam * r11 st.2) * c st.2 + (lam * r12 st.2) * s st.2,
                    ((1 - lam) + lam * r22 st.2) * s st.2]
  have hvH_sq_pos : ∀ st : ℝ × ℝ, 0 < vH st 0 ^ 2 + vH st 1 ^ 2 := fun st => by
    obtain ⟨h0, h1⟩ := trigClamp01_mem_Icc st.1
    set lam := trigClamp01 st.1
    have ha : 0 < (1 - lam) + lam * r11 st.2 := by
      by_cases hl : lam = 0
      · rw [hl]; norm_num
      · have hpos := mul_pos (lt_of_le_of_ne h0 (Ne.symm hl)) (h11_pos st.2)
        linarith
    have hd : 0 < (1 - lam) + lam * r22 st.2 := by
      by_cases hl : lam = 0
      · rw [hl]; norm_num
      · have hpos := mul_pos (lt_of_le_of_ne h0 (Ne.symm hl)) (h22_pos st.2)
        linarith
    by_contra hle; push Not at hle
    have h0' : vH st 0 = 0 := by nlinarith [sq_nonneg (vH st 0), sq_nonneg (vH st 1)]
    have h1' : vH st 1 = 0 := by nlinarith [sq_nonneg (vH st 0), sq_nonneg (vH st 1)]
    have hs0 : s st.2 = 0 := by
      have : ((1 - lam) + lam * r22 st.2) * s st.2 = 0 := h1'
      exact (mul_eq_zero.mp this).resolve_left hd.ne'
    have hc0 : c st.2 = 0 := by
      have : ((1 - lam) + lam * r11 st.2) * c st.2 + (lam * r12 st.2) * s st.2 = 0 := h0'
      rw [hs0, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left ha.ne'
    have hu := hunit st.2
    rw [hc0, hs0] at hu; norm_num at hu
  have hvH_c1 : ContDiff ℝ 1 vH := by
    have hlam : ContDiff ℝ 1 (fun st : ℝ × ℝ => trigClamp01 st.1) :=
      (contDiff_trigClamp01.of_le (by simp)).comp contDiff_fst
    have hc' : ContDiff ℝ 1 (fun st : ℝ × ℝ => c st.2) := hc.comp contDiff_snd
    have hs' : ContDiff ℝ 1 (fun st : ℝ × ℝ => s st.2) := hs.comp contDiff_snd
    have h11' : ContDiff ℝ 1 (fun st : ℝ × ℝ => r11 st.2) := hr11.comp contDiff_snd
    have h12' : ContDiff ℝ 1 (fun st : ℝ × ℝ => r12 st.2) := hr12.comp contDiff_snd
    have h22' : ContDiff ℝ 1 (fun st : ℝ × ℝ => r22 st.2) := hr22.comp contDiff_snd
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (((contDiff_const.sub hlam).add (hlam.mul h11')).mul hc').add ((hlam.mul h12').mul hs')
        · exact ((contDiff_const.sub hlam).add (hlam.mul h22')).mul hs')
  let H : ℝ × ℝ → Euc 2 := fun st => (Real.sqrt (vH st 0 ^ 2 + vH st 1 ^ 2))⁻¹ • vH st
  have hH_c1 : ContDiff ℝ 1 H := by
    have h0 : ContDiff ℝ 1 (fun st => vH st 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hvH_c1
    have h1 : ContDiff ℝ 1 (fun st => vH st 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hvH_c1
    have hsq : ContDiff ℝ 1 (fun st => vH st 0 ^ 2 + vH st 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
    have hinv : ContDiff ℝ 1 (fun st => (Real.sqrt (vH st 0 ^ 2 + vH st 1 ^ 2))⁻¹) :=
      (hsq.sqrt fun st => (hvH_sq_pos st).ne').inv fun st => (Real.sqrt_pos.mpr (hvH_sq_pos st)).ne'
    exact hinv.smul hvH_c1
  have hH_unit : ∀ a t, H (a, t) 0 ^ 2 + H (a, t) 1 ^ 2 = 1 := fun a t => by
    have hp := hvH_sq_pos (a, t)
    have hsq : Real.sqrt (vH (a, t) 0 ^ 2 + vH (a, t) 1 ^ 2) ^ 2 = vH (a, t) 0 ^ 2 + vH (a, t) 1 ^ 2 :=
      Real.sq_sqrt hp.le
    have hne : Real.sqrt (vH (a, t) 0 ^ 2 + vH (a, t) 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    change ((Real.sqrt (vH (a, t) 0 ^ 2 + vH (a, t) 1 ^ 2))⁻¹ * vH (a, t) 0) ^ 2 +
      ((Real.sqrt (vH (a, t) 0 ^ 2 + vH (a, t) 1 ^ 2))⁻¹ * vH (a, t) 1) ^ 2 = 1
    field_simp [hne]; linarith
  have hH_per : ∀ a, H (a, 2 * Real.pi) = H (a, 0) := fun a => by
    have hv : vH (a, 2 * Real.pi) = vH (a, 0) := by
      simp only [vH, hc_per, hs_per, hr11_per, hr12_per, hr22_per]
    simp only [H, hv]
  have hH0 : (fun t => H (0, t)) = fun t => WithLp.toLp 2 ![c t, s t] := by
    funext t
    have hv0 : vH (0, t) = WithLp.toLp 2 ![c t, s t] := by
      ext i; fin_cases i <;> simp [vH, trigClamp01_zero]
    simp only [H, hv0, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, hunit t,
      Real.sqrt_one, inv_one, one_smul]
  have hH1 : (fun t => H (1, t)) = fun t =>
      let v : Euc 2 := WithLp.toLp 2 ![r11 t * c t + r12 t * s t, r22 t * s t]
      ‖v‖⁻¹ • v := by
    funext t
    have hv1 : vH (1, t) = WithLp.toLp 2 ![r11 t * c t + r12 t * s t, r22 t * s t] := by
      ext i; fin_cases i <;> simp [vH, trigClamp01_one]
    dsimp only [H]
    rw [hv1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  have hinv := windingInt_homotopy_invariant hH_c1 hH_unit hH_per
  rw [hH0, hH1] at hinv
  exact hinv.symm

/-- On `‖p‖ ≤ 3/4`, `kinkTauHat s p` never equals `(+1, 0, 0)`, so `(houseP1, houseP2)` is `C^∞`
everywhere on `Metric.ball 0 (3/4)`. -/
lemma kinkTauHat_ne_e0_of_norm_le_three_quarters (s : Bool) {p : Euc 2} (hp : ‖p‖ ≤ 3 / 4) :
    1 - kinkTauHat s p 0 ≠ 0 := by
  intro h0
  have hτ0 : kinkTauHat s p 0 = 1 := by linarith
  have hsq := kinkTauHat_norm_sq s p
  rw [hτ0] at hsq
  have hτ1 : kinkTauHat s p 1 = 0 := by nlinarith [sq_nonneg (kinkTauHat s p 1), sq_nonneg (kinkTauHat s p 2)]
  have hτ2 : kinkTauHat s p 2 = 0 := by nlinarith [sq_nonneg (kinkTauHat s p 1), sq_nonneg (kinkTauHat s p 2)]
  have hn_pos : 0 < ‖kinkTau s p‖ := norm_pos_iff.mpr (kinkTau_ne_zero s p)
  have ht0_pos : 0 < kinkTau s p 0 := by
    have : ‖kinkTau s p‖⁻¹ * kinkTau s p 0 = 1 := hτ0
    have : kinkTau s p 0 = ‖kinkTau s p‖ := by
      calc kinkTau s p 0 = ‖kinkTau s p‖ * (‖kinkTau s p‖⁻¹ * kinkTau s p 0) := by field_simp [hn_pos.ne']
        _ = ‖kinkTau s p‖ := by rw [this, mul_one]
    linarith
  have ht2_zero : kinkTau s p 2 = 0 := by
    have : ‖kinkTau s p‖⁻¹ * kinkTau s p 2 = 0 := hτ2
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hn_pos.ne')
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    have h1 : ‖p‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg p]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hγ : kinkGamma (p 1) = 1 := kinkGamma_eq_one_of_sq_le (by nlinarith [sq_nonneg (p 0)])
  have hdW_zero : deriv kinkW (p 0) = 0 := by
    have : kinkGamma (p 1) * deriv kinkW (p 0) = 0 := ht2_zero
    rwa [hγ, one_mul] at this
  have hp0_abs : |p 0| ≤ 3 / 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p 1)]
  have hp0_eq : p 0 = 0 := by
    rcases lt_trichotomy (p 0) 0 with hneg | hzero | hpos
    · have hW_odd : deriv kinkW (-p 0) = -deriv kinkW (p 0) := by
        have hW_cd : ContDiff ℝ ∞ kinkW := (contDiff_const.sub (contDiff_id.pow 2)).mul kinkAlpha_contDiff
        have hd : HasDerivAt kinkW (deriv kinkW (-p 0)) (-p 0) := (hW_cd.differentiable (by simp) (-p 0)).hasDerivAt
        have h1 : HasDerivAt (kinkW ∘ Neg.neg) (deriv kinkW (-p 0) * (-1)) (p 0) :=
          hd.comp (p 0) (hasDerivAt_neg (p 0))
        have hEq : kinkW ∘ Neg.neg = kinkW := funext kinkW_even
        rw [hEq] at h1
        have h2 : deriv kinkW (p 0) = deriv kinkW (-p 0) * (-1) := h1.deriv
        linarith
      have hlt : deriv kinkW (-p 0) < 0 :=
        deriv_kinkW_neg_of_mem_Ioc (by linarith) (by linarith [(abs_le.mp hp0_abs).1])
      linarith
    · exact hzero
    · have hlt : deriv kinkW (p 0) < 0 :=
        deriv_kinkW_neg_of_mem_Ioc hpos (by linarith [(abs_le.mp hp0_abs).2])
      linarith
  have hα0 : 1 / 2 < kinkAlpha 0 := kinkAlpha_gt_half_of_sq_lt_one (by norm_num)
  have ht0_val : kinkTau s p 0 = 1 - 2 * kinkAlpha 0 := by
    simp [kinkTau, hp0_eq, hγ]
  linarith

/-- Away from `0`, `kinkTauHat s p` never equals `(-1, 0, 0)`, so `(houseN1, houseN2)` is `C^∞`
everywhere on `ℝ² \ {0}`. -/
lemma kinkTauHat_ne_neg_e0_of_ne_zero (s : Bool) {p : Euc 2} (hp : p ≠ 0) :
    1 + kinkTauHat s p 0 ≠ 0 := by
  intro h0
  have hτ0 : kinkTauHat s p 0 = -1 := by linarith
  have hsq := kinkTauHat_norm_sq s p
  rw [hτ0] at hsq
  have hτ1 : kinkTauHat s p 1 = 0 := by nlinarith [sq_nonneg (kinkTauHat s p 1), sq_nonneg (kinkTauHat s p 2)]
  have hτ2 : kinkTauHat s p 2 = 0 := by nlinarith [sq_nonneg (kinkTauHat s p 1), sq_nonneg (kinkTauHat s p 2)]
  have hEq : kinkTauHat s p = WithLp.toLp 2 ![-(1 : ℝ), 0, 0] := by
    ext i; fin_cases i
    · exact hτ0
    · exact hτ1
    · exact hτ2
  exact hp (((kinkTau_antipode_and_halfCircle s).1 p).mp hEq)

/-- Smoothness of `kinkTauHat s` everywhere on `Euc 2`. -/
lemma contDiff_kinkTauHat (s : Bool) : ContDiff ℝ ∞ (kinkTauHat s) := by
  have hk_cinf : ContDiff ℝ ∞ (kinkTau s) := by
    have hp0 : ContDiff ℝ ∞ (fun q : Euc 2 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun q : Euc 2 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hα : ContDiff ℝ ∞ (fun q : Euc 2 => kinkAlpha (q 0)) := kinkAlpha_contDiff.comp hp0
    have hdα : ContDiff ℝ ∞ (fun q : Euc 2 => deriv kinkAlpha (q 0)) := kinkAlpha_contDiff.deriv'.comp hp0
    have hγ : ContDiff ℝ ∞ (fun q : Euc 2 => kinkGamma (q 1)) := kinkGamma_contDiff.comp hp1
    have hη : ContDiff ℝ ∞ (fun q : Euc 2 => kinkEta (q 0)) := kinkEta_contDiff.comp hp0
    have hdη : ContDiff ℝ ∞ (fun q : Euc 2 => deriv kinkEta (q 0)) := kinkEta_contDiff.deriv'.comp hp0
    have hW_cd : ContDiff ℝ ∞ kinkW := (contDiff_const.sub (contDiff_id.pow 2)).mul kinkAlpha_contDiff
    have hdW : ContDiff ℝ ∞ (fun q : Euc 2 => deriv kinkW (q 0)) := hW_cd.deriv'.comp hp0
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.sub ((contDiff_const.mul hγ).mul (hα.add (hp0.mul hdα)))
    · exact (((contDiff_const.mul hp1).mul hγ).mul (hη.add (hp0.mul hdη)))
    · exact hγ.mul hdW
  have h0 : ContDiff ℝ ∞ (fun q => kinkTau s q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hk_cinf
  have h1 : ContDiff ℝ ∞ (fun q => kinkTau s q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hk_cinf
  have h2 : ContDiff ℝ ∞ (fun q => kinkTau s q 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hk_cinf
  have hsq : ContDiff ℝ ∞ (fun q => kinkTau s q 0 ^ 2 + kinkTau s q 1 ^ 2 + kinkTau s q 2 ^ 2) :=
    ((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)
  have hpos : ∀ q, 0 < kinkTau s q 0 ^ 2 + kinkTau s q 1 ^ 2 + kinkTau s q 2 ^ 2 := fun q => by
    have h1 := norm_pos_iff.mpr (kinkTau_ne_zero s q)
    have h2 : 0 < ‖kinkTau s q‖ ^ 2 := sq_pos_of_pos h1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hinv : ContDiff ℝ ∞ (fun q => (Real.sqrt (kinkTau s q 0 ^ 2 + kinkTau s q 1 ^ 2 + kinkTau s q 2 ^ 2))⁻¹) :=
    (hsq.sqrt fun q => (hpos q).ne').inv fun q => (Real.sqrt_pos.mpr (hpos q)).ne'
  have hEq : kinkTauHat s =
      fun q => (Real.sqrt (kinkTau s q 0 ^ 2 + kinkTau s q 1 ^ 2 + kinkTau s q 2 ^ 2))⁻¹ • kinkTau s q := by
    funext q; simp only [kinkTauHat, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [hEq]; exact hinv.smul hk_cinf

/-- Uniform Euclidean norm bound `‖kinkMap s p‖ ≤ 17` on `‖p‖ ≤ 4`. -/
lemma kinkMap_norm_le_of_norm_le_four (s : Bool) {p : Euc 2} (hp : ‖p‖ ≤ 4) :
    ‖kinkMap s p‖ ≤ 17 := by
  have hp0 : |p 0| ≤ 4 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p (0 : Fin 2)).trans hp
  have hp1 : |p 1| ≤ 4 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p (1 : Fin 2)).trans hp
  have hα0 := kinkAlpha_nonneg (p 0); have hα1 := kinkAlpha_le_one (p 0)
  have hγ0 := kinkGamma_nonneg (p 1); have hγ1 := kinkGamma_le_one (p 1)
  have hη0 := kinkEta_nonneg (p 0); have hη1 := kinkEta_le_one (p 0)
  have h0_sq : (kinkMap s p 0) ^ 2 ≤ 16 := by
    have hfac : |1 - 2 * kinkAlpha (p 0) * kinkGamma (p 1)| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have ha : |kinkMap s p 0| ≤ 4 := by
      change |p 0 * (1 - 2 * kinkAlpha (p 0) * kinkGamma (p 1))| ≤ 4
      rw [abs_mul]; nlinarith [abs_nonneg (p 0), abs_nonneg (1 - 2 * kinkAlpha (p 0) * kinkGamma (p 1))]
    have h := abs_le.mp ha; nlinarith
  have h1_sq : (kinkMap s p 1) ^ 2 ≤ 16 := by
    change (p 1) ^ 2 ≤ 16; have h := abs_le.mp hp1; nlinarith
  have h2_sq : (kinkMap s p 2) ^ 2 ≤ 256 := by
    have hsig : |signReal s| = 1 := by cases s <;> simp [signReal]
    have ha : |kinkMap s p 2| ≤ 16 := by
      change |signReal s * p 1 * p 0 * kinkEta (p 0) * kinkGamma (p 1)| ≤ 16
      rw [abs_mul, abs_mul, abs_mul, abs_mul, hsig, one_mul, abs_of_nonneg hη0, abs_of_nonneg hγ0]
      have h12 : |p 1| * |p 0| ≤ 16 := by nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
      have h34 : kinkEta (p 0) * kinkGamma (p 1) ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (abs_nonneg (p 1)) (abs_nonneg (p 0)), mul_nonneg hη0 hγ0]
    have h := abs_le.mp ha; nlinarith
  have h3_sq : (kinkMap s p 3) ^ 2 ≤ 1 := by
    change ((1 - p 0 ^ 2) * kinkAlpha (p 0) * kinkGamma (p 1)) ^ 2 ≤ 1
    by_cases hu : 2 ≤ p 0 ^ 2
    · rw [kinkAlpha_eq_zero_of_sq_ge hu]; norm_num
    · push Not at hu
      have h1 : |1 - p 0 ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg (p 0)]⟩
      have ha : |(1 - p 0 ^ 2) * kinkAlpha (p 0) * kinkGamma (p 1)| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hγ0]
        nlinarith [abs_nonneg (1 - p 0 ^ 2), mul_nonneg hα0 hγ0]
      have h := abs_le.mp ha; nlinarith
  have hsq : ‖kinkMap s p‖ ^ 2 ≤ 17 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  nlinarith [norm_nonneg (kinkMap s p)]

/-- Linear lift `Euc 3 →L[ℝ] Euc 4` inserting `0` into coordinate `1`: `(a, b, c) ↦ (a, 0, b, c)`. -/
def lift3to4CLM : Euc 3 →L[ℝ] Euc4 :=
  ({ toFun := fun w => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, w 2]
     map_add' := fun a b => by ext i; fin_cases i <;> simp
     map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 3 →ₗ[ℝ] Euc4).toContinuousLinearMap

@[simp] lemma lift3to4CLM_apply_0 (w : Euc 3) : lift3to4CLM w 0 = w 0 := rfl
@[simp] lemma lift3to4CLM_apply_1 (w : Euc 3) : lift3to4CLM w 1 = 0 := rfl
@[simp] lemma lift3to4CLM_apply_2 (w : Euc 3) : lift3to4CLM w 2 = w 1 := rfl
@[simp] lemma lift3to4CLM_apply_3 (w : Euc 3) : lift3to4CLM w 3 = w 2 := rfl

/-- Exact derivatives of `kinkMap s` along `e₀` and `e₁` (public version for `UnconditionalFramedDiscs5D`). -/
lemma kinkMap_fderiv_e0_e1 (s : Bool) (p : Euc 2) :
    let e0 : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
    let e1 : Euc 2 := EuclideanSpace.single 1 (1 : ℝ)
    fderiv ℝ (kinkMap s) p e0 0 = kinkTau s p 0 ∧
    fderiv ℝ (kinkMap s) p e0 1 = 0 ∧
    fderiv ℝ (kinkMap s) p e0 2 = kinkTau s p 1 ∧
    fderiv ℝ (kinkMap s) p e0 3 = kinkTau s p 2 ∧
    fderiv ℝ (kinkMap s) p e1 1 = 1 := by
  intro e0 e1
  set u := p 0; set v := p 1
  have hdiff := (kinkMap_contDiff s).differentiable (by simp) p
  have hpu : vec2 u v = p := by ext i; fin_cases i <;> simp [vec2, u, v]
  have hcurve0 : HasDerivAt (fun t : ℝ => vec2 t v) e0 u := by
    have hline : (fun t : ℝ => p + (t - u) • e0) = fun t : ℝ => vec2 t v := by
      funext t; ext i; fin_cases i <;> simp [e0, vec2, u, v]
    rw [← hline]
    simpa using (((hasDerivAt_id u).sub_const u).smul_const e0).const_add p
  have hfd0 : HasDerivAt (fun t : ℝ => kinkMap s (vec2 t v)) (fderiv ℝ (kinkMap s) p e0) u := by
    have hc := (hpu ▸ hdiff.hasFDerivAt).comp_hasDerivAt u hcurve0
    rw [hpu] at hc; simpa [Function.comp_def] using hc
  have hcoord0 : ∀ j : Fin 4, HasDerivAt (fun t : ℝ => kinkMap s (vec2 t v) j) (fderiv ℝ (kinkMap s) p e0 j) u :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt u hfd0
  have hcurve1 : HasDerivAt (fun t : ℝ => vec2 u t) e1 v := by
    have hline : (fun t : ℝ => p + (t - v) • e1) = fun t : ℝ => vec2 u t := by
      funext t; ext i; fin_cases i <;> simp [e1, vec2, u, v]
    rw [← hline]
    simpa using (((hasDerivAt_id v).sub_const v).smul_const e1).const_add p
  have hfd1 : HasDerivAt (fun t : ℝ => kinkMap s (vec2 u t)) (fderiv ℝ (kinkMap s) p e1) v := by
    have hc := (hpu ▸ hdiff.hasFDerivAt).comp_hasDerivAt v hcurve1
    rw [hpu] at hc; simpa [Function.comp_def] using hc
  have hcoord1 : HasDerivAt (fun t : ℝ => kinkMap s (vec2 u t) 1) (fderiv ℝ (kinkMap s) p e1 1) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp_hasDerivAt v hfd1
  have hα_d : HasDerivAt kinkAlpha (deriv kinkAlpha u) u := (kinkAlpha_contDiff.differentiable (by simp) u).hasDerivAt
  have hη_d : HasDerivAt kinkEta (deriv kinkEta u) u := (kinkEta_contDiff.differentiable (by simp) u).hasDerivAt
  have hW_d : HasDerivAt kinkW (deriv kinkW u) u :=
    (((contDiff_const.sub (contDiff_id.pow 2)).mul kinkAlpha_contDiff).differentiable (by simp) u).hasDerivAt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h0 : HasDerivAt (fun t : ℝ => kinkMap s (vec2 t v) 0)
        (1 - 2 * kinkGamma v * (kinkAlpha u + u * deriv kinkAlpha u)) u := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - 2 * kinkAlpha t * kinkGamma v)
          (0 - 2 * deriv kinkAlpha u * kinkGamma v) u :=
        (hasDerivAt_const u (1 : ℝ)).fun_sub ((hα_d.const_mul (2 : ℝ)).mul_const (kinkGamma v))
      convert (hasDerivAt_id u).fun_mul hsub using 1
      · funext t; simp [kinkMap, vec2]
      · simp only [id_eq]; ring
    exact (hcoord0 0).unique h0
  · exact (hcoord0 1).unique (by simpa [kinkMap, vec2] using hasDerivAt_const u v)
  · have h2 : HasDerivAt (fun t : ℝ => kinkMap s (vec2 t v) 2)
        (signReal s * v * kinkGamma v * (kinkEta u + u * deriv kinkEta u)) u := by
      convert ((hasDerivAt_id u).fun_mul hη_d).const_mul (signReal s * v * kinkGamma v) using 1
      · funext t; simp [kinkMap, vec2]; ring
      · simp only [id_eq]; ring
    exact (hcoord0 2).unique h2
  · have h3 : HasDerivAt (fun t : ℝ => kinkMap s (vec2 t v) 3) (kinkGamma v * deriv kinkW u) u := by
      convert hW_d.const_mul (kinkGamma v) using 1
      funext t; simp [kinkMap, vec2, kinkW]; ring
    exact (hcoord0 3).unique h3
  · exact hcoord1.unique (by simpa [kinkMap, vec2] using hasDerivAt_id' v)

/-- **Exact Linear Independence of `kinkMap` Tangents + Lifted Orthogonal 3D Frame**:
For any orthonormal pair `(v₁, v₂)` orthogonal to `kinkTauHat s p` in `Euc 3`, no nontrivial
linear combination `c₁ • lift3to4CLM v₁ + c₂ • lift3to4CLM v₂` can lie in `range (fderiv (kinkMap s) p)`! -/
lemma kinkMap_tangent_lift_linIndep (s : Bool) (p : Euc 2) {v₁ v₂ : Euc 3}
    (hv₁_orth : ⟪kinkTauHat s p, v₁⟫ = 0) (hv₂_orth : ⟪kinkTauHat s p, v₂⟫ = 0)
    (hv₁_n : ‖v₁‖ = 1) (hv₂_n : ‖v₂‖ = 1) (hv12 : ⟪v₁, v₂⟫ = 0)
    {c₁ c₂ : ℝ} {h : Euc 2}
    (hEq : c₁ • lift3to4CLM v₁ + c₂ • lift3to4CLM v₂ = fderiv ℝ (kinkMap s) p h) :
    c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨hd00, hd01, hd02, hd03, hd11⟩ := kinkMap_fderiv_e0_e1 s p
  have hh : h = h 0 • EuclideanSpace.single 0 (1 : ℝ) + h 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have h1 : h 1 = 0 := by
    have hc1 := congrArg (fun z : Euc4 => z 1) hEq
    rw [hh, map_add, map_smul, map_smul] at hc1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift3to4CLM_apply_1, mul_zero, add_zero,
      hd01, hd11, mul_one] at hc1
    linarith
  have hvec3 : c₁ • v₁ + c₂ • v₂ = (h 0 * ‖kinkTau s p‖) • kinkTauHat s p := by
    have htau_eq : kinkTau s p = ‖kinkTau s p‖ • kinkTauHat s p := by
      rw [kinkTauHat, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (kinkTau_ne_zero s p)), one_smul]
    rw [hh, h1, zero_smul, add_zero, map_smul] at hEq
    ext i; fin_cases i
    · have hc0 := congrArg (fun z : Euc4 => z 0) hEq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift3to4CLM_apply_0, hd00] at hc0
      have ht := congrArg (fun w : Euc 3 => w 0) htau_eq
      simp only [PiLp.smul_apply, smul_eq_mul] at ht
      change c₁ * v₁ 0 + c₂ * v₂ 0 = (h 0 * ‖kinkTau s p‖) * kinkTauHat s p 0
      rw [hc0, ht]; ring
    · have hc2 := congrArg (fun z : Euc4 => z 2) hEq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift3to4CLM_apply_2, hd02] at hc2
      have ht := congrArg (fun w : Euc 3 => w 1) htau_eq
      simp only [PiLp.smul_apply, smul_eq_mul] at ht
      change c₁ * v₁ 1 + c₂ * v₂ 1 = (h 0 * ‖kinkTau s p‖) * kinkTauHat s p 1
      rw [hc2, ht]; ring
    · have hc3 := congrArg (fun z : Euc4 => z 3) hEq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift3to4CLM_apply_3, hd03] at hc3
      have ht := congrArg (fun w : Euc 3 => w 2) htau_eq
      simp only [PiLp.smul_apply, smul_eq_mul] at ht
      change c₁ * v₁ 2 + c₂ * v₂ 2 = (h 0 * ‖kinkTau s p‖) * kinkTauHat s p 2
      rw [hc3, ht]; ring
  have hc1 : c₁ = 0 := by
    have h0 := congrArg (fun w => ⟪v₁, w⟫) hvec3
    have hv1_t : ⟪v₁, kinkTauHat s p⟫ = 0 := by rw [real_inner_comm]; exact hv₁_orth
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hv₁_n, hv12, hv1_t] at h0
    linarith
  have hc2 : c₂ = 0 := by
    have h0 := congrArg (fun w => ⟪v₂, w⟫) hvec3
    have hv2_t : ⟪v₂, kinkTauHat s p⟫ = 0 := by rw [real_inner_comm]; exact hv₂_orth
    have hv21 : ⟪v₂, v₁⟫ = 0 := by rw [real_inner_comm]; exact hv12
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hv₂_n, hv21, hv2_t] at h0
    linarith
  exact ⟨hc1, hc2⟩

/-- Punctured open 2-ball `Metric.ball (0 : Euc 2) R \ {u₀}` is preconnected! -/
lemma isPreconnected_ball_diff_singleton_2d {R : ℝ} {u₀ : Euc 2}
    (hu₀ : u₀ ∈ Metric.ball (0 : Euc 2) R) :
    IsPreconnected (Metric.ball (0 : Euc 2) R \ {u₀}) := by
  have hmargin : 0 < R - ‖u₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp hu₀)
  let δ : ℝ := (R - ‖u₀‖) / 2
  have hδ_pos : 0 < δ := half_pos hmargin
  let b₀ : Euc 2 := u₀ + WithLp.toLp 2 ![δ, 0]
  have hb₀_mem : b₀ ∈ Metric.ball (0 : Euc 2) R \ {u₀} := by
    refine ⟨mem_ball_zero_iff.mpr ?_, fun hEq => ?_⟩
    · have hnd : ‖(WithLp.toLp 2 ![δ, (0 : ℝ)] : Euc 2)‖ = δ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq hδ_pos.le]
      calc ‖b₀‖ ≤ ‖u₀‖ + ‖(WithLp.toLp 2 ![δ, (0 : ℝ)] : Euc 2)‖ := norm_add_le _ _
        _ = ‖u₀‖ + δ := by rw [hnd]
        _ < R := by dsimp only [δ]; linarith
    · have h0 := congrArg (fun z : Euc 2 => z 0) hEq
      simp only [b₀, PiLp.add_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
      linarith
  have hseg : ∀ {a b : Euc 2}, a ∈ Metric.ball (0 : Euc 2) R → b ∈ Metric.ball (0 : Euc 2) R →
      (∀ t : unitInterval, (1 - (t : ℝ)) • a + (t : ℝ) • b ≠ u₀) →
      JoinedIn (Metric.ball (0 : Euc 2) R \ {u₀}) a b := by
    intro a b ha hb havoid
    refine ⟨{ toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
              continuous_toFun :=
                ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
                  (continuous_subtype_val.smul continuous_const)
              source' := by simp
              target' := by simp }, fun t => ?_⟩
    exact ⟨convex_ball (0 : Euc 2) R ha hb (sub_nonneg.mpr t.2.2) t.2.1 (by ring), havoid t⟩
  have hjoin_b₀ : ∀ x ∈ Metric.ball (0 : Euc 2) R \ {u₀},
      JoinedIn (Metric.ball (0 : Euc 2) R \ {u₀}) x b₀ := fun x hx => by
    by_cases hhit : ∃ t : unitInterval, (1 - (t : ℝ)) • x + (t : ℝ) • b₀ = u₀
    · rcases hhit with ⟨t, ht⟩
      have hx_ne : x ≠ u₀ := hx.2
      have hd_ne : x - u₀ ≠ 0 := sub_ne_zero.mpr hx_ne
      -- Since `(1-t)(x - u₀) + t(b₀ - u₀) = 0` and `b₀ - u₀ = (δ, 0)`, `x - u₀` lies on the x-axis!
      have ht_ne1 : (t : ℝ) ≠ 1 := fun h1 => by
        rw [h1] at ht; simp only [sub_self, zero_smul, one_smul, zero_add] at ht; exact hb₀_mem.2 ht
      have h1mt_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht_ne1)
      have hx1 : (x - u₀) 1 = 0 := by
        have h1 := congrArg (fun z : Euc 2 => z 1) ht
        change (1 - (t : ℝ)) * x 1 + (t : ℝ) * (u₀ 1 + 0) = u₀ 1 at h1
        have h1' : (1 - (t : ℝ)) * (x 1 - u₀ 1) = 0 := by linarith
        exact (mul_eq_zero.mp h1').resolve_left h1mt_pos.ne'
      -- Midpoint `m = u₀ + (0, δ)` has `y`-coord `u₀ 1 + δ ≠ u₀ 1`, avoiding `u₀` on both segments!
      let m : Euc 2 := u₀ + WithLp.toLp 2 ![(0 : ℝ), δ]
      have hm_ball : m ∈ Metric.ball (0 : Euc 2) R := mem_ball_zero_iff.mpr (by
        have hnd : ‖(WithLp.toLp 2 ![(0 : ℝ), δ] : Euc 2)‖ = δ := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq hδ_pos.le]
        calc ‖m‖ ≤ ‖u₀‖ + ‖(WithLp.toLp 2 ![(0 : ℝ), δ] : Euc 2)‖ := norm_add_le _ _
          _ = ‖u₀‖ + δ := by rw [hnd]
          _ < R := by dsimp only [δ]; linarith)
      have hx0_ne : (x - u₀) 0 ≠ 0 := fun h0 => hd_ne (by ext i; fin_cases i; exact h0; exact hx1)
      have hxm : JoinedIn (Metric.ball (0 : Euc 2) R \ {u₀}) x m := hseg hx.1 hm_ball fun s hEq => by
        have h1 := congrArg (fun z : Euc 2 => z 1) hEq
        change (1 - (s : ℝ)) * x 1 + (s : ℝ) * (u₀ 1 + δ) = u₀ 1 at h1
        have hx1' : x 1 = u₀ 1 := sub_eq_zero.mp hx1
        rw [hx1'] at h1
        have hs0 : (s : ℝ) = 0 := by nlinarith
        have h0 := congrArg (fun z : Euc 2 => z 0) hEq
        simp only [hs0, sub_zero, one_smul, zero_smul, add_zero] at h0
        exact hx0_ne (sub_eq_zero.mpr h0)
      have hmb : JoinedIn (Metric.ball (0 : Euc 2) R \ {u₀}) m b₀ := hseg hm_ball hb₀_mem.1 fun s hEq => by
        have h1 := congrArg (fun z : Euc 2 => z 1) hEq
        change (1 - (s : ℝ)) * (u₀ 1 + δ) + (s : ℝ) * (u₀ 1 + 0) = u₀ 1 at h1
        have hs1 : (s : ℝ) = 1 := by nlinarith
        have h0 := congrArg (fun z : Euc 2 => z 0) hEq
        change (1 - (s : ℝ)) * (u₀ 0 + 0) + (s : ℝ) * (u₀ 0 + δ) = u₀ 0 at h0
        rw [hs1] at h0
        linarith [hδ_pos]
      exact hxm.trans hmb
    · push Not at hhit
      exact hseg hx.1 hb₀_mem.1 hhit
  exact (IsPathConnected.isConnected ⟨b₀, hb₀_mem, fun x hx => (hjoin_b₀ x hx).symm⟩).isPreconnected

/-- **Punctured-Disc Circle Winding Invariance (`windingInt_punctured_disk_circle_eq`)**:
If `Q` is `C¹` and unit-norm on `Metric.ball 0 R \ {u₀}` with `0 < r_small` and
`‖u₀‖ + r_small < r_big < R`, then `windingInt` around `‖u‖ = r_big` equals `windingInt` around
`‖u - u₀‖ = r_small`! -/
theorem windingInt_punctured_disk_circle_eq
    {Q : Euc 2 → Euc 2} {u₀ : Euc 2} {R r_small r_big : ℝ}
    (hr_pos : 0 < r_small) (hr_lt : ‖u₀‖ + r_small < r_big) (hbig_lt : r_big < R)
    (hQ : ContDiffOn ℝ 1 Q (Metric.ball (0 : Euc 2) R \ {u₀}))
    (hunit : ∀ u ∈ Metric.ball (0 : Euc 2) R \ {u₀}, Q u 0 ^ 2 + Q u 1 ^ 2 = 1) :
    windingInt (fun t => Q (r_big • euc2Unit t)) =
    windingInt (fun t => Q (u₀ + r_small • euc2Unit t)) := by
  let g : ℝ × ℝ → Euc 2 := fun st =>
    let lam := trigClamp01 st.1
    (1 - lam) • u₀ + ((1 - lam) * r_small + lam * r_big) • euc2Unit st.2
  have hg_c1 : ContDiff ℝ 1 g := by
    have hlam : ContDiff ℝ 1 (fun st : ℝ × ℝ => trigClamp01 st.1) :=
      (contDiff_trigClamp01.of_le (by simp)).comp contDiff_fst
    exact ((contDiff_const.sub hlam).smul contDiff_const).add
      ((((contDiff_const.sub hlam).mul contDiff_const).add (hlam.mul contDiff_const)).smul
        ((contDiff_euc2Unit.of_le (by simp)).comp contDiff_snd))
  have hg_mem : ∀ st : ℝ × ℝ, g st ∈ Metric.ball (0 : Euc 2) R \ {u₀} := fun st => by
    obtain ⟨h0, h1⟩ := trigClamp01_mem_Icc st.1
    set lam := trigClamp01 st.1
    have hrad_pos : 0 < (1 - lam) * r_small + lam * r_big := by nlinarith [norm_nonneg u₀]
    refine ⟨mem_ball_zero_iff.mpr ?_, fun hEq => ?_⟩
    · calc ‖g st‖
          ≤ ‖(1 - lam) • u₀‖ + ‖((1 - lam) * r_small + lam * r_big) • euc2Unit st.2‖ := norm_add_le _ _
        _ = (1 - lam) * ‖u₀‖ + ((1 - lam) * r_small + lam * r_big) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr h1), abs_of_pos hrad_pos, euc2Unit_norm, mul_one]
        _ ≤ r_big := by nlinarith
        _ < R := hbig_lt
    · have hsub : g st - u₀ = ((1 - lam) * r_small + lam * r_big) • euc2Unit st.2 - lam • u₀ := by
        dsimp only [g]; module
      have hzero : ‖g st - u₀‖ = 0 := by rw [hEq, sub_self, norm_zero]
      have hrev := abs_norm_sub_norm_le (((1 - lam) * r_small + lam * r_big) • euc2Unit st.2) (lam • u₀)
      rw [← hsub, hzero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hrad_pos, abs_of_nonneg h0, euc2Unit_norm, mul_one] at hrev
      have hge := (abs_le.mp hrev).2
      nlinarith
  have hH_c1 : ContDiff ℝ 1 (Q ∘ g) := hQ.comp_contDiff hg_c1 hg_mem
  have hper : ∀ a, (Q ∘ g) (a, 2 * Real.pi) = (Q ∘ g) (a, 0) := fun a => by
    have he : euc2Unit (2 * Real.pi) = euc2Unit 0 := by
      ext i; fin_cases i
      · change Real.cos (2 * Real.pi) = Real.cos 0; simp
      · change Real.sin (2 * Real.pi) = Real.sin 0; simp
    simp only [Function.comp_apply, g, he]
  have hinv := windingInt_homotopy_invariant hH_c1 (fun a t => hunit _ (hg_mem (a, t))) hper
  have h0 : (fun t => (Q ∘ g) (0, t)) = fun t => Q (u₀ + r_small • euc2Unit t) := by
    funext t; simp [g, trigClamp01_zero]
  have h1 : (fun t => (Q ∘ g) (1, t)) = fun t => Q (r_big • euc2Unit t) := by
    funext t; simp [g, trigClamp01_one]
  rw [h0, h1] at hinv
  exact hinv.symm

/-- Centered version of `windingInt_eq_zero_of_disk_ext`: if `Q` is `C¹` and unit-norm on
`Metric.ball u₀ R` (`0 < r < R`), then `windingInt (fun t => Q (u₀ + r • euc2Unit t)) = 0`. -/
theorem windingInt_eq_zero_of_disk_ext_center
    {Q : Euc 2 → Euc 2} {u₀ : Euc 2} {r R : ℝ}
    (hr : 0 < r) (hR : r < R)
    (hQ : ContDiffOn ℝ 1 Q (Metric.ball u₀ R))
    (hunit : ∀ u ∈ Metric.ball u₀ R, Q u 0 ^ 2 + Q u 1 ^ 2 = 1) :
    windingInt (fun t => Q (u₀ + r • euc2Unit t)) = 0 := by
  let g : ℝ × ℝ → Euc 2 := fun st => u₀ + (trigClamp01 st.1 * r) • euc2Unit st.2
  have hg_c1 : ContDiff ℝ 1 g :=
    contDiff_const.add
      ((((contDiff_trigClamp01.of_le (by simp)).comp contDiff_fst).mul contDiff_const).smul
        ((contDiff_euc2Unit.of_le (by simp)).comp contDiff_snd))
  have hg_mem : ∀ st : ℝ × ℝ, g st ∈ Metric.ball u₀ R := fun st => by
    obtain ⟨h0, h1⟩ := trigClamp01_mem_Icc st.1
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [g]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, euc2Unit_norm, mul_one,
      abs_of_nonneg (mul_nonneg h0 hr.le)]
    nlinarith
  have hH_c1 : ContDiff ℝ 1 (Q ∘ g) := hQ.comp_contDiff hg_c1 hg_mem
  have hper : ∀ s, (Q ∘ g) (s, 2 * Real.pi) = (Q ∘ g) (s, 0) := fun s => by
    have he : euc2Unit (2 * Real.pi) = euc2Unit 0 := by
      ext i; fin_cases i
      · change Real.cos (2 * Real.pi) = Real.cos 0; simp
      · change Real.sin (2 * Real.pi) = Real.sin 0; simp
    simp only [Function.comp_apply, g, he]
  have hinv := windingInt_homotopy_invariant hH_c1 (fun a t => hunit _ (hg_mem (a, t))) hper
  have h0 : (fun t => (Q ∘ g) (0, t)) = fun _ => Q u₀ := by
    funext t; simp [g, trigClamp01_zero]
  have h1 : (fun t => (Q ∘ g) (1, t)) = fun t => Q (u₀ + r • euc2Unit t) := by
    funext t; simp [g, trigClamp01_one]
  rw [h0, h1] at hinv
  rw [← hinv]
  exact windingInt_const (hunit u₀ (Metric.mem_ball_self (lt_trans hr hR)))

private lemma manNormalProj_eq_of_eventuallyEq
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    {f₁ f₂ : Euc 2 → M} {u : Euc 2}
    (hev : f₁ =ᶠ[𝓝 u] f₂) (v : Euc T.N) :
    manNormalProj T f₁ u v = manNormalProj T f₂ u v := by
  have hgu : f₁ u = f₂ u := hev.self_of_nhds
  have hfd : fderiv ℝ (T.Φ ∘ f₁) u = fderiv ℝ (T.Φ ∘ f₂) u :=
    (show (T.Φ ∘ f₁) =ᶠ[𝓝 u] (T.Φ ∘ f₂) from hev.mono fun x hx => congrArg T.Φ hx).fderiv_eq
  have ht0 : manTan0 (T.Φ ∘ f₁) u = manTan0 (T.Φ ∘ f₂) u := by
    change ‖fderiv ℝ (T.Φ ∘ f₁) u (EuclideanSpace.single 0 1)‖⁻¹ •
        fderiv ℝ (T.Φ ∘ f₁) u (EuclideanSpace.single 0 1) =
      ‖fderiv ℝ (T.Φ ∘ f₂) u (EuclideanSpace.single 0 1)‖⁻¹ •
        fderiv ℝ (T.Φ ∘ f₂) u (EuclideanSpace.single 0 1)
    rw [hfd]
  have hw1 : manTanW1 (T.Φ ∘ f₁) u = manTanW1 (T.Φ ∘ f₂) u := by
    change fderiv ℝ (T.Φ ∘ f₁) u (EuclideanSpace.single 1 1) -
        ⟪manTan0 (T.Φ ∘ f₁) u, fderiv ℝ (T.Φ ∘ f₁) u (EuclideanSpace.single 1 1)⟫ • manTan0 (T.Φ ∘ f₁) u =
      fderiv ℝ (T.Φ ∘ f₂) u (EuclideanSpace.single 1 1) -
        ⟪manTan0 (T.Φ ∘ f₂) u, fderiv ℝ (T.Φ ∘ f₂) u (EuclideanSpace.single 1 1)⟫ • manTan0 (T.Φ ∘ f₂) u
    rw [hfd, ht0]
  have ht1 : manTan1 (T.Φ ∘ f₁) u = manTan1 (T.Φ ∘ f₂) u := by
    change ‖manTanW1 (T.Φ ∘ f₁) u‖⁻¹ • manTanW1 (T.Φ ∘ f₁) u =
      ‖manTanW1 (T.Φ ∘ f₂) u‖⁻¹ • manTanW1 (T.Φ ∘ f₂) u
    rw [hw1]
  change T.P_tan (f₁ u) v - ⟪manTan0 (T.Φ ∘ f₁) u, v⟫ • manTan0 (T.Φ ∘ f₁) u -
      ⟪manTan1 (T.Φ ∘ f₁) u, v⟫ • manTan1 (T.Φ ∘ f₁) u =
    T.P_tan (f₂ u) v - ⟪manTan0 (T.Φ ∘ f₂) u, v⟫ • manTan0 (T.Φ ∘ f₂) u -
      ⟪manTan1 (T.Φ ∘ f₂) u, v⟫ • manTan1 (T.Φ ∘ f₂) u
  rw [hgu, ht0, ht1]

end Part1KinkWindingHelpers

/-! ## Part 2 — Exact Single-Kink Insertion (`insert_single_kink_shifts_winding_4d`) -/

section Part2SingleKinkInsertion

private lemma isOpen_bijective_clm4_fd :
    IsOpen {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L} := by
  have hcont : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
    have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
        fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap) := by
      funext L; exact (LinearMap.det_toMatrix _ L.toLinearMap).symm
    rw [hEq]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have hentry : (fun L : Euc4 →L[ℝ] Euc4 =>
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap i j) =
        fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ j) i := by
      funext L; simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
    rw [hentry]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.basisFun (Fin 4) ℝ j)).continuous
  have hset : {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L} =
      (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) ⁻¹' {t : ℝ | t ≠ 0} := by
    ext L; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det]
    exact (Module.End.isUnit_iff L.toLinearMap).symm
  rw [hset]; exact isOpen_ne.preimage hcont

private lemma bijective_fderiv_chartAt_of_chart_fd
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {E : Euc4 → M} {z : Euc4} (hE : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E z)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hEz : E z ∈ e.source) (hbij : Function.Bijective (fderiv ℝ (e ∘ E) z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) :=
  (bijective_fderiv_iff_chart_4d hE he hEz).mpr hbij

/-- Helper: `C⁰` control-diameter stability on `ClosedD2` (extracting `ε_ctrl > 0`). -/
private lemma exists_c0_control_budget_on_D2_fd
    {M : Type} [MetricSpace M] {r : M → HalfLine} (hr : Continuous r)
    {δ : ControlRadius} {g : Euc 2 → M} (hg_cont : ContinuousOn g ClosedD2)
    (hg_small : HasControlDiameter r δ (g '' ClosedD2)) :
    ∃ ε_ctrl > 0, ∀ g' : Euc 2 → M,
      (∀ u ∈ ClosedD2, dist (g' u) (g u) < ε_ctrl) →
      HasControlDiameter r δ (g' '' ClosedD2) := by
  classical
  let φm : ClosedD2 × ClosedD2 → ℝ := fun q => δ (r (g q.1.1)) - dist (r (g q.1.1)) (r (g q.2.1))
  have hφm_cont : Continuous φm :=
    (δ.continuous_toFun.comp (hr.comp (hg_cont.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q => q.1.2))).sub
      ((hr.comp (hg_cont.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q => q.1.2)).dist
        (hr.comp (hg_cont.comp_continuous (continuous_subtype_val.comp continuous_snd) fun q => q.2.2)))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨q₀, _, hq₀_min⟩ := isCompact_univ.exists_isMinOn
    ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial⟩ hφm_cont.continuousOn
  set m : ℝ := φm q₀
  have hm_pos : 0 < m := sub_pos.mpr (hg_small _ ⟨q₀.1.1, q₀.1.2, rfl⟩ _ ⟨q₀.2.1, q₀.2.2, rfl⟩)
  have hW_open : ∀ y : M, ∃ ρ > 0, (y ∈ g '' ClosedD2 → ∀ w, dist w y < ρ →
      dist (r w) (r y) < m / 6 ∧ |δ (r w) - δ (r y)| < m / 6) := fun y => by
    by_cases hy : y ∈ g '' ClosedD2
    · have h1 : IsOpen {w : M | dist (r w) (r y) < m / 6} := isOpen_lt (hr.dist continuous_const) continuous_const
      have h2 : IsOpen {w : M | |δ (r w) - δ (r y)| < m / 6} :=
        isOpen_lt (continuous_abs.comp ((δ.continuous_toFun.comp hr).sub continuous_const)) continuous_const
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp (h1.inter h2) y
        ⟨by change dist (r y) (r y) < m / 6; rw [dist_self]; positivity,
         by change |δ (r y) - δ (r y)| < m / 6; rw [sub_self, abs_zero]; positivity⟩
      exact ⟨ρ, hρ_pos, fun _ w hw => hρ_sub hw⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
  choose rad hrad_pos hrad_spec using hW_open
  have hg_cpt : IsCompact (g '' ClosedD2) := (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn hg_cont
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hg_cpt.elim_finite_subcover_image
    (fun y _ => Metric.isOpen_ball (x := y) (ε := rad y / 2))
    (fun y hy => mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (half_pos (hrad_pos y))⟩)
  have hs_ne : hs_fin.toFinset.Nonempty := by
    rcases mem_iUnion₂.mp (hs_cov ⟨0, mem_closedBall_self zero_le_one, rfl⟩) with ⟨c, hcs, _⟩
    exact ⟨c, hs_fin.mem_toFinset.mpr hcs⟩
  let ε₁ : ℝ := hs_fin.toFinset.inf' hs_ne fun c => rad c / 2
  have hε₁_pos : 0 < ε₁ := (Finset.lt_inf'_iff hs_ne).mpr fun c _ => half_pos (hrad_pos c)
  refine ⟨ε₁, hε₁_pos, fun g' hg' => ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hpt : ∀ x ∈ ClosedD2, dist (r (g' x)) (r (g x)) < m / 3 ∧
      |δ (r (g' x)) - δ (r (g x))| < m / 3 := fun x hx => by
    rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨c, hcs, hgx⟩
    have hε₁_le : ε₁ ≤ rad c / 2 := Finset.inf'_le (fun c => rad c / 2) (hs_fin.mem_toFinset.mpr hcs)
    have hgx_c : dist (g' x) c < rad c := by
      have htr := dist_triangle (g' x) (g x) c
      have h1 : dist (g' x) (g x) < ε₁ := hg' x hx
      have h2 : dist (g x) c < rad c / 2 := Metric.mem_ball.mp hgx
      linarith
    have hsp := hrad_spec c (hs_sub hcs)
    have h1 := hsp (g x) (lt_trans (Metric.mem_ball.mp hgx) (half_lt_self (hrad_pos c)))
    have h2 := hsp (g' x) hgx_c
    refine ⟨?_, ?_⟩
    · have htr := dist_triangle (r (g' x)) (r c) (r (g x))
      rw [dist_comm (r c) (r (g x))] at htr; linarith [h1.1, h2.1]
    · have htr := abs_add_le (δ (r (g' x)) - δ (r c)) (δ (r c) - δ (r (g x)))
      rw [sub_add_sub_cancel] at htr; rw [abs_sub_comm (δ (r c)) _] at htr; linarith [h1.2, h2.2]
  obtain ⟨hdu, hδu⟩ := hpt u hu; obtain ⟨hdv, _⟩ := hpt v hv
  have hm_le : m ≤ φm (⟨u, hu⟩, ⟨v, hv⟩) := hq₀_min trivial
  have htr1 : dist (r (g' u)) (r (g' v)) ≤
      dist (r (g' u)) (r (g u)) + dist (r (g u)) (r (g v)) + dist (r (g v)) (r (g' v)) := by
    have h1 := dist_triangle (r (g' u)) (r (g u)) (r (g' v))
    have h2 := dist_triangle (r (g u)) (r (g v)) (r (g' v)); linarith
  rw [dist_comm (r (g v)) (r (g' v))] at htr1
  have hδ_lo : δ (r (g u)) - m / 3 < δ (r (g' u)) := by linarith [(abs_lt.mp hδu).1]
  dsimp only [φm] at hm_le; linarith

/-- Helper: Any smooth immersion `g` into `T.U₁` on `ball 0 R_ext` admits a global `C^∞` orthonormal
normal 2-frame `(ν₀, ν₁)` on `ball 0 R_ext` (restricting `exists_manifold_normal_frame_2_4` to a
slightly shrunken or equal ball — wait: for fixed `R_ext`, we apply `exists_manifold_normal_frame_2_4`
to the rescaled immersion `u ↦ g (R_ext • u)` on `ball 0 (R_out / R_ext)`!). -/
lemma exists_global_oriented_normal_frame_on_ball_fd
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_tube : Set M} (T : CompactSubmanifoldTube 4 M K_tube)
    {φ : Euc4 → M}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen)
    (hφ_bij : ∀ z ∈ whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (φ z) ∘ φ) z))
    {g : Euc 2 → M} {U₁ : Set (Euc 2)} {R_ext : ℝ}
    (hU₁_open : IsOpen U₁) (hR_gt1 : 1 < R_ext) (hR_le : R_ext ≤ 33 / 32)
    (hcbR_U₁ : Metric.closedBall (0 : Euc 2) R_ext ⊆ U₁)
    (hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U₁)
    (hg_imm : ∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g u)
    (hg_eq : ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_ext → g u = φ (whitneyInnerCoreEuc4 u))
    (hg_in_U₁ : ∀ u ∈ Metric.closedBall (0 : Euc 2) R_ext, g u ∈ T.U₁) :
    ∃ (ν₀ ν₁ : Euc 2 → Euc T.N),
      ContDiffOn ℝ ∞ ν₀ (Metric.ball (0 : Euc 2) R_ext) ∧
      ContDiffOn ℝ ∞ ν₁ (Metric.ball (0 : Euc 2) R_ext) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) R_ext,
        ‖ν₀ u‖ = 1 ∧ ‖ν₁ u‖ = 1 ∧ ⟪ν₀ u, ν₁ u⟫ = 0 ∧
        T.P_tan (g u) (ν₀ u) = ν₀ u ∧ T.P_tan (g u) (ν₁ u) = ν₁ u ∧
        ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₀ u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₁ u⟫ = 0) ∧
      (∀ u : Euc 2, 63 / 64 < ‖u‖ → ‖u‖ < R_ext →
        ⟪ν₀ u, collarGSNormal0 T g φ u⟫ * ⟪ν₁ u, collarGSNormal1 T g φ u⟫ -
        ⟪ν₁ u, collarGSNormal0 T g φ u⟫ * ⟪ν₀ u, collarGSNormal1 T g φ u⟫ = 1) := by
  classical
  have hR_pos : 0 < R_ext := by linarith
  -- Rescale `g_sc v := g (R_ext • v)` on `U_sc := (R_ext • ·) ⁻¹' (U₁ ∩ g ⁻¹' T.U₁)` containing `closedBall 0 1`!
  let g_sc : Euc 2 → M := fun v => g (R_ext • v)
  let U_sc : Set (Euc 2) := (fun v : Euc 2 => R_ext • v) ⁻¹' (U₁ ∩ g ⁻¹' T.U₁)
  have hU_sc_open : IsOpen U_sc :=
    (hg_sm.continuousOn.isOpen_inter_preimage hU₁_open T.isOpen_U₁).preimage (continuous_id.const_smul R_ext)
  have hD2_Usc : ClosedD2 ⊆ U_sc := fun v hv => by
    have hnorm : ‖R_ext • v‖ ≤ R_ext := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
      nlinarith [mem_closedBall_zero_iff.mp hv]
    have hmem : R_ext • v ∈ Metric.closedBall (0 : Euc 2) R_ext := mem_closedBall_zero_iff.mpr hnorm
    exact ⟨hcbR_U₁ hmem, hg_in_U₁ _ hmem⟩
  have hgsc_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g_sc U_sc :=
    hg_sm.comp (contDiff_id.const_smul R_ext).contMDiff.contMDiffOn fun v hv => hv.1
  have hgsc_imm : ∀ v ∈ U_sc, IsManifoldImmersionAt 2 4 g_sc v := fun v hv => by
    let e := chartAt Euc4 (g (R_ext • v))
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g (R_ext • v))
    have hsrc : g (R_ext • v) ∈ e.source := mem_chart_source Euc4 _
    have hgv_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g (R_ext • v) :=
      hg_sm.contMDiffAt (hU₁_open.mem_nhds hv.1)
    have hgsc_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g_sc v :=
      hgsc_sm.contMDiffAt (hU_sc_open.mem_nhds hv)
    rw [isManifoldImmersionAt_iff_chart hgsc_at he hsrc]
    have heg_cd : ContDiffAt ℝ ∞ (e ∘ g) (R_ext • v) := contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)).comp _ hgv_at)
    have hL : HasFDerivAt (fun x : Euc 2 => R_ext • x) (R_ext • ContinuousLinearMap.id ℝ (Euc 2)) v :=
      (R_ext • ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt
    have hfd : fderiv ℝ (e ∘ g_sc) v =
        (fderiv ℝ (e ∘ g) (R_ext • v)).comp (R_ext • ContinuousLinearMap.id ℝ (Euc 2)) :=
      ((heg_cd.differentiableAt (by simp)).hasFDerivAt.comp v hL).fderiv
    rw [hfd]
    exact ((isManifoldImmersionAt_iff_chart hgv_at he hsrc).mp (hg_imm (R_ext • v) hv.1)).comp
      (fun a b h => smul_right_injective (Euc 2) hR_pos.ne' h)
  -- Construct `T_sub : CompactSubmanifoldTube 4 M (g_sc '' ClosedD2)` reusing EVERY field of `T`!
  let T_sub : CompactSubmanifoldTube 4 M (g_sc '' ClosedD2) :=
    { N := T.N
      Φ := T.Φ
      U₀ := T.U₀
      U₁ := T.U₁
      W := T.W
      π := T.π
      P_tan := T.P_tan
      isOpen_U₀ := T.isOpen_U₀
      isOpen_U₁ := T.isOpen_U₁
      K_subset_U₁ := by rintro _ ⟨v, hv, rfl⟩; exact (hD2_Usc hv).2
      U₁_subset_U₀ := T.U₁_subset_U₀
      isOpen_W := T.isOpen_W
      Φ_U₁_subset_W := T.Φ_U₁_subset_W
      contMDiff_Φ := T.contMDiff_Φ
      injOn_Φ := T.injOn_Φ
      immersion_Φ := T.immersion_Φ
      contMDiffOn_π := T.contMDiffOn_π
      π_mapsTo_U₀ := T.π_mapsTo_U₀
      π_comp_Φ := T.π_comp_Φ
      π_normal_orthog := T.π_normal_orthog
      contMDiffOn_P_tan := T.contMDiffOn_P_tan
      P_tan_eq_chart := T.P_tan_eq_chart
      π_add_normal_eq_self := T.π_add_normal_eq_self }
  obtain ⟨R', μ₀_sc, μ₁_sc, hR'_gt1, _, hμ0_sc_sm, hμ1_sc_sm, hμ_sc_props⟩ :=
    exists_manifold_normal_frame_2_4 hU_sc_open hgsc_sm hgsc_imm hD2_Usc T_sub
  -- Rescale back to `ball 0 R_ext`: `ν_i_raw u := μ_i_sc (R_ext⁻¹ • u)`!
  let ν₀_raw : Euc 2 → Euc T.N := fun u => μ₀_sc (R_ext⁻¹ • u)
  let ν₁_raw : Euc 2 → Euc T.N := fun u => μ₁_sc (R_ext⁻¹ • u)
  have hmaps_sc : ∀ u ∈ Metric.ball (0 : Euc 2) R_ext, R_ext⁻¹ • u ∈ Metric.ball (0 : Euc 2) R' := fun u hu => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR_pos]
    have hu_lt : ‖u‖ < R_ext := mem_ball_zero_iff.mp hu
    have hlt1 : R_ext⁻¹ * ‖u‖ < 1 := by
      rw [inv_mul_lt_iff₀ hR_pos, mul_one]; exact hu_lt
    linarith
  have hν₀_raw_sm : ContDiffOn ℝ ∞ ν₀_raw (Metric.ball (0 : Euc 2) R_ext) :=
    hμ0_sc_sm.comp (contDiff_id.const_smul R_ext⁻¹).contDiffOn hmaps_sc
  have hν₁_raw_sm : ContDiffOn ℝ ∞ ν₁_raw (Metric.ball (0 : Euc 2) R_ext) :=
    hμ1_sc_sm.comp (contDiff_id.const_smul R_ext⁻¹).contDiffOn hmaps_sc
  have hν_raw_props : ∀ u ∈ Metric.ball (0 : Euc 2) R_ext,
      ‖ν₀_raw u‖ = 1 ∧ ‖ν₁_raw u‖ = 1 ∧ ⟪ν₀_raw u, ν₁_raw u⟫ = 0 ∧
      T.P_tan (g u) (ν₀_raw u) = ν₀_raw u ∧ T.P_tan (g u) (ν₁_raw u) = ν₁_raw u ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₀_raw u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₁_raw u⟫ = 0 := by
    intro u hu
    have hsc := hμ_sc_props (R_ext⁻¹ • u) (hmaps_sc u hu)
    have hgu_eq : g_sc (R_ext⁻¹ • u) = g u := by
      dsimp only [g_sc]; rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    have hfd_sc : ∀ h : Euc 2,
        fderiv ℝ (T.Φ ∘ g_sc) (R_ext⁻¹ • u) (R_ext⁻¹ • h) = fderiv ℝ (T.Φ ∘ g) u h := fun h => by
      have hgu_at : ContDiffAt ℝ ∞ (T.Φ ∘ g) u := contMDiffAt_iff_contDiffAt.mp
        ((T.contMDiff_Φ _).comp u (hg_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall hu)))))
      have hL : HasFDerivAt (fun x : Euc 2 => R_ext • x) (R_ext • ContinuousLinearMap.id ℝ (Euc 2)) (R_ext⁻¹ • u) :=
        (R_ext • ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt
      have hmul_u : R_ext • (R_ext⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
      have hcomp := (hmul_u.symm ▸ (hgu_at.differentiableAt (by simp)).hasFDerivAt).comp (R_ext⁻¹ • u) hL
      have hfd_eq : fderiv ℝ (T.Φ ∘ g_sc) (R_ext⁻¹ • u) =
          (fderiv ℝ (T.Φ ∘ g) u).comp (R_ext • ContinuousLinearMap.id ℝ (Euc 2)) := by
        have h1 := hcomp.fderiv
        rw [hmul_u] at h1; exact h1
      rw [hfd_eq, ContinuousLinearMap.comp_apply]
      change fderiv ℝ (T.Φ ∘ g) u (R_ext • (R_ext⁻¹ • h)) = _
      rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    refine ⟨hsc.1, hsc.2.1, hsc.2.2.1, ?_, ?_, fun h => ?_⟩
    · simpa only [hgu_eq] using hsc.2.2.2.1
    · simpa only [hgu_eq] using hsc.2.2.2.2.1
    · rw [← hfd_sc h]; exact hsc.2.2.2.2.2 (R_ext⁻¹ • h)
  -- Orient `(ν₀_raw, ν₁_raw)` on `A_col = {63/64 < ‖u‖ < R_ext}` to match `(collarGSNormal0, collarGSNormal1)`.
  let A_col : Set (Euc 2) := {u | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_ext}
  have hcol := collarGSNormal_props T hφ_sm hφ_bij hR_gt1 hR_le
    (fun u _ hhi => T.U₁_subset_U₀ (hg_in_U₁ u (mem_closedBall_zero_iff.mpr hhi.le)))
    (fun u hlo hhi => hg_eq u hlo.le hhi.le)
  rcases hcol with ⟨_, _, hμ0_sm, hμ1_sm, hcol_pt⟩
  let u_ref : Euc 2 := (127 / 128 : ℝ) • euc2Unit 0
  have huref_norm : ‖u_ref‖ = 127 / 128 := by
    simp [u_ref, norm_smul, euc2Unit_norm]
  have huref_A : u_ref ∈ A_col := ⟨by rw [huref_norm]; norm_num, by rw [huref_norm]; linarith⟩
  let det_raw : Euc 2 → ℝ := fun u =>
    ⟪ν₀_raw u, collarGSNormal0 T g φ u⟫ * ⟪ν₁_raw u, collarGSNormal1 T g φ u⟫ -
    ⟪ν₁_raw u, collarGSNormal0 T g φ u⟫ * ⟪ν₀_raw u, collarGSNormal1 T g φ u⟫
  have hdet_pm : ∀ u ∈ A_col, det_raw u = 1 ∨ det_raw u = -1 := fun u hu => by
    have hc := hcol_pt u hu
    have hgu_at := hg_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (mem_closedBall_zero_iff.mpr hu.2.le)))
    have htr := normalFrame_transition_algebra T hgu_at
      (T.U₁_subset_U₀ (hg_in_U₁ u (mem_closedBall_zero_iff.mpr hu.2.le))) hc.1
      (hν_raw_props u (mem_ball_zero_iff.mpr hu.2))
      ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
       hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2⟩
    exact htr.2.2.2.1
  have hdet_cont : ContinuousOn det_raw A_col := by
    have hA_sub : A_col ⊆ Metric.ball (0 : Euc 2) R_ext := fun u hu => mem_ball_zero_iff.mpr hu.2
    exact (((hν₀_raw_sm.continuousOn.mono hA_sub).inner hμ0_sm.continuousOn).mul
      ((hν₁_raw_sm.continuousOn.mono hA_sub).inner hμ1_sm.continuousOn)).sub
      (((hν₁_raw_sm.continuousOn.mono hA_sub).inner hμ0_sm.continuousOn).mul
      ((hν₀_raw_sm.continuousOn.mono hA_sub).inner hμ1_sm.continuousOn))
  have hA_conn : IsPreconnected A_col := by
    -- Every `u ∈ A_col` connects radially to `(127/128) • (‖u‖⁻¹ • u)` and then along the circle `r = 127/128` to `u_ref`!
    have hjoin : ∀ u ∈ A_col, JoinedIn A_col u u_ref := fun u hu => by
      have hu_pos : 0 < ‖u‖ := lt_trans (by norm_num) hu.1
      let v : Euc 2 := ‖u‖⁻¹ • u
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) hv_norm
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      obtain ⟨θ, hθ⟩ := exists_euc2Unit_eq hv_sq
      have hp1 : JoinedIn A_col u ((127 / 128 : ℝ) • v) := by
        refine ⟨{ toFun := fun t => ((1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * (127 / 128)) • v
                  continuous_toFun := (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                    (continuous_subtype_val.mul continuous_const)).smul continuous_const
                  source' := by simp [v, smul_smul, mul_inv_cancel₀ hu_pos.ne']
                  target' := by simp }, fun t => ?_⟩
        have hrad_lo : 63 / 64 < (1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * (127 / 128) := by
          by_cases ht : (t : ℝ) = 0
          · rw [ht]; linarith [hu.1]
          · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
            nlinarith [t.2.2, hu.1]
        have hrad_hi : (1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * (127 / 128) < R_ext := by
          by_cases ht : (t : ℝ) = 0
          · rw [ht]; linarith [hu.2]
          · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
            nlinarith [t.2.2, hu.2]
        have hrad_pos : 0 < (1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * (127 / 128) := by linarith
        change 63 / 64 < ‖((1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * (127 / 128)) • v‖ ∧
          ‖((1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * (127 / 128)) • v‖ < R_ext
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, hv_norm, mul_one]
        exact ⟨hrad_lo, hrad_hi⟩
      have hp2 : JoinedIn A_col ((127 / 128 : ℝ) • v) u_ref := by
        refine ⟨{ toFun := fun t => (127 / 128 : ℝ) • euc2Unit ((1 - (t : ℝ)) * θ)
                  continuous_toFun := Continuous.const_smul (contDiff_euc2Unit.continuous.comp
                    ((continuous_const.sub continuous_subtype_val).mul continuous_const)) (127 / 128 : ℝ)
                  source' := by simp [hθ]
                  target' := by simp [u_ref] }, fun t => ?_⟩
        change 63 / 64 < ‖(127 / 128 : ℝ) • euc2Unit ((1 - (t : ℝ)) * θ)‖ ∧
          ‖(127 / 128 : ℝ) • euc2Unit ((1 - (t : ℝ)) * θ)‖ < R_ext
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), euc2Unit_norm, mul_one]
        exact ⟨by norm_num, by linarith⟩
      exact hp1.trans hp2
    exact (IsPathConnected.isConnected ⟨u_ref, huref_A, fun u hu => (hjoin u hu).symm⟩).isPreconnected
  let σ : ℝ := if det_raw u_ref = 1 then 1 else -1
  have hσ_pm : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  have hσ_abs : |σ| = 1 := by rcases hσ_pm with h | h <;> simp [h]
  have hσ_det_ref : σ * det_raw u_ref = 1 := by
    rcases hdet_pm u_ref huref_A with h | h <;> simp [σ, h]; norm_num
  let ν₀ : Euc 2 → Euc T.N := ν₀_raw
  let ν₁ : Euc 2 → Euc T.N := fun u => σ • ν₁_raw u
  refine ⟨ν₀, ν₁, hν₀_raw_sm, hν₁_raw_sm.const_smul σ, fun u hu => ?_, fun u hlo hhi => ?_⟩
  · have hr := hν_raw_props u hu
    refine ⟨hr.1, ?_, ?_, hr.2.2.2.1, ?_, fun h => ⟨(hr.2.2.2.2.2 h).1, ?_⟩⟩
    · dsimp only [ν₁]; rw [norm_smul, Real.norm_eq_abs, hσ_abs, hr.2.1, mul_one]
    · dsimp only [ν₁]; rw [inner_smul_right, hr.2.2.1, mul_zero]
    · dsimp only [ν₁]; rw [map_smul, hr.2.2.2.2.1]
    · dsimp only [ν₁]; rw [inner_smul_right, (hr.2.2.2.2.2 h).2, mul_zero]
  · have hdet_eq : ∀ x ∈ A_col, σ * det_raw x = 1 := by
      have him_conn : IsPreconnected ((fun x => σ * det_raw x) '' A_col) :=
        hA_conn.image _ (continuousOn_const.mul hdet_cont)
      intro x hx
      by_contra hne
      have hx_neg : σ * det_raw x = -1 := by
        rcases hσ_pm with h1 | h1 <;> rcases hdet_pm x hx with h2 | h2 <;> simp_all
      have hsub : ((fun y => σ * det_raw y) '' A_col) ⊆ Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) := by
        rintro _ ⟨y, hy, rfl⟩
        rcases hσ_pm with h1 | h1 <;> rcases hdet_pm y hy with h2 | h2 <;>
          [exact Or.inr (by simp [h1, h2]); exact Or.inl (by simp [h1, h2]);
           exact Or.inl (by simp [h1, h2]); exact Or.inr (by simp [h1, h2])]
      have hnot_empty := him_conn (Set.Iio 0) (Set.Ioi 0) isOpen_Iio isOpen_Ioi hsub
        ⟨σ * det_raw x, ⟨x, hx, rfl⟩, by rw [hx_neg]; norm_num⟩
        ⟨σ * det_raw u_ref, ⟨u_ref, huref_A, rfl⟩, by rw [hσ_det_ref]; norm_num⟩
      rcases hnot_empty with ⟨t, _, ht1, ht2⟩
      linarith [show t < 0 from ht1, show 0 < t from ht2]
    have h1 := hdet_eq u ⟨hlo, hhi⟩
    dsimp only [ν₀, ν₁, det_raw] at h1 ⊢
    simp only [inner_smul_left, RCLike.conj_to_real]
    linarith

set_option maxHeartbeats 2400000 in
/-- **Exact Single-Kink Insertion Shifting `windingInt` by `∓2` (`insert_single_kink_shifts_winding_4d`)**:
Given a self-transverse `C^∞` immersion `g` agreeing with `φ ∘ whitneyInnerCoreEuc4` on
`{63/64 ≤ ‖u‖ ≤ R_ext}`, inside a `CompactSubmanifoldTube T`, with an oriented global orthonormal
normal 2-frame `(ν₀, ν₁)` on `ball 0 R_ext`, inserts ONE Whitney kink `kinkMap s` at a non-double
point `u₀ ∈ ball 0 (1/2)`, producing a new self-transverse `C^∞` immersion `g_new` (staying inside
the EXACT SAME `T.U₁`, preserving `K_obs` avoidance, `< δ_half` control diameter, collar agreement,
and finite double points!) together with an oriented global orthonormal normal 2-frame `(ν₀', ν₁')`
whose relative winding shifts by **EXACTLY `-2` (`s = true`) or `+2` (`s = false`)**! -/
theorem insert_single_kink_shifts_winding_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_half : ControlRadius}
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {φ : Euc4 → M}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen)
    (hφ_bij : ∀ z ∈ whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (φ z) ∘ φ) z))
    {U₁ : Set (Euc 2)} {R_ext : ℝ}
    (hU₁_open : IsOpen U₁) (hR_gt1 : 1 < R_ext) (hR_le : R_ext ≤ 33 / 32)
    (hcbR_U₁ : Metric.closedBall (0 : Euc 2) R_ext ⊆ U₁)
    {K_tube : Set M} (T : CompactSubmanifoldTube 4 M K_tube)
    {g : Euc 2 → M}
    (hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U₁)
    (hg_imm : ∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g u)
    (hg_eq : ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_ext → g u = φ (whitneyInnerCoreEuc4 u))
    (hg_avoid : ∀ u : Euc 2, ‖u‖ ≤ 63 / 64 → g u ∉ K_obs)
    (hg_small : HasControlDiameter r δ_half (g '' ClosedD2))
    (hg_in_U₁ : ∀ u ∈ Metric.closedBall (0 : Euc 2) R_ext, g u ∈ T.U₁)
    (hg_trans : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v)
    (hg_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ g p.1.1 = g p.2.1}.Finite)
    {ν₀ ν₁ : Euc 2 → Euc T.N}
    (hν₀_sm : ContDiffOn ℝ ∞ ν₀ (Metric.ball (0 : Euc 2) R_ext))
    (hν₁_sm : ContDiffOn ℝ ∞ ν₁ (Metric.ball (0 : Euc 2) R_ext))
    (hν_props : ∀ u ∈ Metric.ball (0 : Euc 2) R_ext,
      ‖ν₀ u‖ = 1 ∧ ‖ν₁ u‖ = 1 ∧ ⟪ν₀ u, ν₁ u⟫ = 0 ∧
      T.P_tan (g u) (ν₀ u) = ν₀ u ∧ T.P_tan (g u) (ν₁ u) = ν₁ u ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₀ u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₁ u⟫ = 0)
    (hdet_pos : ∀ u : Euc 2, 63 / 64 < ‖u‖ → ‖u‖ < R_ext →
      ⟪ν₀ u, collarGSNormal0 T g φ u⟫ * ⟪ν₁ u, collarGSNormal1 T g φ u⟫ -
      ⟪ν₁ u, collarGSNormal0 T g φ u⟫ * ⟪ν₀ u, collarGSNormal1 T g φ u⟫ = 1)
    (s : Bool) :
    ∃ (g_new : Euc 2 → M) (ν₀' ν₁' : Euc 2 → Euc T.N),
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g_new U₁ ∧
      (∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g_new u) ∧
      (∀ u : Euc 2, 3 / 4 ≤ ‖u‖ → g_new u = g u) ∧
      (∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_ext → g_new u = φ (whitneyInnerCoreEuc4 u)) ∧
      (∀ u : Euc 2, ‖u‖ ≤ 63 / 64 → g_new u ∉ K_obs) ∧
      HasControlDiameter r δ_half (g_new '' ClosedD2) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) R_ext, g_new u ∈ T.U₁) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g_new g_new u v) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ g_new p.1.1 = g_new p.2.1}.Finite ∧
      ContDiffOn ℝ ∞ ν₀' (Metric.ball (0 : Euc 2) R_ext) ∧
      ContDiffOn ℝ ∞ ν₁' (Metric.ball (0 : Euc 2) R_ext) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) R_ext,
        ‖ν₀' u‖ = 1 ∧ ‖ν₁' u‖ = 1 ∧ ⟪ν₀' u, ν₁' u⟫ = 0 ∧
        T.P_tan (g_new u) (ν₀' u) = ν₀' u ∧ T.P_tan (g_new u) (ν₁' u) = ν₁' u ∧
        ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g_new) u h, ν₀' u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g_new) u h, ν₁' u⟫ = 0) ∧
      (∀ u : Euc 2, 63 / 64 < ‖u‖ → ‖u‖ < R_ext →
        ⟪ν₀' u, collarGSNormal0 T g_new φ u⟫ * ⟪ν₁' u, collarGSNormal1 T g_new φ u⟫ -
        ⟪ν₁' u, collarGSNormal0 T g_new φ u⟫ * ⟪ν₀' u, collarGSNormal1 T g_new φ u⟫ = 1) ∧
      windingInt (fun t =>
        WithLp.toLp 2 ![⟪ν₀' ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g_new φ ((127 / 128 : ℝ) • euc2Unit t)⟫,
                        ⟪ν₁' ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g_new φ ((127 / 128 : ℝ) • euc2Unit t)⟫]) =
      windingInt (fun t =>
        WithLp.toLp 2 ![⟪ν₀ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit t)⟫,
                        ⟪ν₁ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit t)⟫]) +
        (if s then -2 else 2) := by
  classical
  -- Step 1: Pick a non-double point `u₀ ∈ Metric.ball 0 (1 / 2)`.
  let S_dp : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ g p.1.1 = g p.2.1}
  have hSdp_fin : S_dp.Finite := hg_fin.image _
  have hu₀_ex : ∃ u₀ ∈ Metric.ball (0 : Euc 2) (1 / 2), u₀ ∉ S_dp := by
    have hinf : (Metric.ball (0 : Euc 2) (1 / 2)).Infinite := by
      have hsub : (fun n : ℕ => WithLp.toLp 2 ![(1 : ℝ) / (n + 3), 0]) '' Set.univ ⊆ Metric.ball (0 : Euc 2) (1 / 2) := by
        rintro _ ⟨n, _, rfl⟩
        rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq (by positivity)]
        rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      refine (Set.infinite_univ.image fun a _ b _ h => ?_).mono hsub
      have h0 := congrArg (fun x : Euc 2 => x 0) h
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
      have h1 : (a : ℝ) + 3 = (b : ℝ) + 3 := inv_injective (by simpa [one_div] using h0)
      exact Nat.cast_injective (show (a : ℝ) = (b : ℝ) by linarith)
    exact (hinf.sdiff hSdp_fin).nonempty
  rcases hu₀_ex with ⟨u₀, hu₀_ball, hu₀_nodp⟩
  have hu₀_norm : ‖u₀‖ < 1 / 2 := mem_ball_zero_iff.mp hu₀_ball
  have hu₀_D2 : u₀ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith)
  have hu₀_R : u₀ ∈ Metric.ball (0 : Euc 2) R_ext := mem_ball_zero_iff.mpr (by linarith)
  have hu₀_U₁ : u₀ ∈ U₁ := hcbR_U₁ (Metric.ball_subset_closedBall hu₀_R)
  have hgu₀_U₁ : g u₀ ∈ T.U₁ := hg_in_U₁ u₀ (Metric.ball_subset_closedBall hu₀_R)
  -- Step 2: Straightening tubular chart `Ψ : Euc4 → M` around `g u₀` with `Ψ (flatPlane v) = g (u₀ + v)`.
  let pL : Euc4 →L[ℝ] Euc 2 :=
    ({ toFun := fun z => WithLp.toLp 2 ![z 0, z 1]
       map_add' := fun a b => by ext i; fin_cases i <;> simp
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc4 →ₗ[ℝ] Euc 2).toContinuousLinearMap
  have hpL_norm : ∀ z : Euc4, ‖pL z‖ ≤ ‖z‖ := fun z => by
    have hsq : ‖pL z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      have h0 : pL z 0 = z 0 := rfl
      have h1 : pL z 1 = z 1 := rfl
      rw [h0, h1]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
    nlinarith [norm_nonneg (pL z), norm_nonneg z]
  let Ψ_amb : Euc4 → Euc T.N := fun z =>
    T.Φ (g (u₀ + pL z)) + z 2 • ν₀ (u₀ + pL z) + z 3 • ν₁ (u₀ + pL z)
  let Ψ : Euc4 → M := fun z => T.π (Ψ_amb z)
  let e₀ := chartAt Euc4 (g u₀)
  have he₀ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u₀)
  have hgu₀_e₀ : g u₀ ∈ e₀.source := mem_chart_source Euc4 (g u₀)
  have hΨamb_cd : ContDiffOn ℝ ∞ Ψ_amb (Metric.ball (0 : Euc4) (1 / 4)) := by
    have hmap : ∀ z ∈ Metric.ball (0 : Euc4) (1 / 4), u₀ + pL z ∈ Metric.ball (0 : Euc 2) R_ext := fun z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      have h1 : ‖u₀ + pL z‖ ≤ ‖u₀‖ + ‖pL z‖ := norm_add_le _ _
      linarith [hpL_norm z]
    have hΦg_sm : ContDiffOn ℝ ∞ (T.Φ ∘ g) (Metric.ball (0 : Euc 2) R_ext) :=
      contMDiffOn_iff_contDiffOn.mp (T.contMDiff_Φ.comp_contMDiffOn
        (hg_sm.mono (Metric.ball_subset_closedBall.trans hcbR_U₁)))
    have haff : ContDiff ℝ ∞ (fun z : Euc4 => u₀ + pL z) := contDiff_const.add pL.contDiff
    have h0 : ContDiffOn ℝ ∞ (fun z : Euc4 => T.Φ (g (u₀ + pL z))) (Metric.ball (0 : Euc4) (1 / 4)) :=
      hΦg_sm.comp haff.contDiffOn hmap
    have h1 : ContDiffOn ℝ ∞ (fun z : Euc4 => z 2 • ν₀ (u₀ + pL z)) (Metric.ball (0 : Euc4) (1 / 4)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffOn).smul (hν₀_sm.comp haff.contDiffOn hmap)
    have h2 : ContDiffOn ℝ ∞ (fun z : Euc4 => z 3 • ν₁ (u₀ + pL z)) (Metric.ball (0 : Euc4) (1 / 4)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffOn).smul (hν₁_sm.comp haff.contDiffOn hmap)
    exact (h0.add h1).add h2
  -- Derivative of `Ψ_amb` at any flat point `(v 0, v 1, 0, 0)` with `‖v‖ < 1/4`!
  have hΨamb_flat_fd : ∀ (v : Euc 2), ‖v‖ < 1 / 4 →
      HasFDerivAt Ψ_amb
        ((fderiv ℝ (T.Φ ∘ g) (u₀ + v)).comp pL +
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (ν₀ (u₀ + v)) +
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (ν₁ (u₀ + v)))
        (flatPlane v) := by
    intro v hv
    have huv_R : u₀ + v ∈ Metric.ball (0 : Euc 2) R_ext := mem_ball_zero_iff.mpr (by
      have := norm_add_le u₀ v; linarith)
    have hpl_fv : pL (flatPlane v) = v := by ext i; fin_cases i <;> rfl
    have hfv2 : flatPlane v 2 = 0 := rfl
    have hfv3 : flatPlane v 3 = 0 := rfl
    have haff_fd : HasFDerivAt (fun z : Euc4 => u₀ + pL z) pL (flatPlane v) :=
      (pL.hasFDerivAt (x := flatPlane v)).const_add u₀
    have hΦg_at : DifferentiableAt ℝ (T.Φ ∘ g) (u₀ + v) :=
      (contMDiffAt_iff_contDiffAt.mp ((T.contMDiff_Φ _).comp (u₀ + v)
        (hg_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall huv_R)))))).differentiableAt (by simp)
    have h0_fd : HasFDerivAt (fun z : Euc4 => T.Φ (g (u₀ + pL z)))
        ((fderiv ℝ (T.Φ ∘ g) (u₀ + v)).comp pL) (flatPlane v) := by
      have hc := (hpl_fv.symm ▸ hΦg_at.hasFDerivAt).comp (flatPlane v) haff_fd
      rwa [hpl_fv] at hc
    have hν0_at : DifferentiableAt ℝ (fun z : Euc4 => ν₀ (u₀ + pL z)) (flatPlane v) :=
      ((hpl_fv.symm ▸ hν₀_sm.contDiffAt (Metric.isOpen_ball.mem_nhds huv_R)).comp (flatPlane v)
        (contDiff_const.add pL.contDiff).contDiffAt).differentiableAt (by simp)
    have hν1_at : DifferentiableAt ℝ (fun z : Euc4 => ν₁ (u₀ + pL z)) (flatPlane v) :=
      ((hpl_fv.symm ▸ hν₁_sm.contDiffAt (Metric.isOpen_ball.mem_nhds huv_R)).comp (flatPlane v)
        (contDiff_const.add pL.contDiff).contDiffAt).differentiableAt (by simp)
    have h1_fd : HasFDerivAt (fun z : Euc4 => z 2 • ν₀ (u₀ + pL z))
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (ν₀ (u₀ + v))) (flatPlane v) := by
      have hm := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt (x := flatPlane v) |>.smul hν0_at.hasFDerivAt
      refine hm.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      change (flatPlane v 2) • fderiv ℝ (fun z => ν₀ (u₀ + pL z)) (flatPlane v) w +
          w 2 • ν₀ (u₀ + pL (flatPlane v)) = w 2 • ν₀ (u₀ + v)
      rw [hfv2, hpl_fv, zero_smul, zero_add]
    have h2_fd : HasFDerivAt (fun z : Euc4 => z 3 • ν₁ (u₀ + pL z))
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (ν₁ (u₀ + v))) (flatPlane v) := by
      have hm := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt (x := flatPlane v) |>.smul hν1_at.hasFDerivAt
      refine hm.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      change (flatPlane v 3) • fderiv ℝ (fun z => ν₁ (u₀ + pL z)) (flatPlane v) w +
          w 3 • ν₁ (u₀ + pL (flatPlane v)) = w 3 • ν₁ (u₀ + v)
      rw [hfv3, hpl_fv, zero_smul, zero_add]
    exact (h0_fd.add h1_fd).add h2_fd
  have hΨamb_0 : Ψ_amb 0 = T.Φ (g u₀) := by
    have hpl0 : pL 0 = 0 := map_zero pL
    simp [Ψ_amb, hpl0]
  have hΨ_0 : Ψ 0 = g u₀ := by dsimp only [Ψ]; rw [hΨamb_0, T.π_comp_Φ _ hgu₀_U₁]
  -- Open neighborhood `U_Ψ ⊆ ball 0 (1/4)` where `Ψ_amb z ∈ T.W`, `Ψ z ∈ T.U₁ ∩ e₀.source`.
  let U_Ψ : Set Euc4 := Metric.ball (0 : Euc4) (1 / 4) ∩ Ψ_amb ⁻¹' (T.W ∩ T.π ⁻¹' (T.U₁ ∩ e₀.source))
  have hUΨ_open : IsOpen U_Ψ := by
    have hW_sub : IsOpen (T.W ∩ T.π ⁻¹' (T.U₁ ∩ e₀.source)) :=
      T.contMDiffOn_π.continuousOn.isOpen_inter_preimage T.isOpen_W (T.isOpen_U₁.inter e₀.open_source)
    exact hΨamb_cd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hW_sub
  have h0_UΨ : (0 : Euc4) ∈ U_Ψ :=
    ⟨Metric.mem_ball_self (by norm_num),
     by change Ψ_amb 0 ∈ T.W ∧ Ψ 0 ∈ T.U₁ ∩ e₀.source
        rw [hΨamb_0, hΨ_0]; exact ⟨T.Φ_U₁_subset_W ⟨g u₀, hgu₀_U₁, rfl⟩, hgu₀_U₁, hgu₀_e₀⟩⟩
  have hΨ_md : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ :=
    T.contMDiffOn_π.comp (contMDiffOn_iff_contDiffOn.mpr (hΨamb_cd.mono (by exact fun _ hz => hz.1))) fun _ hz => hz.2.1
  have he₀Ψ_cd : ContDiffOn ℝ ∞ (e₀ ∘ Ψ) U_Ψ := contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_of_mem_maximalAtlas he₀).comp hΨ_md fun _ hz => hz.2.2.2)
  -- Compute `fderiv ℝ (T.Φ ∘ Ψ) (flatPlane v)` for `‖v‖ < 1/4` with `flatPlane v ∈ U_Ψ`!
  have hΦΨ_flat_fd : ∀ (v : Euc 2), ‖v‖ < 1 / 4 →
      HasFDerivAt (T.Φ ∘ Ψ)
        ((fderiv ℝ (T.Φ ∘ g) (u₀ + v)).comp pL +
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (ν₀ (u₀ + v)) +
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (ν₁ (u₀ + v)))
        (flatPlane v) := by
    intro v hv
    have huv_R : u₀ + v ∈ Metric.ball (0 : Euc 2) R_ext := mem_ball_zero_iff.mpr (by
      have := norm_add_le u₀ v; linarith)
    have huv_U₁ : g (u₀ + v) ∈ T.U₁ := hg_in_U₁ (u₀ + v) (Metric.ball_subset_closedBall huv_R)
    have hpl_fv : pL (flatPlane v) = v := by ext i; fin_cases i <;> rfl
    have hΨamb_fv : Ψ_amb (flatPlane v) = T.Φ (g (u₀ + v)) := by
      have h2 : flatPlane v 2 = 0 := rfl
      have h3 : flatPlane v 3 = 0 := rfl
      simp [Ψ_amb, hpl_fv, h2, h3]
    have hΦπ_at : ContDiffAt ℝ ∞ (T.Φ ∘ T.π) (T.Φ (g (u₀ + v))) := contMDiffAt_iff_contDiffAt.mp
      ((T.contMDiff_Φ _).comp _ (T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds (T.Φ_U₁_subset_W ⟨_, huv_U₁, rfl⟩))))
    have hΦπ_fd : HasFDerivAt (T.Φ ∘ T.π) (T.P_tan (g (u₀ + v))) (Ψ_amb (flatPlane v)) := by
      rw [hΨamb_fv, ← fderiv_tube_Phi_pi T huv_U₁]
      exact (hΦπ_at.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hΦπ_fd.comp (flatPlane v) (hΨamb_flat_fd v hv)
    refine hcomp.congr_fderiv ?_
    have hguv_at := hg_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall huv_R)))
    have hνuv := hν_props (u₀ + v) huv_R
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      tube_P_tan_fderiv_comp T hguv_at (T.U₁_subset_U₀ huv_U₁), hνuv.2.2.2.1, hνuv.2.2.2.2.1]
  -- Bijectivity of `fderiv ℝ (e₀ ∘ Ψ) 0`!
  have he₀Ψ_bij0 : Function.Bijective (fderiv ℝ (e₀ ∘ Ψ) 0) := by
    suffices hinj : Function.Injective (fderiv ℝ (e₀ ∘ Ψ) 0) by
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have h0_flat : (0 : Euc4) = flatPlane 0 := by ext i; fin_cases i <;> rfl
    have hΦΨ_fd0 := h0_flat ▸ hΦΨ_flat_fd 0 (by rw [norm_zero]; norm_num)
    have hΦΨ_inj0 : Function.Injective (fderiv ℝ (T.Φ ∘ Ψ) 0) := by
      rw [hΦΨ_fd0.fderiv]
      intro a b hab
      have h0 : (fderiv ℝ (T.Φ ∘ g) (u₀ + 0)) (pL (a - b)) + (a - b) 2 • ν₀ (u₀ + 0) + (a - b) 3 • ν₁ (u₀ + 0) = 0 := by
        have hsub := sub_eq_zero.mpr hab
        change ((fderiv ℝ (T.Φ ∘ g) (u₀ + 0)) (pL a) + a 2 • ν₀ (u₀ + 0) + a 3 • ν₁ (u₀ + 0)) -
          ((fderiv ℝ (T.Φ ∘ g) (u₀ + 0)) (pL b) + b 2 • ν₀ (u₀ + 0) + b 3 • ν₁ (u₀ + 0)) = 0 at hsub
        rw [map_sub, map_sub, PiLp.sub_apply, PiLp.sub_apply, sub_smul, sub_smul, ← hsub]
        abel
      rw [add_zero] at h0
      have hν0 := hν_props u₀ hu₀_R
      have ha2 : (a - b) 2 = 0 := by
        have hi := congrArg (fun z => ⟪z, ν₀ u₀⟫) h0
        have h10 : ⟪ν₁ u₀, ν₀ u₀⟫ = 0 := by rw [real_inner_comm]; exact hν0.2.2.1
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
          (hν0.2.2.2.2.2 _).1, real_inner_self_eq_norm_sq, hν0.1, h10] at hi
        linarith
      have ha3 : (a - b) 3 = 0 := by
        have hi := congrArg (fun z => ⟪z, ν₁ u₀⟫) h0
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
          (hν0.2.2.2.2.2 _).2, real_inner_self_eq_norm_sq, hν0.2.1, hν0.2.2.1] at hi
        linarith
      rw [ha2, ha3, zero_smul, zero_smul, add_zero, add_zero] at h0
      have hΦg_inj : Function.Injective (fderiv ℝ (T.Φ ∘ g) u₀) := by
        have hgu_at := hg_sm.contMDiffAt (hU₁_open.mem_nhds hu₀_U₁)
        have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e₀.symm) (e₀ (g u₀)) := contMDiffAt_iff_contDiffAt.mp
          ((T.contMDiff_Φ _).comp _ ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
            (e₀.open_target.mem_nhds (e₀.map_source hgu₀_e₀))))
        have heg_cd : ContDiffAt ℝ ∞ (e₀ ∘ g) u₀ := contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hgu₀_e₀)).comp u₀ hgu_at)
        have hev : (T.Φ ∘ g) =ᶠ[𝓝 u₀] (T.Φ ∘ e₀.symm) ∘ (e₀ ∘ g) := by
          filter_upwards [hgu_at.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds hgu₀_e₀)] with z hz
          change T.Φ (g z) = T.Φ (e₀.symm (e₀ (g z))); rw [e₀.left_inv hz]
        rw [hev.fderiv_eq, ((hΦe_cd.differentiableAt (by simp)).hasFDerivAt.comp u₀
          (heg_cd.differentiableAt (by simp)).hasFDerivAt).fderiv]
        exact (T.immersion_Φ (g u₀) (T.U₁_subset_U₀ hgu₀_U₁) e₀ he₀ hgu₀_e₀).comp
          ((isManifoldImmersionAt_iff_chart hgu_at he₀ hgu₀_e₀).mp (hg_imm u₀ hu₀_U₁))
      have hpL0 : pL (a - b) = 0 := hΦg_inj (h0.trans (map_zero _).symm)
      have ha0 : (a - b) 0 = 0 := congrArg (fun x : Euc 2 => x 0) hpL0
      have ha1 : (a - b) 1 = 0 := congrArg (fun x : Euc 2 => x 1) hpL0
      exact sub_eq_zero.mp (by ext i; fin_cases i <;> assumption)
    -- Factor `T.Φ ∘ Ψ = (T.Φ ∘ e₀.symm) ∘ (e₀ ∘ Ψ)` near `0`:
    have hev : (T.Φ ∘ Ψ) =ᶠ[𝓝 (0 : Euc4)] (T.Φ ∘ e₀.symm) ∘ (e₀ ∘ Ψ) := by
      filter_upwards [hUΨ_open.mem_nhds h0_UΨ] with z hz
      change T.Φ (Ψ z) = T.Φ (e₀.symm (e₀ (Ψ z))); rw [e₀.left_inv hz.2.2.2]
    have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e₀.symm) (e₀ (g u₀)) := contMDiffAt_iff_contDiffAt.mp
      ((T.contMDiff_Φ _).comp _ ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
        (e₀.open_target.mem_nhds (e₀.map_source hgu₀_e₀))))
    have hcomp := (hΨ_0.symm ▸ (hΦe_cd.differentiableAt (by simp)).hasFDerivAt).comp (0 : Euc4)
      ((he₀Ψ_cd.contDiffAt (hUΨ_open.mem_nhds h0_UΨ)).differentiableAt (by simp)).hasFDerivAt
    have hfd_eq : fderiv ℝ (T.Φ ∘ Ψ) 0 =
        (fderiv ℝ (T.Φ ∘ e₀.symm) (e₀ (Ψ 0))).comp (fderiv ℝ (e₀ ∘ Ψ) 0) :=
      hev.fderiv_eq.trans hcomp.fderiv
    rw [hfd_eq] at hΦΨ_inj0
    exact Function.Injective.of_comp hΦΨ_inj0
  -- Step 3: Apply IFT on `e₀ ∘ Ψ` at `0` to get `0 < ρ₀ < 1/4` with `ball 0 ρ₀ ⊆ U_Ψ`, injective `Ψ`, bijective `fderiv`!
  let L₀ : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e₀ ∘ Ψ) 0)
    (LinearMap.ker_eq_bot.mpr he₀Ψ_bij0.1) (LinearMap.range_eq_top.mpr he₀Ψ_bij0.2)
  have hstrict0 : HasStrictFDerivAt (e₀ ∘ Ψ) (L₀ : Euc4 →L[ℝ] Euc4) 0 :=
    (he₀Ψ_cd.contDiffAt (hUΨ_open.mem_nhds h0_UΨ)).hasStrictFDerivAt_fderiv (by simp)
  let hloc := hstrict0.toOpenPartialHomeomorph (e₀ ∘ Ψ)
  have h0_loc : (0 : Euc4) ∈ hloc.source := hstrict0.mem_toOpenPartialHomeomorph_source
  have hbij_open : IsOpen (U_Ψ ∩ (fderiv ℝ (e₀ ∘ Ψ)) ⁻¹' {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L}) :=
    (he₀Ψ_cd.fderiv_of_isOpen hUΨ_open (m := ∞) (by simp)).continuousOn.isOpen_inter_preimage hUΨ_open isOpen_bijective_clm4_fd
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp
    ((hloc.open_source.inter hbij_open).inter (Metric.isOpen_ball (x := (0 : Euc4)) (ε := 1 / 4)))
    0 ⟨⟨h0_loc, h0_UΨ, he₀Ψ_bij0⟩, Metric.mem_ball_self (by norm_num)⟩
  have hρ₀_lt : ρ₀ ≤ 1 / 4 := by
    by_contra hgt; push Not at hgt
    have hmem : WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 0, 0] ∈ Metric.ball (0 : Euc4) ρ₀ := by
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_four]; simp; linarith
    have hlt := mem_ball_zero_iff.mp (hρ₀_sub hmem).2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four] at hlt; simp at hlt
  have hΨ_inj : Set.InjOn Ψ (Metric.ball (0 : Euc4) ρ₀) := fun z₁ hz₁ z₂ hz₂ hEq =>
    hloc.injOn (hρ₀_sub hz₁).1.1 (hρ₀_sub hz₂).1.1 (congrArg e₀ hEq)
  have hΨ_bij : ∀ z ∈ Metric.ball (0 : Euc4) ρ₀,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z) := fun z hz =>
    bijective_fderiv_chartAt_of_chart_fd (hΨ_md.contMDiffAt (hUΨ_open.mem_nhds (hρ₀_sub hz).1.2.1))
      he₀ (hρ₀_sub hz).1.2.1.2.2.2 (hρ₀_sub hz).1.2.2
  -- Step 4: Shrink `0 < ρ₁ ≤ ρ₀` so `Ψ '' ball 0 ρ₁` avoids `C := g '' (ClosedD2 \ ball u₀ (ρ₀ / 2))`,
  -- avoids `K_obs`, and stays within `< ε_ctrl / 2` of `g u₀`!
  obtain ⟨ε_ctrl, hεctrl_pos, hεctrl_spec⟩ :=
    exists_c0_control_budget_on_D2_fd hr (hg_sm.continuousOn.mono ((Metric.closedBall_subset_closedBall hR_gt1.le).trans hcbR_U₁)) hg_small
  let C_out : Set M := g '' (ClosedD2 \ Metric.ball u₀ (ρ₀ / 2))
  have hCout_cl : IsClosed C_out :=
    ((isCompact_closedBall (0 : Euc 2) 1).diff Metric.isOpen_ball |>.image_of_continuousOn
      (hg_sm.continuousOn.mono (Set.diff_subset.trans ((Metric.closedBall_subset_closedBall hR_gt1.le).trans hcbR_U₁)))).isClosed
  have hgu₀_not_Cout : g u₀ ∉ C_out := by
    rintro ⟨v, ⟨hvD2, hv_out⟩, hgv⟩
    have hv_ne : v ≠ u₀ := fun h => hv_out (h ▸ Metric.mem_ball_self (half_pos hρ₀_pos))
    exact hu₀_nodp ⟨(⟨u₀, hu₀_D2⟩, ⟨v, hvD2⟩), ⟨fun h => hv_ne (congrArg Subtype.val h).symm, hgv.symm⟩, rfl⟩
  have hgu₀_not_K : g u₀ ∉ K_obs := hg_avoid u₀ (by linarith)
  have hΨ_cont0 : ContinuousAt Ψ 0 :=
    (hΨ_md.continuousOn.continuousAt (hUΨ_open.mem_nhds h0_UΨ))
  have hg_cont_u₀ : ContinuousAt g u₀ := hg_sm.continuousOn.continuousAt (hU₁_open.mem_nhds hu₀_U₁)
  have hgood_nhds : {z : Euc4 | z ∈ Metric.ball (0 : Euc4) ρ₀ ∧ Ψ z ∉ C_out ∧ Ψ z ∉ K_obs ∧
      dist (Ψ z) (g u₀) < ε_ctrl / 2} ∈ 𝓝 (0 : Euc4) := by
    have h₁ : Metric.ball (0 : Euc4) ρ₀ ∈ 𝓝 (0 : Euc4) := Metric.ball_mem_nhds _ hρ₀_pos
    have h₂ : Ψ ⁻¹' C_outᶜ ∈ 𝓝 (0 : Euc4) :=
      hΨ_cont0.preimage_mem_nhds (hCout_cl.isOpen_compl.mem_nhds (hΨ_0.symm ▸ hgu₀_not_Cout))
    have h₃ : Ψ ⁻¹' K_obsᶜ ∈ 𝓝 (0 : Euc4) :=
      hΨ_cont0.preimage_mem_nhds (hK_obs.isOpen_compl.mem_nhds (hΨ_0.symm ▸ hgu₀_not_K))
    have h₄ : Ψ ⁻¹' Metric.ball (g u₀) (ε_ctrl / 2) ∈ 𝓝 (0 : Euc4) :=
      hΨ_cont0.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, hΨ_0, dist_self]; exact half_pos hεctrl_pos))
    filter_upwards [h₁, h₂, h₃, h₄] with z hz₁ hz₂ hz₃ hz₄
    exact ⟨hz₁, hz₂, hz₃, hz₄⟩
  obtain ⟨ρ₁a, hρ₁a_pos, hρ₁a_sub⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  obtain ⟨ρ₁b, hρ₁b_pos, hρ₁b_sub⟩ := Metric.mem_nhds_iff.mp
    (hg_cont_u₀.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_self]; exact half_pos hεctrl_pos)))
  let ρ₁ : ℝ := min ρ₁a (min ρ₁b ρ₀)
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ₁a_pos (lt_min hρ₁b_pos hρ₀_pos)
  have hρ₁_le_ρ₀ : ρ₁ ≤ ρ₀ := (min_le_right _ _).trans (min_le_right _ _)
  let ε : ℝ := ρ₁ / 100
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  -- Step 5: Define `g_new` by substituting `ε • kinkMap s (ε⁻¹ • (u - u₀))` inside `ball u₀ (4 * ε)`!
  let g_new : Euc 2 → M := fun u =>
    if ‖u - u₀‖ < 4 * ε then Ψ (ε • kinkMap s (ε⁻¹ • (u - u₀))) else g u
  have h4ε_lt_ρ₁ : 4 * ε < ρ₁ := by dsimp only [ε]; linarith
  have h4ε_lt_half_ρ₀ : 4 * ε < ρ₀ / 2 := by dsimp only [ε]; linarith
  have hkink_in_ρ₁ : ∀ u : Euc 2, ‖u - u₀‖ < 4 * ε →
      ε • kinkMap s (ε⁻¹ • (u - u₀)) ∈ Metric.ball (0 : Euc4) ρ₁ := fun u hu => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hp_le4 : ‖ε⁻¹ • (u - u₀)‖ ≤ 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, inv_mul_le_iff₀ hε_pos]
      linarith
    have hkn := kinkMap_norm_le_of_norm_le_four s hp_le4
    dsimp only [ε] at hkn ⊢; nlinarith
  have hkink_in_ρ₀ : ∀ u : Euc 2, ‖u - u₀‖ < 4 * ε →
      ε • kinkMap s (ε⁻¹ • (u - u₀)) ∈ Metric.ball (0 : Euc4) ρ₀ := fun u hu =>
    Metric.ball_subset_ball hρ₁_le_ρ₀ (hkink_in_ρ₁ u hu)
  have hΨ_flat : ∀ u : Euc 2, ‖u - u₀‖ < ρ₀ → Ψ (flatPlane (u - u₀)) = g u := fun u hu => by
    have hpl : pL (flatPlane (u - u₀)) = u - u₀ := by ext i; fin_cases i <;> rfl
    have h2 : flatPlane (u - u₀) 2 = 0 := rfl
    have h3 : flatPlane (u - u₀) 3 = 0 := rfl
    have hadd : u₀ + (u - u₀) = u := add_sub_cancel u₀ u
    have hu_R : u ∈ Metric.closedBall (0 : Euc 2) R_ext := mem_closedBall_zero_iff.mpr (by
      have := norm_add_le u₀ (u - u₀); rw [hadd] at this; linarith)
    change T.π (Ψ_amb (flatPlane (u - u₀))) = g u
    simp only [Ψ_amb, hpl, h2, h3, zero_smul, add_zero, hadd]
    exact T.π_comp_Φ (g u) (hg_in_U₁ u hu_R)
  have hgnew_eq_g_outside : ∀ u : Euc 2, 3 * ε ≤ ‖u - u₀‖ → g_new u = g u := fun u hu => by
    dsimp only [g_new]
    split_ifs with hlt
    · have hp_out : ε⁻¹ • (u - u₀) ∉ Metric.ball (0 : Euc 2) 3 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, not_lt,
          le_inv_mul_iff₀ hε_pos]; linarith
      rw [kinkMap_eq_flatPlane_outside s hp_out]
      have hfl : ε • flatPlane (ε⁻¹ • (u - u₀)) = flatPlane (u - u₀) := by
        ext i; fin_cases i <;> simp [flatPlane, smul_eq_mul, mul_inv_cancel_left₀ hε_pos.ne']
      rw [hfl]
      exact hΨ_flat u (lt_trans hlt (lt_of_lt_of_le h4ε_lt_ρ₁ hρ₁_le_ρ₀))
    · rfl
  have hgnew_eq_g_34 : ∀ u : Euc 2, 3 / 4 ≤ ‖u‖ → g_new u = g u := fun u hu =>
    hgnew_eq_g_outside u (by
      have htr := norm_add_le u₀ (u - u₀); rw [add_sub_cancel] at htr; linarith)
  have hgnew_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g_new U₁ := by
    intro u hu
    by_cases hlt : ‖u - u₀‖ < 4 * ε
    · have hO : IsOpen (Metric.ball u₀ (4 * ε)) := Metric.isOpen_ball
      have huO : u ∈ Metric.ball u₀ (4 * ε) := by rwa [Metric.mem_ball, dist_eq_norm]
      have hev : g_new =ᶠ[𝓝 u] fun x => Ψ (ε • kinkMap s (ε⁻¹ • (x - u₀))) := by
        filter_upwards [hO.mem_nhds huO] with x hx
        have hx' : ‖x - u₀‖ < 4 * ε := by rwa [Metric.mem_ball, dist_eq_norm] at hx
        dsimp only [g_new]; rw [if_pos hx']
      have hcomp_cd : ContDiff ℝ ∞ (fun x : Euc 2 => ε • kinkMap s (ε⁻¹ • (x - u₀))) :=
        ((kinkMap_contDiff s).comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹)).const_smul ε
      have hΨ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (ε • kinkMap s (ε⁻¹ • (u - u₀))) :=
        hΨ_md.contMDiffAt (hUΨ_open.mem_nhds (hρ₀_sub (hkink_in_ρ₀ u hlt)).1.2.1)
      exact ((hΨ_at.comp u hcomp_cd.contDiffAt.contMDiffAt).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hO : IsOpen {x : Euc 2 | 3 * ε < ‖x - u₀‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have huO : 3 * ε < ‖u - u₀‖ := by push Not at hlt; linarith
      have hev : g_new =ᶠ[𝓝 u] g := by
        filter_upwards [hO.mem_nhds huO] with x hx
        exact hgnew_eq_g_outside x (le_of_lt hx)
      exact ((hg_sm.contMDiffAt (hU₁_open.mem_nhds hu)).congr_of_eventuallyEq hev).contMDiffWithinAt
  -- Helper: derivative of `fun x => ε • kinkMap s (ε⁻¹ • (x - u₀))` at `u` equals `fderiv (kinkMap s) (ε⁻¹ • (u - u₀))`!
  have hscaled_kink_fd : ∀ u : Euc 2,
      HasFDerivAt (fun x : Euc 2 => ε • kinkMap s (ε⁻¹ • (x - u₀)))
        (fderiv ℝ (kinkMap s) (ε⁻¹ • (u - u₀))) u := fun u => by
    have h1 : HasFDerivAt (fun x : Euc 2 => ε⁻¹ • (x - u₀)) (ε⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)) u :=
      ((hasFDerivAt_id u).sub_const u₀).const_smul ε⁻¹
    have h2 : HasFDerivAt (kinkMap s) (fderiv ℝ (kinkMap s) (ε⁻¹ • (u - u₀))) (ε⁻¹ • (u - u₀)) :=
      ((kinkMap_contDiff s).differentiable (by simp) _).hasFDerivAt
    have h3 := (h2.comp u h1).const_smul ε
    refine h3.congr_fderiv ?_
    ext h; simp [ContinuousLinearMap.comp_apply, map_smul, smul_smul, mul_inv_cancel₀ hε_pos.ne']
  have hgnew_imm : ∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g_new u := fun u hu => by
    by_cases hlt : ‖u - u₀‖ < 4 * ε
    · have hO : IsOpen (Metric.ball u₀ (4 * ε)) := Metric.isOpen_ball
      have huO : u ∈ Metric.ball u₀ (4 * ε) := by rwa [Metric.mem_ball, dist_eq_norm]
      have hz_ρ₀ := hkink_in_ρ₀ u hlt
      have hz_UΨ := (hρ₀_sub hz_ρ₀).1.2.1
      have hgnew_at := hgnew_sm.contMDiffAt (hU₁_open.mem_nhds hu)
      have hsrc : g_new u ∈ e₀.source := by
        have hEq : g_new u = Ψ (ε • kinkMap s (ε⁻¹ • (u - u₀))) := if_pos hlt
        rw [hEq]; exact hz_UΨ.2.2.2
      rw [isManifoldImmersionAt_iff_chart hgnew_at he₀ hsrc]
      have hev : (e₀ ∘ g_new) =ᶠ[𝓝 u] (e₀ ∘ Ψ) ∘ (fun x : Euc 2 => ε • kinkMap s (ε⁻¹ • (x - u₀))) := by
        filter_upwards [hO.mem_nhds huO] with x hx
        have hx' : ‖x - u₀‖ < 4 * ε := by rwa [Metric.mem_ball, dist_eq_norm] at hx
        change e₀ (g_new x) = _; dsimp only [g_new]; rw [if_pos hx']; rfl
      have hcomp := ((he₀Ψ_cd.contDiffAt (hUΨ_open.mem_nhds hz_UΨ)).differentiableAt (by simp)).hasFDerivAt.comp u
        (hscaled_kink_fd u)
      rw [hev.fderiv_eq, hcomp.fderiv]
      exact (hρ₀_sub hz_ρ₀).1.2.2.1.comp (kinkMap_immersion s _)
    · have hO : IsOpen {x : Euc 2 | 3 * ε < ‖x - u₀‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have huO : 3 * ε < ‖u - u₀‖ := by push Not at hlt; linarith
      have hev : g_new =ᶠ[𝓝 u] g := by
        filter_upwards [hO.mem_nhds huO] with x hx; exact hgnew_eq_g_outside x (le_of_lt hx)
      have hgu_eq : g_new u = g u := hev.self_of_nhds
      let e := chartAt Euc4 (g u)
      have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u)
      have hsrc : g u ∈ e.source := mem_chart_source Euc4 (g u)
      rw [isManifoldImmersionAt_iff_chart (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds hu)) he (hgu_eq.symm ▸ hsrc)]
      have hev_e : (e ∘ g_new) =ᶠ[𝓝 u] (e ∘ g) := hev.mono fun x hx => congrArg e hx
      rw [hev_e.fderiv_eq]
      exact (isManifoldImmersionAt_iff_chart (hg_sm.contMDiffAt (hU₁_open.mem_nhds hu)) he hsrc).mp (hg_imm u hu)
  have hgnew_avoid : ∀ u : Euc 2, ‖u‖ ≤ 63 / 64 → g_new u ∉ K_obs := fun u hu => by
    by_cases hlt : ‖u - u₀‖ < 4 * ε
    · dsimp only [g_new]; rw [if_pos hlt]
      exact (hρ₁a_sub (Metric.ball_subset_ball (min_le_left _ _) (hkink_in_ρ₁ u hlt))).2.2.1
    · rw [hgnew_eq_g_outside u (by push Not at hlt; linarith)]; exact hg_avoid u hu
  have hgnew_small : HasControlDiameter r δ_half (g_new '' ClosedD2) := by
    refine hεctrl_spec g_new fun u _ => ?_
    by_cases hlt : ‖u - u₀‖ < 4 * ε
    · dsimp only [g_new]; rw [if_pos hlt]
      have h1 : dist (Ψ (ε • kinkMap s (ε⁻¹ • (u - u₀)))) (g u₀) < ε_ctrl / 2 :=
        (hρ₁a_sub (Metric.ball_subset_ball (min_le_left _ _) (hkink_in_ρ₁ u hlt))).2.2.2
      have h2 : dist (g u) (g u₀) < ε_ctrl / 2 :=
        hρ₁b_sub (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact lt_trans hlt (lt_of_lt_of_le h4ε_lt_ρ₁ ((min_le_right _ _).trans (min_le_left _ _)))))
      have htr := dist_triangle (Ψ (ε • kinkMap s (ε⁻¹ • (u - u₀)))) (g u₀) (g u)
      rw [dist_comm (g u₀) (g u)] at htr; linarith
    · rw [hgnew_eq_g_outside u (by push Not at hlt; linarith), dist_self]; exact hεctrl_pos
  have hgnew_in_U₁ : ∀ u ∈ Metric.closedBall (0 : Euc 2) R_ext, g_new u ∈ T.U₁ := fun u hu => by
    by_cases hlt : ‖u - u₀‖ < 4 * ε
    · dsimp only [g_new]; rw [if_pos hlt]
      exact (hρ₀_sub (hkink_in_ρ₀ u hlt)).1.2.1.2.2.1
    · rw [hgnew_eq_g_outside u (by push Not at hlt; linarith)]; exact hg_in_U₁ u hu
  -- Step 6: Exact double-point classification, transversality, and finiteness for `g_new`!
  let p_pos : Euc 2 := u₀ + ε • kinkPosPt
  let p_neg : Euc 2 := u₀ + ε • kinkNegPt
  have hp_pos_D2 : p_pos ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
    have hkn : ‖kinkPosPt‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkPosPt, vec2]
    calc ‖p_pos‖ ≤ ‖u₀‖ + ‖ε • kinkPosPt‖ := norm_add_le _ _
      _ = ‖u₀‖ + ε := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hkn, mul_one]
      _ ≤ 1 := by linarith)
  have hp_neg_D2 : p_neg ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
    have hkn : ‖kinkNegPt‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkNegPt, vec2]
    calc ‖p_neg‖ ≤ ‖u₀‖ + ‖ε • kinkNegPt‖ := norm_add_le _ _
      _ = ‖u₀‖ + ε := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hkn, mul_one]
      _ ≤ 1 := by linarith)
  have hdp_class : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g_new u = g_new v →
      (3 * ε < ‖u - u₀‖ ∧ 3 * ε < ‖v - u₀‖ ∧ g u = g v) ∨
      (u = p_pos ∧ v = p_neg) ∨ (u = p_neg ∧ v = p_pos) := by
    intro u hu v hv huv hEq
    by_cases hu_in : ‖u - u₀‖ ≤ 3 * ε
    · have hu4 : ‖u - u₀‖ < 4 * ε := by linarith
      have hgu : g_new u = Ψ (ε • kinkMap s (ε⁻¹ • (u - u₀))) := if_pos hu4
      by_cases hv4 : ‖v - u₀‖ < 4 * ε
      · have hgv : g_new v = Ψ (ε • kinkMap s (ε⁻¹ • (v - u₀))) := if_pos hv4
        have hz_eq := hΨ_inj (hkink_in_ρ₀ u hu4) (hkink_in_ρ₀ v hv4) (hgu.symm.trans (hEq.trans hgv))
        have hk_eq : kinkMap s (ε⁻¹ • (u - u₀)) = kinkMap s (ε⁻¹ • (v - u₀)) :=
          smul_right_injective Euc4 hε_pos.ne' hz_eq
        rcases kinkMap_double_points s hk_eq with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact False.elim (huv (by
            have := smul_right_injective (Euc 2) (inv_ne_zero hε_pos.ne') h1
            exact sub_left_inj.mp this))
        · right; left
          exact ⟨by have := congrArg (ε • ·) h1; rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul] at this; exact eq_add_of_sub_eq' this,
                 by have := congrArg (ε • ·) h2; rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul] at this; exact eq_add_of_sub_eq' this⟩
        · right; right
          exact ⟨by have := congrArg (ε • ·) h1; rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul] at this; exact eq_add_of_sub_eq' this,
                 by have := congrArg (ε • ·) h2; rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul] at this; exact eq_add_of_sub_eq' this⟩
      · push Not at hv4
        have hgv : g_new v = g v := hgnew_eq_g_outside v (by linarith)
        by_cases hv_half : ‖v - u₀‖ < ρ₀ / 2
        · have hgv_Ψ : g v = Ψ (flatPlane (v - u₀)) := (hΨ_flat v (by linarith)).symm
          have hfl_in : flatPlane (v - u₀) ∈ Metric.ball (0 : Euc4) ρ₀ := by
            rw [mem_ball_zero_iff]
            have hn : ‖flatPlane (v - u₀)‖ = ‖v - u₀‖ := by
              rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_two]
              simp [flatPlane]
            rw [hn]; linarith
          have hz_eq := hΨ_inj (hkink_in_ρ₀ u hu4) hfl_in (hgu.symm.trans (hEq.trans (hgv.trans hgv_Ψ)))
          have hfl_k : flatPlane (v - u₀) = ε • kinkMap s (ε⁻¹ • (v - u₀)) := by
            have hp_out : ε⁻¹ • (v - u₀) ∉ Metric.ball (0 : Euc 2) 3 := by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, not_lt,
                le_inv_mul_iff₀ hε_pos]; linarith
            rw [kinkMap_eq_flatPlane_outside s hp_out]
            ext i; fin_cases i <;> simp [flatPlane, smul_eq_mul, mul_inv_cancel_left₀ hε_pos.ne']
          rw [hfl_k] at hz_eq
          have hk_eq := smul_right_injective Euc4 hε_pos.ne' hz_eq
          rcases kinkMap_double_points s hk_eq with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact False.elim (huv (sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hε_pos.ne') h1)))
          · have hn : ‖ε⁻¹ • (v - u₀)‖ = 1 := by
              rw [h2, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkNegPt, vec2]
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, inv_mul_eq_iff_eq_mul₀ hε_pos.ne', mul_one] at hn
            linarith
          · have hn : ‖ε⁻¹ • (v - u₀)‖ = 1 := by
              rw [h2, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkPosPt, vec2]
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, inv_mul_eq_iff_eq_mul₀ hε_pos.ne', mul_one] at hn
            linarith
        · exfalso
          have hmem_C : g_new u ∈ C_out := by
            rw [hEq, hgv]; exact ⟨v, ⟨hv, by rwa [Metric.mem_ball, dist_eq_norm]⟩, rfl⟩
          rw [hgu] at hmem_C
          exact (hρ₁a_sub (Metric.ball_subset_ball (min_le_left _ _) (hkink_in_ρ₁ u hu4))).2.1 hmem_C
    · push Not at hu_in
      by_cases hv_in : ‖v - u₀‖ ≤ 3 * ε
      · have hv4 : ‖v - u₀‖ < 4 * ε := by linarith
        have hgv : g_new v = Ψ (ε • kinkMap s (ε⁻¹ • (v - u₀))) := if_pos hv4
        by_cases hu4 : ‖u - u₀‖ < 4 * ε
        · have hgu : g_new u = Ψ (ε • kinkMap s (ε⁻¹ • (u - u₀))) := if_pos hu4
          have hz_eq := hΨ_inj (hkink_in_ρ₀ u hu4) (hkink_in_ρ₀ v hv4) (hgu.symm.trans (hEq.trans hgv))
          have hk_eq := smul_right_injective Euc4 hε_pos.ne' hz_eq
          rcases kinkMap_double_points s hk_eq with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact False.elim (huv (sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hε_pos.ne') h1)))
          · have hn : ‖ε⁻¹ • (u - u₀)‖ = 1 := by
              rw [h1, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkPosPt, vec2]
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, inv_mul_eq_iff_eq_mul₀ hε_pos.ne', mul_one] at hn
            linarith
          · have hn : ‖ε⁻¹ • (u - u₀)‖ = 1 := by
              rw [h1, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkNegPt, vec2]
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, inv_mul_eq_iff_eq_mul₀ hε_pos.ne', mul_one] at hn
            linarith
        · push Not at hu4
          have hgu : g_new u = g u := hgnew_eq_g_outside u (by linarith)
          by_cases hu_half : ‖u - u₀‖ < ρ₀ / 2
          · have hgu_Ψ : g u = Ψ (flatPlane (u - u₀)) := (hΨ_flat u (by linarith)).symm
            have hfl_in : flatPlane (u - u₀) ∈ Metric.ball (0 : Euc4) ρ₀ := by
              rw [mem_ball_zero_iff]
              have hn : ‖flatPlane (u - u₀)‖ = ‖u - u₀‖ := by
                rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_two]
                simp [flatPlane]
              rw [hn]; linarith
            have hz_eq := hΨ_inj hfl_in (hkink_in_ρ₀ v hv4) ((hgu.trans hgu_Ψ).symm.trans (hEq.trans hgv))
            have hfl_k : flatPlane (u - u₀) = ε • kinkMap s (ε⁻¹ • (u - u₀)) := by
              have hp_out : ε⁻¹ • (u - u₀) ∉ Metric.ball (0 : Euc 2) 3 := by
                rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, not_lt,
                  le_inv_mul_iff₀ hε_pos]; linarith
              rw [kinkMap_eq_flatPlane_outside s hp_out]
              ext i; fin_cases i <;> simp [flatPlane, smul_eq_mul, mul_inv_cancel_left₀ hε_pos.ne']
            rw [hfl_k] at hz_eq
            have hk_eq := smul_right_injective Euc4 hε_pos.ne' hz_eq
            rcases kinkMap_double_points s hk_eq with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact False.elim (huv (sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hε_pos.ne') h1)))
            · have hn : ‖ε⁻¹ • (u - u₀)‖ = 1 := by
                rw [h1, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkPosPt, vec2]
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, inv_mul_eq_iff_eq_mul₀ hε_pos.ne', mul_one] at hn
              linarith
            · have hn : ‖ε⁻¹ • (u - u₀)‖ = 1 := by
                rw [h1, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkNegPt, vec2]
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, inv_mul_eq_iff_eq_mul₀ hε_pos.ne', mul_one] at hn
              linarith
          · exfalso
            have hmem_C : g_new v ∈ C_out := by
              rw [← hEq, hgu]; exact ⟨u, ⟨hu, by rwa [Metric.mem_ball, dist_eq_norm]⟩, rfl⟩
            rw [hgv] at hmem_C
            exact (hρ₁a_sub (Metric.ball_subset_ball (min_le_left _ _) (hkink_in_ρ₁ v hv4))).2.1 hmem_C
      · push Not at hv_in
        left
        refine ⟨hu_in, hv_in, ?_⟩
        rw [← hgnew_eq_g_outside u hu_in.le, ← hgnew_eq_g_outside v hv_in.le, hEq]
  have hgnew_trans : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g_new g_new u v := by
    intro u hu v hv huv hEq
    rcases hdp_class u hu v hv huv hEq with ⟨hu3, hv3, hguv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hO : IsOpen {x : Euc 2 | 3 * ε < ‖x - u₀‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hev_u : g_new =ᶠ[𝓝 u] g := by
        filter_upwards [hO.mem_nhds hu3] with x hx; exact hgnew_eq_g_outside x hx.le
      have hev_v : g_new =ᶠ[𝓝 v] g := by
        filter_upwards [hO.mem_nhds hv3] with x hx; exact hgnew_eq_g_outside x hx.le
      have hgu : g_new u = g u := hev_u.self_of_nhds
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (g_new u) ∘ g_new) u).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (g_new u) ∘ g_new) v).toLinearMap = ⊤
      have hev_ue : (chartAt Euc4 (g u) ∘ g_new) =ᶠ[𝓝 u] (chartAt Euc4 (g u) ∘ g) :=
        hev_u.mono fun x hx => congrArg (chartAt Euc4 (g u)) hx
      have hev_ve : (chartAt Euc4 (g u) ∘ g_new) =ᶠ[𝓝 v] (chartAt Euc4 (g u) ∘ g) :=
        hev_v.mono fun x hx => congrArg (chartAt Euc4 (g u)) hx
      rw [hgu, hev_ue.fderiv_eq, hev_ve.fderiv_eq]
      exact hg_trans u hu v hv huv hguv
    · have htr_k : IsTransverseAt (kinkMap s) (kinkMap s) kinkPosPt kinkNegPt := (model_kink_4d s).2.2.2.2.2.2.1
      have hpos_4 : ‖p_pos - u₀‖ < 4 * ε := by
        have hkn : ‖kinkPosPt‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkPosPt, vec2]
        dsimp only [p_pos]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hkn, mul_one]; linarith
      have hneg_4 : ‖p_neg - u₀‖ < 4 * ε := by
        have hkn : ‖kinkNegPt‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkNegPt, vec2]
        dsimp only [p_neg]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hkn, mul_one]; linarith
      have hp_eq : ε⁻¹ • (p_pos - u₀) = kinkPosPt := by
        dsimp only [p_pos]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
      have hn_eq : ε⁻¹ • (p_neg - u₀) = kinkNegPt := by
        dsimp only [p_neg]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
      have hz_pos := hkink_in_ρ₀ p_pos hpos_4
      have hsrc_p : g_new p_pos ∈ e₀.source := by
        dsimp only [g_new]; rw [if_pos hpos_4]; exact (hρ₀_sub hz_pos).1.2.1.2.2.2
      have hsrc_n : g_new p_neg ∈ e₀.source := hEq ▸ hsrc_p
      have hU_p : p_pos ∈ U₁ := hcbR_U₁ (Metric.closedBall_subset_closedBall hR_gt1.le hp_pos_D2)
      have hU_n : p_neg ∈ U₁ := hcbR_U₁ (Metric.closedBall_subset_closedBall hR_gt1.le hp_neg_D2)
      refine (isManifoldTransverseAt_iff_chart (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds hU_p))
        (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds hU_n)) he₀ hsrc_p hsrc_n).mpr (fun _ => ?_) hEq
      have hev_p : (e₀ ∘ g_new) =ᶠ[𝓝 p_pos] (e₀ ∘ Ψ) ∘ (fun x : Euc 2 => ε • kinkMap s (ε⁻¹ • (x - u₀))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hpos_4))] with x hx
        have hx' : ‖x - u₀‖ < 4 * ε := by rwa [Metric.mem_ball, dist_eq_norm] at hx
        change e₀ (g_new x) = _; dsimp only [g_new]; rw [if_pos hx']; rfl
      have hev_n : (e₀ ∘ g_new) =ᶠ[𝓝 p_neg] (e₀ ∘ Ψ) ∘ (fun x : Euc 2 => ε • kinkMap s (ε⁻¹ • (x - u₀))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hneg_4))] with x hx
        have hx' : ‖x - u₀‖ < 4 * ε := by rwa [Metric.mem_ball, dist_eq_norm] at hx
        change e₀ (g_new x) = _; dsimp only [g_new]; rw [if_pos hx']; rfl
      have hz_dp_eq : ε • kinkMap s (ε⁻¹ • (p_neg - u₀)) = ε • kinkMap s (ε⁻¹ • (p_pos - u₀)) := by
        rw [hp_eq, hn_eq, kinkMap_pos_eq_neg s]
      have hfd_p : fderiv ℝ (e₀ ∘ g_new) p_pos =
          (fderiv ℝ (e₀ ∘ Ψ) (ε • kinkMap s (ε⁻¹ • (p_pos - u₀)))).comp (fderiv ℝ (kinkMap s) kinkPosPt) := by
        rw [hev_p.fderiv_eq,
          (((he₀Ψ_cd.contDiffAt (hUΨ_open.mem_nhds (hρ₀_sub hz_pos).1.2.1)).differentiableAt (by simp)).hasFDerivAt.comp p_pos
            (hscaled_kink_fd p_pos)).fderiv, hp_eq]
      have hfd_n : fderiv ℝ (e₀ ∘ g_new) p_neg =
          (fderiv ℝ (e₀ ∘ Ψ) (ε • kinkMap s (ε⁻¹ • (p_pos - u₀)))).comp (fderiv ℝ (kinkMap s) kinkNegPt) := by
        rw [hev_n.fderiv_eq,
          (((he₀Ψ_cd.contDiffAt (hUΨ_open.mem_nhds (hρ₀_sub (hz_dp_eq.symm ▸ hz_pos)).1.2.1)).differentiableAt (by simp)).hasFDerivAt.comp p_neg
            (hscaled_kink_fd p_neg)).fderiv, hz_dp_eq, hn_eq]
      rw [hfd_p, hfd_n]
      have hspan := htr_k (kinkMap_pos_eq_neg s)
      have hsurj : Function.Surjective (fderiv ℝ (e₀ ∘ Ψ) (ε • kinkMap s (ε⁻¹ • (p_pos - u₀)))) :=
        (hρ₀_sub hz_pos).1.2.2.2
      rw [eq_top_iff]; intro y _
      obtain ⟨w, rfl⟩ := hsurj y
      have hw : w ∈ LinearMap.range (fderiv ℝ (kinkMap s) kinkPosPt).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (kinkMap s) kinkNegPt).toLinearMap := hspan.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hw with ⟨w₁, ⟨v₁, rfl⟩, w₂, ⟨v₂, rfl⟩, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    · have htr_k : IsTransverseAt (kinkMap s) (kinkMap s) kinkPosPt kinkNegPt := (model_kink_4d s).2.2.2.2.2.2.1
      have hpos_4 : ‖p_pos - u₀‖ < 4 * ε := by
        have hkn : ‖kinkPosPt‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkPosPt, vec2]
        dsimp only [p_pos]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hkn, mul_one]; linarith
      have hneg_4 : ‖p_neg - u₀‖ < 4 * ε := by
        have hkn : ‖kinkNegPt‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [kinkNegPt, vec2]
        dsimp only [p_neg]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hkn, mul_one]; linarith
      have hp_eq : ε⁻¹ • (p_pos - u₀) = kinkPosPt := by
        dsimp only [p_pos]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
      have hn_eq : ε⁻¹ • (p_neg - u₀) = kinkNegPt := by
        dsimp only [p_neg]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
      have hz_pos := hkink_in_ρ₀ p_pos hpos_4
      have hsrc_p : g_new p_pos ∈ e₀.source := by
        dsimp only [g_new]; rw [if_pos hpos_4]; exact (hρ₀_sub hz_pos).1.2.1.2.2.2
      have hsrc_n : g_new p_neg ∈ e₀.source := hEq.symm ▸ hsrc_p
      have hU_p : p_pos ∈ U₁ := hcbR_U₁ (Metric.closedBall_subset_closedBall hR_gt1.le hp_pos_D2)
      have hU_n : p_neg ∈ U₁ := hcbR_U₁ (Metric.closedBall_subset_closedBall hR_gt1.le hp_neg_D2)
      refine (isManifoldTransverseAt_iff_chart (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds hU_n))
        (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds hU_p)) he₀ hsrc_n hsrc_p).mpr (fun _ => ?_) hEq
      have hev_p : (e₀ ∘ g_new) =ᶠ[𝓝 p_pos] (e₀ ∘ Ψ) ∘ (fun x : Euc 2 => ε • kinkMap s (ε⁻¹ • (x - u₀))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hpos_4))] with x hx
        have hx' : ‖x - u₀‖ < 4 * ε := by rwa [Metric.mem_ball, dist_eq_norm] at hx
        change e₀ (g_new x) = _; dsimp only [g_new]; rw [if_pos hx']; rfl
      have hev_n : (e₀ ∘ g_new) =ᶠ[𝓝 p_neg] (e₀ ∘ Ψ) ∘ (fun x : Euc 2 => ε • kinkMap s (ε⁻¹ • (x - u₀))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hneg_4))] with x hx
        have hx' : ‖x - u₀‖ < 4 * ε := by rwa [Metric.mem_ball, dist_eq_norm] at hx
        change e₀ (g_new x) = _; dsimp only [g_new]; rw [if_pos hx']; rfl
      have hz_dp_eq : ε • kinkMap s (ε⁻¹ • (p_neg - u₀)) = ε • kinkMap s (ε⁻¹ • (p_pos - u₀)) := by
        rw [hp_eq, hn_eq, kinkMap_pos_eq_neg s]
      have hfd_p : fderiv ℝ (e₀ ∘ g_new) p_pos =
          (fderiv ℝ (e₀ ∘ Ψ) (ε • kinkMap s (ε⁻¹ • (p_pos - u₀)))).comp (fderiv ℝ (kinkMap s) kinkPosPt) := by
        rw [hev_p.fderiv_eq,
          (((he₀Ψ_cd.contDiffAt (hUΨ_open.mem_nhds (hρ₀_sub hz_pos).1.2.1)).differentiableAt (by simp)).hasFDerivAt.comp p_pos
            (hscaled_kink_fd p_pos)).fderiv, hp_eq]
      have hfd_n : fderiv ℝ (e₀ ∘ g_new) p_neg =
          (fderiv ℝ (e₀ ∘ Ψ) (ε • kinkMap s (ε⁻¹ • (p_pos - u₀)))).comp (fderiv ℝ (kinkMap s) kinkNegPt) := by
        rw [hev_n.fderiv_eq,
          (((he₀Ψ_cd.contDiffAt (hUΨ_open.mem_nhds (hρ₀_sub (hz_dp_eq.symm ▸ hz_pos)).1.2.1)).differentiableAt (by simp)).hasFDerivAt.comp p_neg
            (hscaled_kink_fd p_neg)).fderiv, hz_dp_eq, hn_eq]
      rw [hfd_p, hfd_n, sup_comm]
      have hspan := htr_k (kinkMap_pos_eq_neg s)
      have hsurj : Function.Surjective (fderiv ℝ (e₀ ∘ Ψ) (ε • kinkMap s (ε⁻¹ • (p_pos - u₀)))) :=
        (hρ₀_sub hz_pos).1.2.2.2
      rw [eq_top_iff]; intro y _
      obtain ⟨w, rfl⟩ := hsurj y
      have hw : w ∈ LinearMap.range (fderiv ℝ (kinkMap s) kinkPosPt).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (kinkMap s) kinkNegPt).toLinearMap := hspan.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hw with ⟨w₁, ⟨v₁, rfl⟩, w₂, ⟨v₂, rfl⟩, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
  have hgnew_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ g_new p.1.1 = g_new p.2.1}.Finite := by
    refine (hg_fin.union ((Set.finite_singleton ((⟨p_pos, hp_pos_D2⟩, ⟨p_neg, hp_neg_D2⟩) : ClosedD2 × ClosedD2)).union
      (Set.finite_singleton ((⟨p_neg, hp_neg_D2⟩, ⟨p_pos, hp_pos_D2⟩) : ClosedD2 × ClosedD2)))).subset ?_
    rintro ⟨a, b⟩ ⟨hne, hEq⟩
    rcases hdp_class a.1 a.2 b.1 b.2 (fun h => hne (Subtype.ext h)) hEq with ⟨_, _, hgab⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hne, hgab⟩
    · exact Or.inr (Or.inl (Prod.ext (Subtype.ext h1) (Subtype.ext h2)))
    · exact Or.inr (Or.inr (Prod.ext (Subtype.ext h1) (Subtype.ext h2)))
  have hgnew_eq_col : ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_ext → g_new u = φ (whitneyInnerCoreEuc4 u) :=
    fun u hlo hhi => (hgnew_eq_g_34 u (by linarith)).trans (hg_eq u hlo hhi)
  -- Step 7: Obtain ANY new oriented global orthonormal normal 2-frame `(ν₀', ν₁')` for `g_new` on `ball 0 R_ext`!
  obtain ⟨ν₀', ν₁', hν₀'_sm, hν₁'_sm, hν'_props, hdet'_pos⟩ :=
    exists_global_oriented_normal_frame_on_ball_fd T hφ_sm hφ_bij hU₁_open hR_gt1 hR_le hcbR_U₁
      hgnew_sm hgnew_imm hgnew_eq_col hgnew_in_U₁
  -- Step 8: Exact winding shift calculation using pushed-forward Householder frames `(ηN₀, ηN₁)` and `(ηP₀, ηP₁)`!
  let p_loc : Euc 2 → Euc 2 := fun u => ε⁻¹ • (u - u₀)
  let z_loc : Euc 2 → Euc4 := fun u => ε • kinkMap s (p_loc u)
  let F_op : Euc 2 → Euc 3 → Euc T.N := fun u w =>
    manNormalProj T g_new u (fderiv ℝ (T.Φ ∘ Ψ) (z_loc u) (lift3to4CLM w))
  have hF_op_lin : ∀ (u : Euc 2) (a b : ℝ) (v₁ v₂ : Euc 3),
      F_op u (a • v₁ + b • v₂) = a • F_op u v₁ + b • F_op u v₂ := fun u a b v₁ v₂ => by
    dsimp only [F_op, manNormalProj]
    simp only [map_add, map_smul, inner_add_right, inner_smul_right]
    module
  -- Linear independence of `F_op u v₁, F_op u v₂` for any orthonormal `(v₁, v₂) ⊥ kinkTauHat s (p_loc u)`!
  have hF_op_li : ∀ (u : Euc 2), ‖u - u₀‖ < 4 * ε → ∀ (v₁ v₂ : Euc 3),
      ⟪kinkTauHat s (p_loc u), v₁⟫ = 0 → ⟪kinkTauHat s (p_loc u), v₂⟫ = 0 →
      ‖v₁‖ = 1 → ‖v₂‖ = 1 → ⟪v₁, v₂⟫ = 0 →
      ∀ c₁ c₂ : ℝ, c₁ • F_op u v₁ + c₂ • F_op u v₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro u hu v₁ v₂ ho1 ho2 hn1 hn2 h12 c₁ c₂ hlin
    have hz_ρ₀ := hkink_in_ρ₀ u hu
    have hz_UΨ := (hρ₀_sub hz_ρ₀).1.2.1
    have hu_R : u ∈ Metric.ball (0 : Euc 2) R_ext := mem_ball_zero_iff.mpr (by
      have := norm_add_le u₀ (u - u₀); rw [add_sub_cancel] at this; linarith)
    have hgu_eq : g_new u = Ψ (z_loc u) := if_pos hu
    have hgu_U₀ : g_new u ∈ T.U₀ := T.U₁_subset_U₀ (hgnew_in_U₁ u (Metric.ball_subset_closedBall hu_R))
    have hgu_at := hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall hu_R)))
    have hΨ_at := hΨ_md.contMDiffAt (hUΨ_open.mem_nhds hz_UΨ)
    let W := fderiv ℝ (T.Φ ∘ Ψ) (z_loc u) (lift3to4CLM (c₁ • v₁ + c₂ • v₂))
    have hPW : T.P_tan (g_new u) W = W := by
      rw [hgu_eq]
      exact tube_P_tan_fderiv_comp T hΨ_at (T.U₁_subset_U₀ hz_UΨ.2.2.1) _
    have hprojW : manNormalProj T g_new u W = 0 := by
      change F_op u (c₁ • v₁ + c₂ • v₂) = 0
      rw [hF_op_lin, hlin]
    -- `manNormalProj = 0` with `P_tan W = W` implies `W = fderiv (T.Φ ∘ g_new) u h` for some `h`!
    have hW_tan : ∃ h : Euc 2, W = fderiv ℝ (T.Φ ∘ g_new) u h := by
      have hP_unfold : W - ⟪manTan0 (T.Φ ∘ g_new) u, W⟫ • manTan0 (T.Φ ∘ g_new) u -
          ⟪manTan1 (T.Φ ∘ g_new) u, W⟫ • manTan1 (T.Φ ∘ g_new) u = 0 := by
        simpa only [manNormalProj, hPW] using hprojW
      have hW_eq : W = ⟪manTan0 (T.Φ ∘ g_new) u, W⟫ • manTan0 (T.Φ ∘ g_new) u +
          ⟪manTan1 (T.Φ ∘ g_new) u, W⟫ • manTan1 (T.Φ ∘ g_new) u := by
        rw [sub_eq_zero, sub_eq_iff_eq_add] at hP_unfold
        exact hP_unfold.trans (add_comm _ _)
      let d0 := fderiv ℝ (T.Φ ∘ g_new) u (EuclideanSpace.single 0 1)
      let d1 := fderiv ℝ (T.Φ ∘ g_new) u (EuclideanSpace.single 1 1)
      have ht0_eq : manTan0 (T.Φ ∘ g_new) u = fderiv ℝ (T.Φ ∘ g_new) u (‖d0‖⁻¹ • EuclideanSpace.single 0 1) := by
        rw [map_smul]; rfl
      have ht1_eq : manTan1 (T.Φ ∘ g_new) u =
          fderiv ℝ (T.Φ ∘ g_new) u (‖manTanW1 (T.Φ ∘ g_new) u‖⁻¹ •
            (EuclideanSpace.single 1 1 - (⟪manTan0 (T.Φ ∘ g_new) u, d1⟫ * ‖d0‖⁻¹) • EuclideanSpace.single 0 1)) := by
        rw [map_smul, map_sub, map_smul, mul_smul]; rfl
      refine ⟨⟪manTan0 (T.Φ ∘ g_new) u, W⟫ • (‖d0‖⁻¹ • EuclideanSpace.single 0 1) +
        ⟪manTan1 (T.Φ ∘ g_new) u, W⟫ • (‖manTanW1 (T.Φ ∘ g_new) u‖⁻¹ •
          (EuclideanSpace.single 1 1 - (⟪manTan0 (T.Φ ∘ g_new) u, d1⟫ * ‖d0‖⁻¹) • EuclideanSpace.single 0 1)), ?_⟩
      rw [map_add, map_smul, ← ht0_eq, map_smul, ← ht1_eq, ← hW_eq]
    rcases hW_tan with ⟨h, hh⟩
    have hΦΨ_at : ContDiffAt ℝ ∞ (T.Φ ∘ Ψ) (z_loc u) :=
      contMDiffAt_iff_contDiffAt.mp ((T.contMDiff_Φ _).comp _ hΨ_at)
    have hΦΨ_inj : Function.Injective (fderiv ℝ (T.Φ ∘ Ψ) (z_loc u)) := by
      have hev : (T.Φ ∘ Ψ) =ᶠ[𝓝 (z_loc u)] (T.Φ ∘ e₀.symm) ∘ (e₀ ∘ Ψ) := by
        filter_upwards [hUΨ_open.mem_nhds hz_UΨ] with z hz
        change T.Φ (Ψ z) = T.Φ (e₀.symm (e₀ (Ψ z))); rw [e₀.left_inv hz.2.2.2]
      have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e₀.symm) (e₀ (Ψ (z_loc u))) := contMDiffAt_iff_contDiffAt.mp
        ((T.contMDiff_Φ _).comp _ ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
          (e₀.open_target.mem_nhds (e₀.map_source hz_UΨ.2.2.2))))
      have hcomp := ((hΦe_cd.differentiableAt (by simp)).hasFDerivAt.comp (z_loc u)
        ((he₀Ψ_cd.contDiffAt (hUΨ_open.mem_nhds hz_UΨ)).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hev.fderiv_eq, hcomp]
      exact (T.immersion_Φ (Ψ (z_loc u)) (T.U₁_subset_U₀ hz_UΨ.2.2.1) e₀ he₀ hz_UΨ.2.2.2).comp
        (hρ₀_sub hz_ρ₀).1.2.2.1
    have hfd_gnew : fderiv ℝ (T.Φ ∘ g_new) u h = fderiv ℝ (T.Φ ∘ Ψ) (z_loc u) (fderiv ℝ (kinkMap s) (p_loc u) h) := by
      have hev : (T.Φ ∘ g_new) =ᶠ[𝓝 u] (T.Φ ∘ Ψ) ∘ z_loc := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hu))] with x hx
        have hx' : ‖x - u₀‖ < 4 * ε := by rwa [Metric.mem_ball, dist_eq_norm] at hx
        change T.Φ (g_new x) = T.Φ (Ψ (z_loc x)); dsimp only [g_new]; rw [if_pos hx']
      rw [hev.fderiv_eq, ((hΦΨ_at.differentiableAt (by simp)).hasFDerivAt.comp u (hscaled_kink_fd u)).fderiv]
      rfl
    rw [hfd_gnew] at hh
    have h4eq := hΦΨ_inj hh
    rw [map_add, map_smul, map_smul] at h4eq
    exact kinkMap_tangent_lift_linIndep s (p_loc u) ho1 ho2 hn1 hn2 h12 h4eq
  -- Helper: smooth Gram-Schmidt of `(F_op u (v₁ u), F_op u (v₂ u))` on any open `O ⊆ ball u₀ (4 * ε)`!
  have hGS_build : ∀ (O : Set (Euc 2)) (hO_open : IsOpen O) (hO_sub : O ⊆ Metric.ball u₀ (4 * ε))
      (v₁ v₂ : Euc 2 → Euc 3) (hv₁_sm : ContDiffOn ℝ ∞ v₁ O) (hv₂_sm : ContDiffOn ℝ ∞ v₂ O)
      (hv_orth : ∀ u ∈ O, ⟪kinkTauHat s (p_loc u), v₁ u⟫ = 0 ∧ ⟪kinkTauHat s (p_loc u), v₂ u⟫ = 0 ∧
        ‖v₁ u‖ = 1 ∧ ‖v₂ u‖ = 1 ∧ ⟪v₁ u, v₂ u⟫ = 0),
      let w0 : Euc 2 → Euc T.N := fun u => F_op u (v₁ u)
      let w1 : Euc 2 → Euc T.N := fun u => F_op u (v₂ u)
      let e0 : Euc 2 → Euc T.N := fun u => ‖w0 u‖⁻¹ • w0 u
      let q1 : Euc 2 → Euc T.N := fun u => w1 u - ⟪e0 u, w1 u⟫ • e0 u
      let e1 : Euc 2 → Euc T.N := fun u => ‖q1 u‖⁻¹ • q1 u
      ContDiffOn ℝ ∞ e0 O ∧ ContDiffOn ℝ ∞ e1 O ∧
      ContDiffOn ℝ ∞ (fun u => ‖w0 u‖) O ∧ ContDiffOn ℝ ∞ (fun u => ⟪e0 u, w1 u⟫) O ∧
      ContDiffOn ℝ ∞ (fun u => ‖q1 u‖) O ∧
      (∀ u ∈ O, 0 < ‖w0 u‖ ∧ 0 < ‖q1 u‖ ∧
        ‖e0 u‖ = 1 ∧ ‖e1 u‖ = 1 ∧ ⟪e0 u, e1 u⟫ = 0 ∧
        T.P_tan (g_new u) (e0 u) = e0 u ∧ T.P_tan (g_new u) (e1 u) = e1 u ∧
        ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g_new) u h, e0 u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g_new) u h, e1 u⟫ = 0) := by
    intro O hO_open hO_sub v₁ v₂ hv₁_sm hv₂_sm hv_orth
    dsimp only
    have hO_U₁ : O ⊆ U₁ := fun u hu => hcbR_U₁ (mem_closedBall_zero_iff.mpr (by
      have h1 : ‖u - u₀‖ < 4 * ε := by simpa [Metric.mem_ball, dist_eq_norm] using hO_sub hu
      have := norm_add_le u₀ (u - u₀); rw [add_sub_cancel] at this; linarith))
    have hO_U₀ : ∀ u ∈ O, g_new u ∈ T.U₀ := fun u hu => T.U₁_subset_U₀ (hgnew_in_U₁ u (mem_closedBall_zero_iff.mpr (by
      have h1 : ‖u - u₀‖ < 4 * ε := by simpa [Metric.mem_ball, dist_eq_norm] using hO_sub hu
      have := norm_add_le u₀ (u - u₀); rw [add_sub_cancel] at this; linarith)))
    have hz_sm : ContDiff ℝ ∞ z_loc :=
      ((kinkMap_contDiff s).comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹)).const_smul ε
    have hΦΨ_cd : ContDiffOn ℝ ∞ (T.Φ ∘ Ψ) U_Ψ :=
      contMDiffOn_iff_contDiffOn.mp (T.contMDiff_Φ.comp_contMDiffOn hΨ_md)
    have hfd_ΦΨ_sm : ContDiffOn ℝ ∞ (fun u => fderiv ℝ (T.Φ ∘ Ψ) (z_loc u)) O :=
      (hΦΨ_cd.fderiv_of_isOpen hUΨ_open (by simp)).comp hz_sm.contDiffOn fun u hu =>
        (hρ₀_sub (hkink_in_ρ₀ u (by simpa [Metric.mem_ball, dist_eq_norm] using hO_sub hu))).1.2.1
    have hw0_sm : ContDiffOn ℝ ∞ (fun u => F_op u (v₁ u)) O :=
      contDiffOn_manNormalProj T hO_open (hgnew_sm.mono hO_U₁) hO_U₀ (fun u hu => hgnew_imm u (hO_U₁ hu))
        (hfd_ΦΨ_sm.clm_apply (lift3to4CLM.contDiff.comp_contDiffOn hv₁_sm))
    have hw1_sm : ContDiffOn ℝ ∞ (fun u => F_op u (v₂ u)) O :=
      contDiffOn_manNormalProj T hO_open (hgnew_sm.mono hO_U₁) hO_U₀ (fun u hu => hgnew_imm u (hO_U₁ hu))
        (hfd_ΦΨ_sm.clm_apply (lift3to4CLM.contDiff.comp_contDiffOn hv₂_sm))
    have hw0_ne : ∀ u ∈ O, F_op u (v₁ u) ≠ 0 := fun u hu h0 => by
      have ho := hv_orth u hu
      have hu4 : ‖u - u₀‖ < 4 * ε := by simpa [Metric.mem_ball, dist_eq_norm] using hO_sub hu
      exact one_ne_zero (hF_op_li u hu4 (v₁ u) (v₂ u) ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 ho.2.2.2.2 1 0 (by rw [h0]; simp)).1
    have hnorm_sm : ∀ (w : Euc 2 → Euc T.N), ContDiffOn ℝ ∞ w O → (∀ u ∈ O, w u ≠ 0) →
        ContDiffOn ℝ ∞ (fun u => ‖w u‖) O ∧ ContDiffOn ℝ ∞ (fun u => ‖w u‖⁻¹ • w u) O := fun w hw hne => by
      have hsq : ContDiffOn ℝ ∞ (fun u => ⟪w u, w u⟫) O := hw.inner ℝ hw
      have hrt : ContDiffOn ℝ ∞ (fun u => Real.sqrt ⟪w u, w u⟫) O :=
        hsq.sqrt fun u hu => by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne u hu))
      have hEq_n : (fun u => ‖w u‖) = fun u => Real.sqrt ⟪w u, w u⟫ := by
        funext u; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      have hinv : ContDiffOn ℝ ∞ (fun u => (Real.sqrt ⟪w u, w u⟫)⁻¹) O :=
        hrt.inv fun u hu => ne_of_gt (Real.sqrt_pos.mpr (by
          rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (hne u hu))))
      have hEq_u : (fun u => ‖w u‖⁻¹ • w u) = fun u => (Real.sqrt ⟪w u, w u⟫)⁻¹ • w u := by
        funext u; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      exact ⟨hEq_n ▸ hrt, hEq_u ▸ hinv.smul hw⟩
    obtain ⟨hn0_sm, he0_sm⟩ := hnorm_sm _ hw0_sm hw0_ne
    have hq1_ne : ∀ u ∈ O, F_op u (v₂ u) - ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u), F_op u (v₂ u)⟫ •
        (‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u)) ≠ 0 := fun u hu h0 => by
      have ho := hv_orth u hu
      have hu4 : ‖u - u₀‖ < 4 * ε := by simpa [Metric.mem_ball, dist_eq_norm] using hO_sub hu
      set p0 := F_op u (v₁ u); set p1 := F_op u (v₂ u)
      have hlin : (-(⟪‖p0‖⁻¹ • p0, p1⟫ * ‖p0‖⁻¹)) • p0 + (1 : ℝ) • p1 = 0 := by
        rw [one_smul, neg_smul, mul_smul]; rw [sub_eq_zero] at h0; rw [← h0]; abel
      exact one_ne_zero (hF_op_li u hu4 (v₁ u) (v₂ u) ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 ho.2.2.2.2 _ 1 hlin).2
    have h12_sm : ContDiffOn ℝ ∞ (fun u => ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u), F_op u (v₂ u)⟫) O :=
      he0_sm.inner ℝ hw1_sm
    have hq1_sm : ContDiffOn ℝ ∞ (fun u => F_op u (v₂ u) -
        ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u), F_op u (v₂ u)⟫ • (‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u))) O :=
      hw1_sm.sub (h12_sm.smul he0_sm)
    obtain ⟨hnq1_sm, he1_sm⟩ := hnorm_sm _ hq1_sm hq1_ne
    refine ⟨he0_sm, he1_sm, hn0_sm, h12_sm, hnq1_sm, fun u hu => ?_⟩
    have hgu_at := hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hO_U₁ hu))
    have hsp0 := manNormalProj_specs T hgu_at (hO_U₀ u hu) (hgnew_imm u (hO_U₁ hu)) (fderiv ℝ (T.Φ ∘ Ψ) (z_loc u) (lift3to4CLM (v₁ u)))
    have hsp1 := manNormalProj_specs T hgu_at (hO_U₀ u hu) (hgnew_imm u (hO_U₁ hu)) (fderiv ℝ (T.Φ ∘ Ψ) (z_loc u) (lift3to4CLM (v₂ u)))
    have he0_n : ‖‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (hw0_ne u hu)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw0_ne u hu))]
    have he1_n : ‖‖F_op u (v₂ u) - ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u), F_op u (v₂ u)⟫ •
        (‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u))‖⁻¹ •
        (F_op u (v₂ u) - ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u), F_op u (v₂ u)⟫ •
        (‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u)))‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (hq1_ne u hu)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hq1_ne u hu))]
    have he01 : ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u),
        ‖F_op u (v₂ u) - ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u), F_op u (v₂ u)⟫ •
        (‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u))‖⁻¹ •
        (F_op u (v₂ u) - ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u), F_op u (v₂ u)⟫ •
        (‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u)))⟫ = 0 := by
      rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he0_n]; ring
    have hPe0 : T.P_tan (g_new u) (‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u)) = ‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u) := by
      rw [map_smul, hsp0.1]
    have hPe1 : T.P_tan (g_new u) (‖F_op u (v₂ u) - ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u), F_op u (v₂ u)⟫ •
        (‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u))‖⁻¹ •
        (F_op u (v₂ u) - ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u), F_op u (v₂ u)⟫ •
        (‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u)))) =
        ‖F_op u (v₂ u) - ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u), F_op u (v₂ u)⟫ •
        (‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u))‖⁻¹ •
        (F_op u (v₂ u) - ⟪‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u), F_op u (v₂ u)⟫ •
        (‖F_op u (v₁ u)‖⁻¹ • F_op u (v₁ u))) := by
      rw [map_smul, map_sub, map_smul, hsp1.1, hPe0]
    refine ⟨norm_pos_iff.mpr (hw0_ne u hu), norm_pos_iff.mpr (hq1_ne u hu),
      he0_n, he1_n, he01, hPe0, hPe1, fun h => ⟨?_, ?_⟩⟩
    · rw [inner_smul_right, hsp0.2.1 h, mul_zero]
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, hsp1.2.1 h, inner_smul_right, hsp0.2.1 h]; ring
  -- Instantiate `(ηN₀, ηN₁)` on `ball u₀ (4*ε) \ {u₀}` (patched with `ν` outside `3*ε`) and `(ηP₀, ηP₁)` on `ball u₀ (3*ε/4)`!
  let O_N : Set (Euc 2) := Metric.ball u₀ (4 * ε) \ {u₀}
  have hON_open : IsOpen O_N := Metric.isOpen_ball.sdiff isClosed_singleton
  have hvN_sm : ContDiffOn ℝ ∞ (fun u => houseN1 (kinkTauHat s (p_loc u))) O_N ∧
      ContDiffOn ℝ ∞ (fun u => houseN2 (kinkTauHat s (p_loc u))) O_N := by
    have hτ : ContDiff ℝ ∞ (fun u => kinkTauHat s (p_loc u)) :=
      (contDiff_kinkTauHat s).comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹)
    have h0 : ContDiff ℝ ∞ (fun u => kinkTauHat s (p_loc u) 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hτ
    have h1 : ContDiff ℝ ∞ (fun u => kinkTauHat s (p_loc u) 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hτ
    have h2 : ContDiff ℝ ∞ (fun u => kinkTauHat s (p_loc u) 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hτ
    have hden_ne : ∀ u ∈ O_N, 1 + kinkTauHat s (p_loc u) 0 ≠ 0 := fun u hu =>
      kinkTauHat_ne_neg_e0_of_ne_zero s (smul_ne_zero (inv_ne_zero hε_pos.ne') (sub_ne_zero.mpr hu.2))
    constructor
    · exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
        fin_cases i
        · exact h1.neg.contDiffOn
        · exact contDiffOn_const.sub ((h1.pow 2).contDiffOn.div (contDiffOn_const.add h0.contDiffOn) hden_ne)
        · exact ((h1.mul h2).neg.contDiffOn).div (contDiffOn_const.add h0.contDiffOn) hden_ne)
    · exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
        fin_cases i
        · exact h2.neg.contDiffOn
        · exact ((h1.mul h2).neg.contDiffOn).div (contDiffOn_const.add h0.contDiffOn) hden_ne
        · exact contDiffOn_const.sub ((h2.pow 2).contDiffOn.div (contDiffOn_const.add h0.contDiffOn) hden_ne))
  have hGS_N := hGS_build O_N hON_open Set.diff_subset
    (fun u => houseN1 (kinkTauHat s (p_loc u))) (fun u => houseN2 (kinkTauHat s (p_loc u)))
    hvN_sm.1 hvN_sm.2 (fun u hu => houseN_orthonormal (kinkTauHat_norm_sq s _)
      (kinkTauHat_ne_neg_e0_of_ne_zero s (smul_ne_zero (inv_ne_zero hε_pos.ne') (sub_ne_zero.mpr hu.2))))
  let O_P : Set (Euc 2) := Metric.ball u₀ (3 * ε / 4)
  have hOP_open : IsOpen O_P := Metric.isOpen_ball
  have hvP_sm : ContDiffOn ℝ ∞ (fun u => houseP1 (kinkTauHat s (p_loc u))) O_P ∧
      ContDiffOn ℝ ∞ (fun u => houseP2 (kinkTauHat s (p_loc u))) O_P := by
    have hτ : ContDiff ℝ ∞ (fun u => kinkTauHat s (p_loc u)) :=
      (contDiff_kinkTauHat s).comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹)
    have h0 : ContDiff ℝ ∞ (fun u => kinkTauHat s (p_loc u) 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hτ
    have h1 : ContDiff ℝ ∞ (fun u => kinkTauHat s (p_loc u) 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hτ
    have h2 : ContDiff ℝ ∞ (fun u => kinkTauHat s (p_loc u) 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hτ
    have hden_ne : ∀ u ∈ O_P, 1 - kinkTauHat s (p_loc u) 0 ≠ 0 := fun u hu => by
      refine kinkTauHat_ne_e0_of_norm_le_three_quarters s ?_
      have h1 : ‖u - u₀‖ < 3 * ε / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hu
      dsimp only [p_loc]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, inv_mul_le_iff₀ hε_pos]; linarith
    constructor
    · exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
        fin_cases i
        · exact h1.contDiffOn
        · exact contDiffOn_const.sub ((h1.pow 2).contDiffOn.div (contDiffOn_const.sub h0.contDiffOn) hden_ne)
        · exact ((h1.mul h2).neg.contDiffOn).div (contDiffOn_const.sub h0.contDiffOn) hden_ne)
    · exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
        fin_cases i
        · exact h2.neg.contDiffOn
        · exact ((h1.mul h2).contDiffOn).div (contDiffOn_const.sub h0.contDiffOn) hden_ne
        · exact (contDiffOn_const.sub ((h2.pow 2).contDiffOn.div (contDiffOn_const.sub h0.contDiffOn) hden_ne)).neg)
  have hGS_P := hGS_build O_P hOP_open (Metric.ball_subset_ball (by linarith))
    (fun u => houseP1 (kinkTauHat s (p_loc u))) (fun u => houseP2 (kinkTauHat s (p_loc u)))
    hvP_sm.1 hvP_sm.2 (fun u hu => houseP_orthonormal (kinkTauHat_norm_sq s _) (by
      refine kinkTauHat_ne_e0_of_norm_le_three_quarters s ?_
      have h1 : ‖u - u₀‖ < 3 * ε / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hu
      dsimp only [p_loc]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos, inv_mul_le_iff₀ hε_pos]; linarith))
  -- Exact definitions of `ηN₀_loc, ηN₁_loc`, `ηN₀, ηN₁`, and `ηP₀, ηP₁`:
  let wN0 : Euc 2 → Euc T.N := fun u => F_op u (houseN1 (kinkTauHat s (p_loc u)))
  let wN1 : Euc 2 → Euc T.N := fun u => F_op u (houseN2 (kinkTauHat s (p_loc u)))
  let ηN₀_loc : Euc 2 → Euc T.N := fun u => ‖wN0 u‖⁻¹ • wN0 u
  let ηN₁_loc : Euc 2 → Euc T.N := fun u =>
    ‖wN1 u - ⟪ηN₀_loc u, wN1 u⟫ • ηN₀_loc u‖⁻¹ • (wN1 u - ⟪ηN₀_loc u, wN1 u⟫ • ηN₀_loc u)
  let ηN₀ : Euc 2 → Euc T.N := fun u => if ‖u - u₀‖ < 4 * ε then ηN₀_loc u else ν₀ u
  let ηN₁ : Euc 2 → Euc T.N := fun u => if ‖u - u₀‖ < 4 * ε then ηN₁_loc u else ν₁ u
  let wP0 : Euc 2 → Euc T.N := fun u => F_op u (houseP1 (kinkTauHat s (p_loc u)))
  let wP1 : Euc 2 → Euc T.N := fun u => F_op u (houseP2 (kinkTauHat s (p_loc u)))
  let ηP₀ : Euc 2 → Euc T.N := fun u => ‖wP0 u‖⁻¹ • wP0 u
  let ηP₁ : Euc 2 → Euc T.N := fun u =>
    ‖wP1 u - ⟪ηP₀ u, wP1 u⟫ • ηP₀ u‖⁻¹ • (wP1 u - ⟪ηP₀ u, wP1 u⟫ • ηP₀ u)
  -- Verify `ηN₀_loc u = ν₀ u` and `ηN₁_loc u = ν₁ u` on the overlap `3 * ε < ‖u - u₀‖ < 4 * ε`!
  have hηN_overlap : ∀ u : Euc 2, 3 * ε < ‖u - u₀‖ → ‖u - u₀‖ < 4 * ε →
      ηN₀_loc u = ν₀ u ∧ ηN₁_loc u = ν₁ u := by
    intro u hlo hhi
    have hp_out : p_loc u ∉ Metric.ball (0 : Euc 2) 3 := by
      dsimp only [p_loc]; rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos,
        not_lt, le_inv_mul_iff₀ hε_pos]; linarith
    have hz_flat : z_loc u = flatPlane (u - u₀) := by
      dsimp only [z_loc]; rw [kinkMap_eq_flatPlane_outside s hp_out]
      ext i; fin_cases i <;> simp [flatPlane, p_loc, smul_eq_mul, mul_inv_cancel_left₀ hε_pos.ne']
    have hτ_e0 : kinkTauHat s (p_loc u) = WithLp.toLp 2 ![(1 : ℝ), 0, 0] := kinkTauHat_eq_e0_outside s hp_out
    have hL1 : lift3to4CLM (houseN1 (kinkTauHat s (p_loc u))) = EuclideanSpace.single 2 (1 : ℝ) := by
      rw [hτ_e0, houseN_at_e0.1]; ext i; fin_cases i <;> simp [lift3to4CLM]
    have hL2 : lift3to4CLM (houseN2 (kinkTauHat s (p_loc u))) = EuclideanSpace.single 3 (1 : ℝ) := by
      rw [hτ_e0, houseN_at_e0.2]; ext i; fin_cases i <;> simp [lift3to4CLM]
    have hfd_flat := (hΦΨ_flat_fd (u - u₀) (by linarith)).fderiv
    have hfd1 : fderiv ℝ (T.Φ ∘ Ψ) (z_loc u) (lift3to4CLM (houseN1 (kinkTauHat s (p_loc u)))) = ν₀ u := by
      rw [hz_flat, hL1, hfd_flat]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, add_sub_cancel]
      have hp0 : pL (EuclideanSpace.single 2 (1 : ℝ)) = 0 := by ext i; fin_cases i <;> simp [pL]
      rw [hp0, map_zero, zero_add]
      change (1 : ℝ) • ν₀ u + (0 : ℝ) • ν₁ u = ν₀ u; simp
    have hfd2 : fderiv ℝ (T.Φ ∘ Ψ) (z_loc u) (lift3to4CLM (houseN2 (kinkTauHat s (p_loc u)))) = ν₁ u := by
      rw [hz_flat, hL2, hfd_flat]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, add_sub_cancel]
      have hp0 : pL (EuclideanSpace.single 3 (1 : ℝ)) = 0 := by ext i; fin_cases i <;> simp [pL]
      rw [hp0, map_zero, zero_add]
      change (0 : ℝ) • ν₀ u + (1 : ℝ) • ν₁ u = ν₁ u; simp
    have hev_g : g_new =ᶠ[𝓝 u] g := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hlo] with x hx
      exact hgnew_eq_g_outside x hx.le
    have hgu_eq : g_new u = g u := hev_g.self_of_nhds
    have hfd_g_eq : fderiv ℝ (T.Φ ∘ g_new) u = fderiv ℝ (T.Φ ∘ g) u :=
      (show (T.Φ ∘ g_new) =ᶠ[𝓝 u] (T.Φ ∘ g) from hev_g.mono fun x hx => congrArg T.Φ hx).fderiv_eq
    have hu_R : u ∈ Metric.ball (0 : Euc 2) R_ext := mem_ball_zero_iff.mpr (by
      have := norm_add_le u₀ (u - u₀); rw [add_sub_cancel] at this; linarith)
    have hνu := hν_props u hu_R
    have hgu_at := hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall hu_R)))
    have hgu_U₀ := T.U₁_subset_U₀ (hgnew_in_U₁ u (Metric.ball_subset_closedBall hu_R))
    have hwN0_eq : wN0 u = ν₀ u := by
      dsimp only [wN0, F_op]; rw [hfd1]
      exact (manNormalProj_specs T hgu_at hgu_U₀ (hgnew_imm u (hcbR_U₁ (Metric.ball_subset_closedBall hu_R))) (ν₀ u)).2.2.1
        (hgu_eq.symm ▸ hνu.2.2.2.1) (fun h => by rw [hfd_g_eq]; exact (hνu.2.2.2.2.2 h).1)
    have hwN1_eq : wN1 u = ν₁ u := by
      dsimp only [wN1, F_op]; rw [hfd2]
      exact (manNormalProj_specs T hgu_at hgu_U₀ (hgnew_imm u (hcbR_U₁ (Metric.ball_subset_closedBall hu_R))) (ν₁ u)).2.2.1
        (hgu_eq.symm ▸ hνu.2.2.2.2.1) (fun h => by rw [hfd_g_eq]; exact (hνu.2.2.2.2.2 h).2)
    have h0 : ηN₀_loc u = ν₀ u := by dsimp only [ηN₀_loc]; rw [hwN0_eq, hνu.1, inv_one, one_smul]
    have h1 : ηN₁_loc u = ν₁ u := by
      dsimp only [ηN₁_loc]; rw [h0, hwN1_eq, hνu.2.2.1, zero_smul, sub_zero, hνu.2.1, inv_one, one_smul]
    exact ⟨h0, h1⟩
  -- Smoothness and frame properties of `(ηN₀, ηN₁)` on the punctured ball `B_punc := ball 0 R_ext \ {u₀}`!
  let B_punc : Set (Euc 2) := Metric.ball (0 : Euc 2) R_ext \ {u₀}
  have hηN_sm : ContDiffOn ℝ ∞ ηN₀ B_punc ∧ ContDiffOn ℝ ∞ ηN₁ B_punc := by
    have hboth : ∀ u ∈ B_punc, ContDiffAt ℝ ∞ ηN₀ u ∧ ContDiffAt ℝ ∞ ηN₁ u := fun u hu => by
      by_cases hlt : ‖u - u₀‖ < 4 * ε
      · have huON : u ∈ O_N := ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt), hu.2⟩
        have hev0 : ηN₀ =ᶠ[𝓝 u] ηN₀_loc := by
          filter_upwards [hON_open.mem_nhds huON] with x hx
          have hx' : ‖x - u₀‖ < 4 * ε := by simpa [Metric.mem_ball, dist_eq_norm] using hx.1
          dsimp only [ηN₀]; rw [if_pos hx']
        have hev1 : ηN₁ =ᶠ[𝓝 u] ηN₁_loc := by
          filter_upwards [hON_open.mem_nhds huON] with x hx
          have hx' : ‖x - u₀‖ < 4 * ε := by simpa [Metric.mem_ball, dist_eq_norm] using hx.1
          dsimp only [ηN₁]; rw [if_pos hx']
        exact ⟨(hGS_N.1.contDiffAt (hON_open.mem_nhds huON)).congr_of_eventuallyEq hev0,
               (hGS_N.2.1.contDiffAt (hON_open.mem_nhds huON)).congr_of_eventuallyEq hev1⟩
      · have hO_out : IsOpen {x : Euc 2 | 3 * ε < ‖x - u₀‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        have hu_out : 3 * ε < ‖u - u₀‖ := by push Not at hlt; linarith
        have hev0 : ηN₀ =ᶠ[𝓝 u] ν₀ := by
          filter_upwards [hO_out.mem_nhds hu_out] with x hx
          dsimp only [ηN₀]; split_ifs with hx4
          · exact (hηN_overlap x hx hx4).1
          · rfl
        have hev1 : ηN₁ =ᶠ[𝓝 u] ν₁ := by
          filter_upwards [hO_out.mem_nhds hu_out] with x hx
          dsimp only [ηN₁]; split_ifs with hx4
          · exact (hηN_overlap x hx hx4).2
          · rfl
        exact ⟨(hν₀_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hu.1)).congr_of_eventuallyEq hev0,
               (hν₁_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hu.1)).congr_of_eventuallyEq hev1⟩
    exact ⟨fun u hu => (hboth u hu).1.contDiffWithinAt, fun u hu => (hboth u hu).2.contDiffWithinAt⟩
  have hηN_props : ∀ u ∈ B_punc,
      ‖ηN₀ u‖ = 1 ∧ ‖ηN₁ u‖ = 1 ∧ ⟪ηN₀ u, ηN₁ u⟫ = 0 ∧
      T.P_tan (g_new u) (ηN₀ u) = ηN₀ u ∧ T.P_tan (g_new u) (ηN₁ u) = ηN₁ u ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g_new) u h, ηN₀ u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g_new) u h, ηN₁ u⟫ = 0 := by
    intro u hu
    by_cases hlt : ‖u - u₀‖ < 4 * ε
    · dsimp only [ηN₀, ηN₁]; rw [if_pos hlt, if_pos hlt]
      have hpt := hGS_N.2.2.2.2.2 u ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt), hu.2⟩
      exact hpt.2.2
    · dsimp only [ηN₀, ηN₁]; rw [if_neg hlt, if_neg hlt]
      have hlo : 3 * ε < ‖u - u₀‖ := by push Not at hlt; linarith
      have hev_g : g_new =ᶠ[𝓝 u] g := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hlo] with x hx
        exact hgnew_eq_g_outside x hx.le
      have hgu_eq : g_new u = g u := hev_g.self_of_nhds
      have hfd_eq : fderiv ℝ (T.Φ ∘ g_new) u = fderiv ℝ (T.Φ ∘ g) u :=
        (show (T.Φ ∘ g_new) =ᶠ[𝓝 u] (T.Φ ∘ g) from hev_g.mono fun x hx => congrArg T.Φ hx).fderiv_eq
      rw [hgu_eq, hfd_eq]; exact hν_props u hu.1
  -- Exact transition `det(ν' → ηN) = +1` on connected `B_punc`, `det(ηP → ηN) = +1` on `‖u - u₀‖ = ε / 2`,
  -- and `det(ν' → ηP) = +1` on `O_P`!
  let det_ν'ηN : Euc 2 → ℝ := fun u =>
    ⟪ν₀' u, ηN₀ u⟫ * ⟪ν₁' u, ηN₁ u⟫ - ⟪ν₁' u, ηN₀ u⟫ * ⟪ν₀' u, ηN₁ u⟫
  have hdet_ν'ηN_one : ∀ u ∈ B_punc, det_ν'ηN u = 1 := by
    have hpm : ∀ u ∈ B_punc, det_ν'ηN u = 1 ∨ det_ν'ηN u = -1 := fun u hu =>
      (normalFrame_transition_algebra T
        (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall hu.1))))
        (T.U₁_subset_U₀ (hgnew_in_U₁ u (Metric.ball_subset_closedBall hu.1)))
        (hgnew_imm u (hcbR_U₁ (Metric.ball_subset_closedBall hu.1)))
        (hν'_props u hu.1) (hηN_props u hu)).2.2.2.1
    let u_col : Euc 2 := (127 / 128 : ℝ) • euc2Unit 0
    have hucol_norm : ‖u_col‖ = 127 / 128 := by simp [u_col, norm_smul, euc2Unit_norm]
    have hucol_out : ¬ ‖u_col - u₀‖ < 4 * ε := by
      have htr := norm_add_le u₀ (u_col - u₀); rw [add_sub_cancel, hucol_norm] at htr; linarith
    have hucol_B : u_col ∈ B_punc := ⟨mem_ball_zero_iff.mpr (by rw [hucol_norm]; linarith), fun h => by
      rw [h] at hucol_norm; linarith⟩
    have hcol_det1 : det_ν'ηN u_col = 1 := by
      have hucol_3 : 3 * ε < ‖u_col - u₀‖ := by push Not at hucol_out; linarith [hε_pos]
      have hev_g : g_new =ᶠ[𝓝 u_col] g := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
          (show 3 * ε < ‖id u_col - u₀‖ from hucol_3)] with x hx; exact hgnew_eq_g_outside x hx.le
      have hcol_gnew_eq : collarGSNormal0 T g_new φ u_col = collarGSNormal0 T g φ u_col ∧
          collarGSNormal1 T g_new φ u_col = collarGSNormal1 T g φ u_col := by
        have hmp : ∀ v, manNormalProj T g_new u_col v = manNormalProj T g u_col v :=
          manNormalProj_eq_of_eventuallyEq T hev_g
        exact ⟨by simp only [collarGSNormal0, hmp], by simp only [collarGSNormal1, collarGSNormal0, hmp]⟩
      have hη_eq : ηN₀ u_col = ν₀ u_col ∧ ηN₁ u_col = ν₁ u_col := by
        dsimp only [ηN₀, ηN₁]; rw [if_neg hucol_out, if_neg hucol_out]; exact ⟨rfl, rfl⟩
      have hμ_props := (collarGSNormal_props T hφ_sm hφ_bij hR_gt1 hR_le
        (fun x _ h2 => T.U₁_subset_U₀ (hg_in_U₁ x (mem_closedBall_zero_iff.mpr h2.le)))
        (fun x h1 h2 => hg_eq x h1.le h2.le)).2.2.2.2 u_col ⟨by rw [hucol_norm]; norm_num, by rw [hucol_norm]; linarith⟩
      have hν_to_μ := hdet_pos u_col (by rw [hucol_norm]; norm_num) (by rw [hucol_norm]; linarith)
      have hν'_to_μ := hdet'_pos u_col (by rw [hucol_norm]; norm_num) (by rw [hucol_norm]; linarith)
      rw [hcol_gnew_eq.1, hcol_gnew_eq.2] at hν'_to_μ
      -- `det(ν' → ν) = det(ν' → μ) * det(μ → ν) = 1 * 1 = 1`!
      have hgu_at := hg_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall hucol_B.1)))
      have hgu_U₀ := T.U₁_subset_U₀ (hg_in_U₁ u_col (Metric.ball_subset_closedBall hucol_B.1))
      have hμ_fr : ‖collarGSNormal0 T g φ u_col‖ = 1 ∧ ‖collarGSNormal1 T g φ u_col‖ = 1 ∧
          ⟪collarGSNormal0 T g φ u_col, collarGSNormal1 T g φ u_col⟫ = 0 ∧
          T.P_tan (g u_col) (collarGSNormal0 T g φ u_col) = collarGSNormal0 T g φ u_col ∧
          T.P_tan (g u_col) (collarGSNormal1 T g φ u_col) = collarGSNormal1 T g φ u_col ∧
          ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g) u_col h, collarGSNormal0 T g φ u_col⟫ = 0 ∧
            ⟪fderiv ℝ (T.Φ ∘ g) u_col h, collarGSNormal1 T g φ u_col⟫ = 0 :=
        ⟨hμ_props.2.2.2.2.2.1, hμ_props.2.2.2.2.2.2.1, hμ_props.2.2.2.2.2.2.2.1,
         hμ_props.2.2.2.2.2.2.2.2.1, hμ_props.2.2.2.2.2.2.2.2.2.1, hμ_props.2.2.2.2.2.2.2.2.2.2⟩
      have hν'_fr : ‖ν₀' u_col‖ = 1 ∧ ‖ν₁' u_col‖ = 1 ∧ ⟪ν₀' u_col, ν₁' u_col⟫ = 0 ∧
          T.P_tan (g u_col) (ν₀' u_col) = ν₀' u_col ∧ T.P_tan (g u_col) (ν₁' u_col) = ν₁' u_col ∧
          ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g) u_col h, ν₀' u_col⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g) u_col h, ν₁' u_col⟫ = 0 := by
        have h := hν'_props u_col hucol_B.1
        have hgu : g_new u_col = g u_col := hev_g.self_of_nhds
        have hfd : fderiv ℝ (T.Φ ∘ g_new) u_col = fderiv ℝ (T.Φ ∘ g) u_col :=
          (show (T.Φ ∘ g_new) =ᶠ[𝓝 u_col] (T.Φ ∘ g) from hev_g.mono fun x hx => congrArg T.Φ hx).fderiv_eq
        rwa [hgu, hfd] at h
      have hμ_to_ν : ⟪collarGSNormal0 T g φ u_col, ν₀ u_col⟫ * ⟪collarGSNormal1 T g φ u_col, ν₁ u_col⟫ -
          ⟪collarGSNormal1 T g φ u_col, ν₀ u_col⟫ * ⟪collarGSNormal0 T g φ u_col, ν₁ u_col⟫ = 1 := by
        rw [real_inner_comm (ν₀ u_col), real_inner_comm (ν₁ u_col),
          real_inner_comm (ν₀ u_col), real_inner_comm (ν₁ u_col)]
        linarith
      have hmul := (normalFrame_transition_mul T hgu_at hgu_U₀ hμ_props.1 hν'_fr hμ_fr
        (hν_props u_col hucol_B.1) hν'_to_μ hμ_to_ν).1
      dsimp only [det_ν'ηN]; rw [hη_eq.1, hη_eq.2]; exact hmul
    have hcont : ContinuousOn det_ν'ηN B_punc :=
      (((hν₀'_sm.continuousOn.mono Set.diff_subset).inner hηN_sm.1.continuousOn).mul
        ((hν₁'_sm.continuousOn.mono Set.diff_subset).inner hηN_sm.2.continuousOn)).sub
      (((hν₁'_sm.continuousOn.mono Set.diff_subset).inner hηN_sm.1.continuousOn).mul
        ((hν₀'_sm.continuousOn.mono Set.diff_subset).inner hηN_sm.2.continuousOn))
    intro u hu
    by_contra hne
    have hneg : det_ν'ηN u = -1 := (hpm u hu).resolve_left hne
    have him := (isPreconnected_ball_diff_singleton_2d hu₀_R).image det_ν'ηN hcont
    have hsub : det_ν'ηN '' B_punc ⊆ Set.Iio 0 ∪ Set.Ioi 0 := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hpm x hx with h | h
      · exact Or.inr (by rw [h]; norm_num)
      · exact Or.inl (by rw [h]; norm_num)
    rcases him (Set.Iio 0) (Set.Ioi 0) isOpen_Iio isOpen_Ioi hsub
      ⟨-1, ⟨u, hu, hneg⟩, by norm_num⟩ ⟨1, ⟨u_col, hucol_B, hcol_det1⟩, by norm_num⟩ with ⟨t, _, h1, h2⟩
    linarith [show t < 0 from h1, show 0 < t from h2]
  -- Exact transition `(ηP → ηN)` on the circle `u_circ t := u₀ + (ε / 2) • euc2Unit t`!
  let u_circ : ℝ → Euc 2 := fun t => u₀ + (ε / 2) • euc2Unit t
  have hucirc_norm : ∀ t, ‖u_circ t - u₀‖ = ε / 2 := fun t => by
    dsimp only [u_circ]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos),
      euc2Unit_norm, mul_one]
  have hucirc_p : ∀ t, p_loc (u_circ t) = (1 / 2 : ℝ) • euc2Unit t := fun t => by
    dsimp only [p_loc, u_circ]; rw [add_sub_cancel_left, smul_smul]; congr 1; field_simp [hε_pos.ne']
  have hucirc_OP : ∀ t, u_circ t ∈ O_P := fun t => by
    rw [Metric.mem_ball, dist_eq_norm, hucirc_norm t]; linarith
  have hucirc_ON : ∀ t, u_circ t ∈ O_N := fun t =>
    ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm, hucirc_norm t]; linarith),
     fun h => by have := hucirc_norm t; rw [h, sub_self, norm_zero] at this; linarith⟩
  have hucirc_Bp : ∀ t, u_circ t ∈ B_punc := fun t =>
    ⟨mem_ball_zero_iff.mpr (by have := norm_add_le u₀ (u_circ t - u₀); rw [add_sub_cancel, hucirc_norm t] at this; linarith),
     (hucirc_ON t).2⟩
  -- Pointwise exact algebra on `u_circ t`: `det(ηP → ηN) = +1` AND `(ηP → ηN)` = upper-triangular image of `(c, s)`!
  let c_h : ℝ → ℝ := fun t => ⟪houseP1 (kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t)), houseN1 (kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t))⟫
  let s_h : ℝ → ℝ := fun t => ⟪houseP2 (kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t)), houseN1 (kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t))⟫
  let r11 : ℝ → ℝ := fun t => ‖wP0 (u_circ t)‖
  let r12 : ℝ → ℝ := fun t => ⟪ηP₀ (u_circ t), wP1 (u_circ t)⟫
  let r22 : ℝ → ℝ := fun t => ‖wP1 (u_circ t) - ⟪ηP₀ (u_circ t), wP1 (u_circ t)⟫ • ηP₀ (u_circ t)‖
  have hηP_ηN_circle : ∀ t : ℝ,
      (⟪ηP₀ (u_circ t), ηN₀ (u_circ t)⟫ * ⟪ηP₁ (u_circ t), ηN₁ (u_circ t)⟫ -
       ⟪ηP₁ (u_circ t), ηN₀ (u_circ t)⟫ * ⟪ηP₀ (u_circ t), ηN₁ (u_circ t)⟫ = 1) ∧
      WithLp.toLp 2 ![⟪ηP₀ (u_circ t), ηN₀ (u_circ t)⟫, ⟪ηP₁ (u_circ t), ηN₀ (u_circ t)⟫] =
        (let v : Euc 2 := WithLp.toLp 2 ![r11 t * c_h t + r12 t * s_h t, r22 t * s_h t]; ‖v‖⁻¹ • v) := by
    intro t
    have hlt4 : ‖u_circ t - u₀‖ < 4 * ε := by rw [hucirc_norm t]; linarith
    have hηN_eq : ηN₀ (u_circ t) = ηN₀_loc (u_circ t) ∧ ηN₁ (u_circ t) = ηN₁_loc (u_circ t) := by
      dsimp only [ηN₀, ηN₁]; rw [if_pos hlt4, if_pos hlt4]; exact ⟨rfl, rfl⟩
    set τ := kinkTauHat s (p_loc (u_circ t))
    have hτ_eq : τ = kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t) := by dsimp only [τ]; rw [hucirc_p t]
    have hτ_sq : τ 0 ^ 2 + τ 1 ^ 2 + τ 2 ^ 2 = 1 := kinkTauHat_norm_sq s _
    have h1m : 1 - τ 0 ≠ 0 := kinkTauHat_ne_e0_of_norm_le_three_quarters s (by
      rw [hucirc_p t, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), euc2Unit_norm]; norm_num)
    have h1p : 1 + τ 0 ≠ 0 := kinkTauHat_ne_neg_e0_of_ne_zero s (by
      rw [hucirc_p t]; exact smul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by rw [euc2Unit_norm]; norm_num)))
    have hcd_ne : τ 1 ^ 2 + τ 2 ^ 2 ≠ 0 := fun h0 => by
      have : (1 - τ 0) * (1 + τ 0) = 0 := by nlinarith [hτ_sq]
      rcases mul_eq_zero.mp this with h | h
      · exact h1m h
      · exact h1p h
    have hht := householder_transition_exact hτ_sq hcd_ne
    have hP_on := houseP_orthonormal hτ_sq h1m
    have hN_on := houseN_orthonormal hτ_sq h1p
    -- Decompose `houseN1 τ` and `houseN2 τ` in orthonormal basis `(τ, houseP1 τ, houseP2 τ)` of `ℝ³`:
    have hdecomp3 : ∀ x : Euc 3, ⟪τ, x⟫ = 0 →
        x = ⟪houseP1 τ, x⟫ • houseP1 τ + ⟪houseP2 τ, x⟫ • houseP2 τ := fun x hox => by
      let B3 : Fin 3 → Euc 3 := ![τ, houseP1 τ, houseP2 τ]
      have hτ_n : ‖τ‖ = 1 := by
        have hsq : ‖τ‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simpa [Real.norm_eq_abs, sq_abs] using hτ_sq
        nlinarith [norm_nonneg τ]
      have hp1_t : ⟪houseP1 τ, τ⟫ = 0 := by rw [real_inner_comm]; exact hP_on.1
      have hp2_t : ⟪houseP2 τ, τ⟫ = 0 := by rw [real_inner_comm]; exact hP_on.2.1
      have hp2_1 : ⟪houseP2 τ, houseP1 τ⟫ = 0 := by rw [real_inner_comm]; exact hP_on.2.2.2.2
      have hli : LinearIndependent ℝ B3 := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have hsum : a 0 • τ + a 1 • houseP1 τ + a 2 • houseP2 τ = 0 := by
          simpa [Fin.sum_univ_three, B3] using ha
        have ha0 : a 0 = 0 := by
          have := congrArg (fun z => ⟪τ, z⟫) hsum
          simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq, hτ_n,
            hP_on.1, hP_on.2.1] at this; linarith
        have ha1 : a 1 = 0 := by
          have := congrArg (fun z => ⟪houseP1 τ, z⟫) hsum
          simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq, hP_on.2.2.1,
            hp1_t, hP_on.2.2.2.2] at this; linarith
        have ha2 : a 2 = 0 := by
          have := congrArg (fun z => ⟪houseP2 τ, z⟫) hsum
          simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq, hP_on.2.2.2.1,
            hp2_t, hp2_1] at this; linarith
        intro i; fin_cases i <;> assumption
      have htop : Submodule.span ℝ (Set.range B3) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin])
      let bas := Module.Basis.mk hli htop.ge
      have hrepr : ∑ i : Fin 3, bas.repr x i • B3 i = x := by simpa [bas] using bas.sum_repr x
      have hx_eq : bas.repr x 0 • τ + bas.repr x 1 • houseP1 τ + bas.repr x 2 • houseP2 τ = x := by
        simpa [Fin.sum_univ_three, B3] using hrepr
      have h0 : bas.repr x 0 = 0 := by
        have := congrArg (fun z => ⟪τ, z⟫) hx_eq
        simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hτ_n, hP_on.1, hP_on.2.1, hox] at this
        linarith
      have h1 : bas.repr x 1 = ⟪houseP1 τ, x⟫ := by
        have := congrArg (fun z => ⟪houseP1 τ, z⟫) hx_eq
        simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hP_on.2.2.1,
          hp1_t, hP_on.2.2.2.2] at this
        linarith
      have h2 : bas.repr x 2 = ⟪houseP2 τ, x⟫ := by
        have := congrArg (fun z => ⟪houseP2 τ, z⟫) hx_eq
        simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hP_on.2.2.2.1,
          hp2_t, hp2_1] at this
        linarith
      rw [h0, zero_smul, zero_add, h1, h2] at hx_eq; exact hx_eq.symm
    have hN1_dec : houseN1 τ = c_h t • houseP1 τ + s_h t • houseP2 τ := by
      have h := hdecomp3 (houseN1 τ) hN_on.1; rwa [hτ_eq] at h ⊢
    have hN2_dec : houseN2 τ = (-s_h t) • houseP1 τ + c_h t • houseP2 τ := by
      have h := hdecomp3 (houseN2 τ) hN_on.2.1
      have h1 : ⟪houseP1 τ, houseN2 τ⟫ = -s_h t := by
        dsimp only [s_h]; rw [← hτ_eq, hht.2.1, hht.2.2.1]; ring
      have h2 : ⟪houseP2 τ, houseN2 τ⟫ = c_h t := by
        dsimp only [c_h]; rw [← hτ_eq, hht.1, hht.2.2.2]
      rw [h1, h2] at h; exact h
    have hP_pt := hGS_P.2.2.2.2.2 (u_circ t) (hucirc_OP t)
    have hN_pt := hGS_N.2.2.2.2.2 (u_circ t) (hucirc_ON t)
    have hwP0_eq : wP0 (u_circ t) = r11 t • ηP₀ (u_circ t) := by
      dsimp only [ηP₀, r11]; rw [smul_smul, mul_inv_cancel₀ hP_pt.1.ne', one_smul]
    have hwP1_eq : wP1 (u_circ t) = r12 t • ηP₀ (u_circ t) + r22 t • ηP₁ (u_circ t) := by
      have h1 : wP1 (u_circ t) - r12 t • ηP₀ (u_circ t) = r22 t • ηP₁ (u_circ t) := by
        have hpos : 0 < r22 t := hP_pt.2.1
        change wP1 (u_circ t) - r12 t • ηP₀ (u_circ t) =
          r22 t • ((r22 t)⁻¹ • (wP1 (u_circ t) - r12 t • ηP₀ (u_circ t)))
        rw [smul_inv_smul₀ hpos.ne']
      rw [← h1]; abel
    have hwN0_eq : wN0 (u_circ t) =
        (r11 t * c_h t + r12 t * s_h t) • ηP₀ (u_circ t) + (r22 t * s_h t) • ηP₁ (u_circ t) := by
      change F_op (u_circ t) (houseN1 τ) = _
      rw [hN1_dec, hF_op_lin]
      change c_h t • wP0 (u_circ t) + s_h t • wP1 (u_circ t) = _
      rw [hwP0_eq, hwP1_eq]; module
    have hwN1_eq : wN1 (u_circ t) =
        (r11 t * (-s_h t) + r12 t * c_h t) • ηP₀ (u_circ t) + (r22 t * c_h t) • ηP₁ (u_circ t) := by
      change F_op (u_circ t) (houseN2 τ) = _
      rw [hN2_dec, hF_op_lin]
      change (-s_h t) • wP0 (u_circ t) + c_h t • wP1 (u_circ t) = _
      rw [hwP0_eq, hwP1_eq]; module
    have hηP0_n : ‖ηP₀ (u_circ t)‖ = 1 := hP_pt.2.2.1
    have hηP1_n : ‖ηP₁ (u_circ t)‖ = 1 := hP_pt.2.2.2.1
    have hηP01 : ⟪ηP₀ (u_circ t), ηP₁ (u_circ t)⟫ = 0 := hP_pt.2.2.2.2.1
    have hηP10 : ⟪ηP₁ (u_circ t), ηP₀ (u_circ t)⟫ = 0 := by rw [real_inner_comm]; exact hηP01
    set v_vec : Euc 2 := WithLp.toLp 2 ![r11 t * c_h t + r12 t * s_h t, r22 t * s_h t]
    have hnorm_wN0 : ‖wN0 (u_circ t)‖ = ‖v_vec‖ := by
      have hsq1 : ‖wN0 (u_circ t)‖ ^ 2 = (r11 t * c_h t + r12 t * s_h t) ^ 2 + (r22 t * s_h t) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hwN0_eq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hηP0_n, hηP1_n, hηP01, hηP10]; ring
      have hsq2 : ‖v_vec‖ ^ 2 = (r11 t * c_h t + r12 t * s_h t) ^ 2 + (r22 t * s_h t) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [v_vec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (wN0 (u_circ t)), norm_nonneg v_vec]
    have hcoord0 : ⟪ηP₀ (u_circ t), ηN₀ (u_circ t)⟫ = ‖v_vec‖⁻¹ * (r11 t * c_h t + r12 t * s_h t) := by
      rw [hηN_eq.1]; dsimp only [ηN₀_loc]; rw [hnorm_wN0, hwN0_eq]
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hηP0_n, hηP01]; ring
    have hcoord1 : ⟪ηP₁ (u_circ t), ηN₀ (u_circ t)⟫ = ‖v_vec‖⁻¹ * (r22 t * s_h t) := by
      rw [hηN_eq.1]; dsimp only [ηN₀_loc]; rw [hnorm_wN0, hwN0_eq]
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hηP1_n, hηP10]; ring
    -- Compute `det(ηP → ηN) > 0` (hence `= +1`!):
    set a11 := ‖wN0 (u_circ t)‖
    set a12 := ⟪ηN₀_loc (u_circ t), wN1 (u_circ t)⟫
    set a22 := ‖wN1 (u_circ t) - a12 • ηN₀_loc (u_circ t)‖
    have ha11_pos : 0 < a11 := hN_pt.1
    have ha22_pos : 0 < a22 := hN_pt.2.1
    have hcs_sq : c_h t ^ 2 + s_h t ^ 2 = 1 := by
      dsimp only [c_h, s_h]; rw [← hτ_eq, hht.1, hht.2.2.1]; field_simp [hcd_ne]; ring
    have hwN0_inP : ⟪ηP₀ (u_circ t), wN0 (u_circ t)⟫ = r11 t * c_h t + r12 t * s_h t ∧
        ⟪ηP₁ (u_circ t), wN0 (u_circ t)⟫ = r22 t * s_h t := by
      rw [hwN0_eq]
      exact ⟨by simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hηP0_n, hηP01]; ring,
             by simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hηP1_n, hηP10]; ring⟩
    have hwN1_inP : ⟪ηP₀ (u_circ t), wN1 (u_circ t)⟫ = r11 t * (-s_h t) + r12 t * c_h t ∧
        ⟪ηP₁ (u_circ t), wN1 (u_circ t)⟫ = r22 t * c_h t := by
      rw [hwN1_eq]
      exact ⟨by simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hηP0_n, hηP01]; ring,
             by simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hηP1_n, hηP10]; ring⟩
    have hdet_pos_alg : 0 < ⟪ηP₀ (u_circ t), ηN₀ (u_circ t)⟫ * ⟪ηP₁ (u_circ t), ηN₁ (u_circ t)⟫ -
        ⟪ηP₁ (u_circ t), ηN₀ (u_circ t)⟫ * ⟪ηP₀ (u_circ t), ηN₁ (u_circ t)⟫ := by
      rw [hηN_eq.1, hηN_eq.2]
      have h00 : ⟪ηP₀ (u_circ t), ηN₀_loc (u_circ t)⟫ = a11⁻¹ * ⟪ηP₀ (u_circ t), wN0 (u_circ t)⟫ := by
        dsimp only [ηN₀_loc, a11]; rw [inner_smul_right]
      have h10 : ⟪ηP₁ (u_circ t), ηN₀_loc (u_circ t)⟫ = a11⁻¹ * ⟪ηP₁ (u_circ t), wN0 (u_circ t)⟫ := by
        dsimp only [ηN₀_loc, a11]; rw [inner_smul_right]
      have h01 : ⟪ηP₀ (u_circ t), ηN₁_loc (u_circ t)⟫ =
          a22⁻¹ * (⟪ηP₀ (u_circ t), wN1 (u_circ t)⟫ - a12 * ⟪ηP₀ (u_circ t), ηN₀_loc (u_circ t)⟫) := by
        dsimp only [ηN₁_loc, a22, a12]; rw [inner_smul_right, inner_sub_right, inner_smul_right]
      have h11 : ⟪ηP₁ (u_circ t), ηN₁_loc (u_circ t)⟫ =
          a22⁻¹ * (⟪ηP₁ (u_circ t), wN1 (u_circ t)⟫ - a12 * ⟪ηP₁ (u_circ t), ηN₀_loc (u_circ t)⟫) := by
        dsimp only [ηN₁_loc, a22, a12]; rw [inner_smul_right, inner_sub_right, inner_smul_right]
      rw [h01, h11, h00, h10, hwN0_inP.1, hwN0_inP.2, hwN1_inP.1, hwN1_inP.2]
      have hfac : a11⁻¹ * (r11 t * c_h t + r12 t * s_h t) *
            (a22⁻¹ * (r22 t * c_h t - a12 * (a11⁻¹ * (r22 t * s_h t)))) -
          a11⁻¹ * (r22 t * s_h t) *
            (a22⁻¹ * (r11 t * -s_h t + r12 t * c_h t - a12 * (a11⁻¹ * (r11 t * c_h t + r12 t * s_h t)))) =
          a11⁻¹ * a22⁻¹ * (r11 t * r22 t) * (c_h t ^ 2 + s_h t ^ 2) := by ring
      rw [hfac, hcs_sq, mul_one]
      exact mul_pos (mul_pos (inv_pos.mpr ha11_pos) (inv_pos.mpr ha22_pos)) (mul_pos hP_pt.1 hP_pt.2.1)
    have hdet_pm := (normalFrame_transition_algebra T
      (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall (hucirc_Bp t).1))))
      (T.U₁_subset_U₀ (hgnew_in_U₁ (u_circ t) (Metric.ball_subset_closedBall (hucirc_Bp t).1)))
      (hgnew_imm (u_circ t) (hcbR_U₁ (Metric.ball_subset_closedBall (hucirc_Bp t).1)))
      hP_pt.2.2 (hηN_props (u_circ t) (hucirc_Bp t))).2.2.2.1
    refine ⟨by rcases hdet_pm with h | h; exact h; linarith, ?_⟩
    ext i; fin_cases i
    · exact hcoord0
    · exact hcoord1
  -- Deduce `det(ν' → ηP) = +1` on the entire connected ball `O_P`!
  have hdet_ν'ηP_one : ∀ u ∈ O_P,
      ⟪ν₀' u, ηP₀ u⟫ * ⟪ν₁' u, ηP₁ u⟫ - ⟪ν₁' u, ηP₀ u⟫ * ⟪ν₀' u, ηP₁ u⟫ = 1 := by
    let fdet : Euc 2 → ℝ := fun u => ⟪ν₀' u, ηP₀ u⟫ * ⟪ν₁' u, ηP₁ u⟫ - ⟪ν₁' u, ηP₀ u⟫ * ⟪ν₀' u, ηP₁ u⟫
    have hOP_R : O_P ⊆ Metric.ball (0 : Euc 2) R_ext := fun u hu => mem_ball_zero_iff.mpr (by
      have h1 : ‖u - u₀‖ < 3 * ε / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hu
      have := norm_add_le u₀ (u - u₀); rw [add_sub_cancel] at this; linarith)
    have hpm : ∀ u ∈ O_P, fdet u = 1 ∨ fdet u = -1 := fun u hu =>
      (normalFrame_transition_algebra T
        (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall (hOP_R hu)))))
        (T.U₁_subset_U₀ (hgnew_in_U₁ u (Metric.ball_subset_closedBall (hOP_R hu))))
        (hgnew_imm u (hcbR_U₁ (Metric.ball_subset_closedBall (hOP_R hu))))
        (hν'_props u (hOP_R hu)) (hGS_P.2.2.2.2.2 u hu).2.2).2.2.2.1
    have hfdet0 : fdet (u_circ 0) = 1 := by
      have h1 := hdet_ν'ηN_one (u_circ 0) (hucirc_Bp 0)
      have h2 := (hηP_ηN_circle 0).1
      have h2_rev : ⟪ηN₀ (u_circ 0), ηP₀ (u_circ 0)⟫ * ⟪ηN₁ (u_circ 0), ηP₁ (u_circ 0)⟫ -
          ⟪ηN₁ (u_circ 0), ηP₀ (u_circ 0)⟫ * ⟪ηN₀ (u_circ 0), ηP₁ (u_circ 0)⟫ = 1 := by
        rw [real_inner_comm (ηP₀ _), real_inner_comm (ηP₁ _),
          real_inner_comm (ηP₀ _), real_inner_comm (ηP₁ _)]; linarith
      exact (normalFrame_transition_mul T
        (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall (hucirc_Bp 0).1))))
        (T.U₁_subset_U₀ (hgnew_in_U₁ (u_circ 0) (Metric.ball_subset_closedBall (hucirc_Bp 0).1)))
        (hgnew_imm (u_circ 0) (hcbR_U₁ (Metric.ball_subset_closedBall (hucirc_Bp 0).1)))
        (hν'_props (u_circ 0) (hucirc_Bp 0).1) (hηN_props (u_circ 0) (hucirc_Bp 0))
        (hGS_P.2.2.2.2.2 (u_circ 0) (hucirc_OP 0)).2.2 h1 h2_rev).1
    have hcont : ContinuousOn fdet O_P :=
      (((hν₀'_sm.continuousOn.mono hOP_R).inner hGS_P.1.continuousOn).mul
        ((hν₁'_sm.continuousOn.mono hOP_R).inner hGS_P.2.1.continuousOn)).sub
      (((hν₁'_sm.continuousOn.mono hOP_R).inner hGS_P.1.continuousOn).mul
        ((hν₀'_sm.continuousOn.mono hOP_R).inner hGS_P.2.1.continuousOn))
    intro u hu
    by_contra hne
    have hneg : fdet u = -1 := (hpm u hu).resolve_left hne
    have him := (convex_ball u₀ (3 * ε / 4)).isPreconnected.image fdet hcont
    have hsub : fdet '' O_P ⊆ Set.Iio 0 ∪ Set.Ioi 0 := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hpm x hx with h | h
      · exact Or.inr (by rw [h]; norm_num)
      · exact Or.inl (by rw [h]; norm_num)
    rcases him (Set.Iio 0) (Set.Ioi 0) isOpen_Iio isOpen_Ioi hsub
      ⟨-1, ⟨u, hu, hneg⟩, by norm_num⟩ ⟨1, ⟨u_circ 0, hucirc_OP 0, hfdet0⟩, by norm_num⟩ with ⟨t, _, h1, h2⟩
    linarith [show t < 0 from h1, show 0 < t from h2]
  -- Assemble the 4 winding equalities!
  have hcol_g := collarGSNormal_props T hφ_sm hφ_bij hR_gt1 hR_le
    (fun x _ h2 => T.U₁_subset_U₀ (hg_in_U₁ x (mem_closedBall_zero_iff.mpr h2.le)))
    (fun x h1 h2 => hg_eq x h1.le h2.le)
  let Q_ν'ηN : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![⟪ν₀' u, ηN₀ u⟫, ⟪ν₁' u, ηN₀ u⟫]
  have hQν'ηN_c1 : ContDiffOn ℝ 1 Q_ν'ηN B_punc :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
      fin_cases i
      · exact (hν₀'_sm.mono Set.diff_subset).inner ℝ hηN_sm.1
      · exact (hν₁'_sm.mono Set.diff_subset).inner ℝ hηN_sm.1)).of_le (by simp)
  have hQν'ηN_unit : ∀ u ∈ B_punc, Q_ν'ηN u 0 ^ 2 + Q_ν'ηN u 1 ^ 2 = 1 := fun u hu =>
    (normalFrame_transition_algebra T
      (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall hu.1))))
      (T.U₁_subset_U₀ (hgnew_in_U₁ u (Metric.ball_subset_closedBall hu.1)))
      (hgnew_imm u (hcbR_U₁ (Metric.ball_subset_closedBall hu.1)))
      (hν'_props u hu.1) (hηN_props u hu)).1
  -- (A) `windingInt (ν' → μ)|_{127/128} = windingInt (ν' → ηN)|_{127/128} + windingInt (ν → μ)|_{127/128}`
  have hstepA :
      windingInt (fun t =>
        WithLp.toLp 2 ![⟪ν₀' ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g_new φ ((127 / 128 : ℝ) • euc2Unit t)⟫,
                        ⟪ν₁' ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g_new φ ((127 / 128 : ℝ) • euc2Unit t)⟫]) =
      windingInt (fun t => Q_ν'ηN ((127 / 128 : ℝ) • euc2Unit t)) +
      windingInt (fun t =>
        WithLp.toLp 2 ![⟪ν₀ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit t)⟫,
                        ⟪ν₁ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit t)⟫]) := by
    let c127 : ℝ → Euc 2 := fun t => (127 / 128 : ℝ) • euc2Unit t
    have hc127_norm : ∀ t, ‖c127 t‖ = 127 / 128 := fun t => by simp [c127, norm_smul, euc2Unit_norm]
    have hc127_cd : ContDiff ℝ 1 c127 := (contDiff_euc2Unit.of_le (by simp)).const_smul _
    have hc127_Bp : ∀ t, c127 t ∈ B_punc := fun t =>
      ⟨mem_ball_zero_iff.mpr (by rw [hc127_norm t]; linarith), fun h => by
        rw [Set.mem_singleton_iff] at h
        have hn := hc127_norm t; rw [h] at hn; linarith⟩
    have hc127_A : ∀ t, c127 t ∈ {u : Euc 2 | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_ext} := fun t =>
      ⟨by rw [hc127_norm t]; norm_num, by rw [hc127_norm t]; linarith⟩
    have hc127_per : c127 (2 * Real.pi) = c127 0 := by
      have he : euc2Unit (2 * Real.pi) = euc2Unit 0 := by ext i; fin_cases i <;> simp [euc2Unit]
      simp [c127, he]
    have hprod_eq : (fun t => WithLp.toLp 2 ![⟪ν₀' (c127 t), collarGSNormal0 T g_new φ (c127 t)⟫,
          ⟪ν₁' (c127 t), collarGSNormal0 T g_new φ (c127 t)⟫]) =
        fun t => unitCircleProd (Q_ν'ηN (c127 t))
          (WithLp.toLp 2 ![⟪ν₀ (c127 t), collarGSNormal0 T g φ (c127 t)⟫,
                           ⟪ν₁ (c127 t), collarGSNormal0 T g φ (c127 t)⟫]) := by
      funext t
      have hout : ¬ ‖c127 t - u₀‖ < 4 * ε := by
        have := norm_add_le u₀ (c127 t - u₀); rw [add_sub_cancel, hc127_norm t] at this; linarith
      have hout3 : 3 * ε < ‖c127 t - u₀‖ := by push Not at hout; linarith [hε_pos]
      have hev_g : g_new =ᶠ[𝓝 (c127 t)] g := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
          (show 3 * ε < ‖id (c127 t) - u₀‖ from hout3)] with x hx; exact hgnew_eq_g_outside x hx.le
      have hgu : g_new (c127 t) = g (c127 t) := hev_g.self_of_nhds
      have hfd : fderiv ℝ (T.Φ ∘ g_new) (c127 t) = fderiv ℝ (T.Φ ∘ g) (c127 t) :=
        (show (T.Φ ∘ g_new) =ᶠ[𝓝 (c127 t)] (T.Φ ∘ g) from hev_g.mono fun x hx => congrArg T.Φ hx).fderiv_eq
      have hmp : ∀ v, manNormalProj T g_new (c127 t) v = manNormalProj T g (c127 t) v :=
        manNormalProj_eq_of_eventuallyEq T hev_g
      have hμ0_eq : collarGSNormal0 T g_new φ (c127 t) = collarGSNormal0 T g φ (c127 t) := by
        simp only [collarGSNormal0, hmp]
      have hη_eq : ηN₀ (c127 t) = ν₀ (c127 t) ∧ ηN₁ (c127 t) = ν₁ (c127 t) := by
        dsimp only [ηN₀, ηN₁]; rw [if_neg hout, if_neg hout]; exact ⟨rfl, rfl⟩
      have hμ_pt := hcol_g.2.2.2.2 (c127 t) (hc127_A t)
      have hμ_fr : ‖collarGSNormal0 T g φ (c127 t)‖ = 1 ∧ ‖collarGSNormal1 T g φ (c127 t)‖ = 1 ∧
          ⟪collarGSNormal0 T g φ (c127 t), collarGSNormal1 T g φ (c127 t)⟫ = 0 ∧
          T.P_tan (g_new (c127 t)) (collarGSNormal0 T g φ (c127 t)) = collarGSNormal0 T g φ (c127 t) ∧
          T.P_tan (g_new (c127 t)) (collarGSNormal1 T g φ (c127 t)) = collarGSNormal1 T g φ (c127 t) ∧
          ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g_new) (c127 t) h, collarGSNormal0 T g φ (c127 t)⟫ = 0 ∧
            ⟪fderiv ℝ (T.Φ ∘ g_new) (c127 t) h, collarGSNormal1 T g φ (c127 t)⟫ = 0 := by
        rw [hgu, hfd]
        exact ⟨hμ_pt.2.2.2.2.2.1, hμ_pt.2.2.2.2.2.2.1, hμ_pt.2.2.2.2.2.2.2.1,
               hμ_pt.2.2.2.2.2.2.2.2.1, hμ_pt.2.2.2.2.2.2.2.2.2.1, hμ_pt.2.2.2.2.2.2.2.2.2.2⟩
      have hmul := (normalFrame_transition_mul T
        (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall (hc127_Bp t).1))))
        (T.U₁_subset_U₀ (hgnew_in_U₁ (c127 t) (Metric.ball_subset_closedBall (hc127_Bp t).1)))
        (hgnew_imm (c127 t) (hcbR_U₁ (Metric.ball_subset_closedBall (hc127_Bp t).1)))
        (hν'_props (c127 t) (hc127_Bp t).1) (hηN_props (c127 t) (hc127_Bp t)) hμ_fr
        (hdet_ν'ηN_one (c127 t) (hc127_Bp t))
        (by rw [hη_eq.1, hη_eq.2]; exact hdet_pos (c127 t) (hc127_A t).1 (hc127_A t).2)).2
      dsimp only [Q_ν'ηN]
      rw [hμ0_eq, hmul, hη_eq.1, hη_eq.2]
    rw [hprod_eq]
    have hq2_c1 : ContDiff ℝ 1 (fun t => WithLp.toLp 2 ![⟪ν₀ (c127 t), collarGSNormal0 T g φ (c127 t)⟫,
        ⟪ν₁ (c127 t), collarGSNormal0 T g φ (c127 t)⟫]) := by
      have hA_sub : {u : Euc 2 | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_ext} ⊆ Metric.ball (0 : Euc 2) R_ext :=
        fun u hu => mem_ball_zero_iff.mpr hu.2
      have hQ2_sm : ContDiffOn ℝ 1 (fun u => WithLp.toLp 2 ![⟪ν₀ u, collarGSNormal0 T g φ u⟫, ⟪ν₁ u, collarGSNormal0 T g φ u⟫])
          {u : Euc 2 | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_ext} :=
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
          fin_cases i
          · exact (hν₀_sm.mono hA_sub).inner ℝ hcol_g.2.2.1
          · exact (hν₁_sm.mono hA_sub).inner ℝ hcol_g.2.2.1)).of_le (by simp)
      exact hQ2_sm.comp_contDiff hc127_cd hc127_A
    have hq2_unit : ∀ t, (WithLp.toLp 2 ![⟪ν₀ (c127 t), collarGSNormal0 T g φ (c127 t)⟫,
        ⟪ν₁ (c127 t), collarGSNormal0 T g φ (c127 t)⟫] : Euc 2) 0 ^ 2 +
        (WithLp.toLp 2 ![⟪ν₀ (c127 t), collarGSNormal0 T g φ (c127 t)⟫,
        ⟪ν₁ (c127 t), collarGSNormal0 T g φ (c127 t)⟫] : Euc 2) 1 ^ 2 = 1 := fun t => by
      have hμ_pt := hcol_g.2.2.2.2 (c127 t) (hc127_A t)
      exact (normalFrame_transition_algebra T
        (hg_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall (hc127_Bp t).1))))
        (T.U₁_subset_U₀ (hg_in_U₁ (c127 t) (Metric.ball_subset_closedBall (hc127_Bp t).1)))
        hμ_pt.1 (hν_props (c127 t) (hc127_Bp t).1)
        ⟨hμ_pt.2.2.2.2.2.1, hμ_pt.2.2.2.2.2.2.1, hμ_pt.2.2.2.2.2.2.2.1,
         hμ_pt.2.2.2.2.2.2.2.2.1, hμ_pt.2.2.2.2.2.2.2.2.2.1, hμ_pt.2.2.2.2.2.2.2.2.2.2⟩).1
    exact windingInt_mul (hQν'ηN_c1.comp_contDiff hc127_cd hc127_Bp) hq2_c1
      (fun t => hQν'ηN_unit _ (hc127_Bp t)) hq2_unit (by simp [hc127_per]) (by simp [hc127_per])
  -- (B) Punctured-disk circle homotopy: `windingInt (Q_ν'ηN)|_{127/128} = windingInt (Q_ν'ηN)|_{u_circ}`!
  have hstepB : windingInt (fun t => Q_ν'ηN ((127 / 128 : ℝ) • euc2Unit t)) =
      windingInt (fun t => Q_ν'ηN (u_circ t)) :=
    windingInt_punctured_disk_circle_eq (half_pos hε_pos) (by linarith) (by linarith) hQν'ηN_c1 hQν'ηN_unit
  -- (C) On `u_circ`: `windingInt (ν' → ηN) = windingInt (ν' → ηP) + windingInt (ηP → ηN) = 0 + (if s then -2 else 2)`!
  let Q_ν'ηP : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![⟪ν₀' u, ηP₀ u⟫, ⟪ν₁' u, ηP₀ u⟫]
  have hOP_R : O_P ⊆ Metric.ball (0 : Euc 2) R_ext := fun u hu => mem_ball_zero_iff.mpr (by
    have h1 : ‖u - u₀‖ < 3 * ε / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hu
    have := norm_add_le u₀ (u - u₀); rw [add_sub_cancel] at this; linarith)
  have hQν'ηP_c1 : ContDiffOn ℝ 1 Q_ν'ηP O_P :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
      fin_cases i
      · exact (hν₀'_sm.mono hOP_R).inner ℝ hGS_P.1
      · exact (hν₁'_sm.mono hOP_R).inner ℝ hGS_P.1)).of_le (by simp)
  have hQν'ηP_unit : ∀ u ∈ O_P, Q_ν'ηP u 0 ^ 2 + Q_ν'ηP u 1 ^ 2 = 1 := fun u hu =>
    (normalFrame_transition_algebra T
      (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall (hOP_R hu)))))
      (T.U₁_subset_U₀ (hgnew_in_U₁ u (Metric.ball_subset_closedBall (hOP_R hu))))
      (hgnew_imm u (hcbR_U₁ (Metric.ball_subset_closedBall (hOP_R hu))))
      (hν'_props u (hOP_R hu)) (hGS_P.2.2.2.2.2 u hu).2.2).1
  have hwind_ν'ηP_zero : windingInt (fun t => Q_ν'ηP (u_circ t)) = 0 :=
    windingInt_eq_zero_of_disk_ext_center (half_pos hε_pos) (by linarith) hQν'ηP_c1 hQν'ηP_unit
  have hucirc_cd : ContDiff ℝ 1 u_circ :=
    contDiff_const.add ((contDiff_euc2Unit.of_le (by simp)).const_smul (ε / 2))
  have hucirc_per : u_circ (2 * Real.pi) = u_circ 0 := by
    have he : euc2Unit (2 * Real.pi) = euc2Unit 0 := by ext i; fin_cases i <;> simp [euc2Unit]
    simp [u_circ, he]
  have hQηPηN_c1 : ContDiff ℝ 1 (fun t => WithLp.toLp 2 ![⟪ηP₀ (u_circ t), ηN₀ (u_circ t)⟫, ⟪ηP₁ (u_circ t), ηN₀ (u_circ t)⟫]) := by
    have hO_int : IsOpen (O_P ∩ B_punc) := hOP_open.inter (Metric.isOpen_ball.sdiff isClosed_singleton)
    have hQ : ContDiffOn ℝ 1 (fun u => WithLp.toLp 2 ![⟪ηP₀ u, ηN₀ u⟫, ⟪ηP₁ u, ηN₀ u⟫]) (O_P ∩ B_punc) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
        fin_cases i
        · exact (hGS_P.1.mono Set.inter_subset_left).inner ℝ (hηN_sm.1.mono Set.inter_subset_right)
        · exact (hGS_P.2.1.mono Set.inter_subset_left).inner ℝ (hηN_sm.1.mono Set.inter_subset_right))).of_le (by simp)
    exact hQ.comp_contDiff hucirc_cd fun t => ⟨hucirc_OP t, hucirc_Bp t⟩
  have hQηPηN_unit : ∀ t, (WithLp.toLp 2 ![⟪ηP₀ (u_circ t), ηN₀ (u_circ t)⟫, ⟪ηP₁ (u_circ t), ηN₀ (u_circ t)⟫] : Euc 2) 0 ^ 2 +
      (WithLp.toLp 2 ![⟪ηP₀ (u_circ t), ηN₀ (u_circ t)⟫, ⟪ηP₁ (u_circ t), ηN₀ (u_circ t)⟫] : Euc 2) 1 ^ 2 = 1 := fun t =>
    (normalFrame_transition_algebra T
      (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall (hucirc_Bp t).1))))
      (T.U₁_subset_U₀ (hgnew_in_U₁ (u_circ t) (Metric.ball_subset_closedBall (hucirc_Bp t).1)))
      (hgnew_imm (u_circ t) (hcbR_U₁ (Metric.ball_subset_closedBall (hucirc_Bp t).1)))
      (hGS_P.2.2.2.2.2 (u_circ t) (hucirc_OP t)).2.2 (hηN_props (u_circ t) (hucirc_Bp t))).1
  have hηP_props : ∀ u ∈ O_P,
      ‖ηP₀ u‖ = 1 ∧ ‖ηP₁ u‖ = 1 ∧ ⟪ηP₀ u, ηP₁ u⟫ = 0 ∧
      T.P_tan (g_new u) (ηP₀ u) = ηP₀ u ∧ T.P_tan (g_new u) (ηP₁ u) = ηP₁ u ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g_new) u h, ηP₀ u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g_new) u h, ηP₁ u⟫ = 0 :=
    fun u hu => (hGS_P.2.2.2.2.2 u hu).2.2
  have hstepC : windingInt (fun t => Q_ν'ηN (u_circ t)) =
      windingInt (fun t => WithLp.toLp 2 ![⟪ηP₀ (u_circ t), ηN₀ (u_circ t)⟫, ⟪ηP₁ (u_circ t), ηN₀ (u_circ t)⟫]) := by
    have hmul_eq : (fun t => Q_ν'ηN (u_circ t)) = fun t =>
        unitCircleProd (Q_ν'ηP (u_circ t))
          (WithLp.toLp 2 ![⟪ηP₀ (u_circ t), ηN₀ (u_circ t)⟫, ⟪ηP₁ (u_circ t), ηN₀ (u_circ t)⟫]) := by
      funext t
      have h2 := (normalFrame_transition_mul T
        (a₀ := ν₀' (u_circ t)) (a₁ := ν₁' (u_circ t))
        (b₀ := ηP₀ (u_circ t)) (b₁ := ηP₁ (u_circ t))
        (c₀ := ηN₀ (u_circ t)) (c₁ := ηN₁ (u_circ t))
        (hgnew_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall (hucirc_Bp t).1))))
        (T.U₁_subset_U₀ (hgnew_in_U₁ (u_circ t) (Metric.ball_subset_closedBall (hucirc_Bp t).1)))
        (hgnew_imm (u_circ t) (hcbR_U₁ (Metric.ball_subset_closedBall (hucirc_Bp t).1)))
        (hν'_props (u_circ t) (hucirc_Bp t).1) (hηP_props (u_circ t) (hucirc_OP t))
        (hηN_props (u_circ t) (hucirc_Bp t))
        (hdet_ν'ηP_one (u_circ t) (hucirc_OP t)) (hηP_ηN_circle t).1).2
      exact h2
    have hp_c1 : ContDiff ℝ 1 (fun t => Q_ν'ηP (u_circ t)) := hQν'ηP_c1.comp_contDiff hucirc_cd hucirc_OP
    rw [hmul_eq, windingInt_mul hp_c1 hQηPηN_c1
      (fun t => hQν'ηP_unit _ (hucirc_OP t)) hQηPηN_unit (by simp [hucirc_per]) (by simp [hucirc_per]),
      hwind_ν'ηP_zero, zero_add]
  -- (D) `windingInt (ηP → ηN)|_{u_circ} = windingInt (c_h, s_h) = if s then -2 else 2`!
  have hstepD :
      windingInt (fun t => WithLp.toLp 2 ![⟪ηP₀ (u_circ t), ηN₀ (u_circ t)⟫, ⟪ηP₁ (u_circ t), ηN₀ (u_circ t)⟫]) =
      if s then -2 else 2 := by
    have hfun_eq : (fun t => WithLp.toLp 2 ![⟪ηP₀ (u_circ t), ηN₀ (u_circ t)⟫, ⟪ηP₁ (u_circ t), ηN₀ (u_circ t)⟫]) =
        fun t => let v : Euc 2 := WithLp.toLp 2 ![r11 t * c_h t + r12 t * s_h t, r22 t * s_h t]; ‖v‖⁻¹ • v :=
      funext fun t => (hηP_ηN_circle t).2
    rw [hfun_eq]
    have hch_c1 : ContDiff ℝ 1 c_h := by
      have h1 : ContDiff ℝ 1 (fun t => houseP1 (kinkTauHat s (p_loc (u_circ t)))) :=
        (hvP_sm.1.of_le (by simp)).comp_contDiff hucirc_cd hucirc_OP
      have h2 : ContDiff ℝ 1 (fun t => houseN1 (kinkTauHat s (p_loc (u_circ t)))) :=
        (hvN_sm.1.of_le (by simp)).comp_contDiff hucirc_cd hucirc_ON
      have hEq : c_h = fun t => ⟪houseP1 (kinkTauHat s (p_loc (u_circ t))), houseN1 (kinkTauHat s (p_loc (u_circ t)))⟫ := by
        funext t; dsimp only [c_h]; rw [hucirc_p t]
      rw [hEq]; exact h1.inner ℝ h2
    have hsh_c1 : ContDiff ℝ 1 s_h := by
      have h1 : ContDiff ℝ 1 (fun t => houseP2 (kinkTauHat s (p_loc (u_circ t)))) :=
        (hvP_sm.2.of_le (by simp)).comp_contDiff hucirc_cd hucirc_OP
      have h2 : ContDiff ℝ 1 (fun t => houseN1 (kinkTauHat s (p_loc (u_circ t)))) :=
        (hvN_sm.1.of_le (by simp)).comp_contDiff hucirc_cd hucirc_ON
      have hEq : s_h = fun t => ⟪houseP2 (kinkTauHat s (p_loc (u_circ t))), houseN1 (kinkTauHat s (p_loc (u_circ t)))⟫ := by
        funext t; dsimp only [s_h]; rw [hucirc_p t]
      rw [hEq]; exact h1.inner ℝ h2
    have hr11_c1 : ContDiff ℝ 1 r11 := (hGS_P.2.2.1.of_le (by simp)).comp_contDiff hucirc_cd hucirc_OP
    have hr12_c1 : ContDiff ℝ 1 r12 := (hGS_P.2.2.2.1.of_le (by simp)).comp_contDiff hucirc_cd hucirc_OP
    have hr22_c1 : ContDiff ℝ 1 r22 := (hGS_P.2.2.2.2.1.of_le (by simp)).comp_contDiff hucirc_cd hucirc_OP
    have hcs_unit : ∀ t, c_h t ^ 2 + s_h t ^ 2 = 1 := fun t => by
      have h1m := kinkTauHat_ne_e0_of_norm_le_three_quarters s (p := (1 / 2 : ℝ) • euc2Unit t) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), euc2Unit_norm]; norm_num)
      have h1p := kinkTauHat_ne_neg_e0_of_ne_zero s (p := (1 / 2 : ℝ) • euc2Unit t)
        (smul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by rw [euc2Unit_norm]; norm_num)))
      have hsq := kinkTauHat_norm_sq s ((1 / 2 : ℝ) • euc2Unit t)
      have hcd : kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t) 1 ^ 2 + kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t) 2 ^ 2 ≠ 0 :=
        fun h0 => by
          have : (1 - kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t) 0) * (1 + kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t) 0) = 0 := by nlinarith
          rcases mul_eq_zero.mp this with h | h; exact h1m h; exact h1p h
      have hht := householder_transition_exact hsq hcd
      dsimp only [c_h, s_h]; rw [hht.1, hht.2.2.1]; field_simp [hcd]; ring
    have he2π : euc2Unit (2 * Real.pi) = euc2Unit 0 := by ext i; fin_cases i <;> simp [euc2Unit]
    rw [windingInt_upperTriangular_pos_eq hch_c1 hsh_c1 hr11_c1 hr12_c1 hr22_c1 hcs_unit
      (fun t => (hGS_P.2.2.2.2.2 (u_circ t) (hucirc_OP t)).1)
      (fun t => (hGS_P.2.2.2.2.2 (u_circ t) (hucirc_OP t)).2.1)
      (by simp [c_h, he2π]) (by simp [s_h, he2π])
      (by simp [r11, hucirc_per]) (by simp [r12, hucirc_per]) (by simp [r22, hucirc_per])]
    -- Relate `(c_h t, s_h t) = unitCircleConj (⟪houseP1, houseN1⟫, ⟪houseP1, houseN2⟫)`!
    let q_kh : ℝ → Euc 2 := fun t =>
      let τ := kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t)
      WithLp.toLp 2 ![⟪houseP1 τ, houseN1 τ⟫, ⟪houseP1 τ, houseN2 τ⟫]
    have hconj_eq : (fun t => WithLp.toLp 2 ![c_h t, s_h t]) = fun t => unitCircleConj (q_kh t) := by
      funext t
      have h1m := kinkTauHat_ne_e0_of_norm_le_three_quarters s (p := (1 / 2 : ℝ) • euc2Unit t) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), euc2Unit_norm]; norm_num)
      have h1p := kinkTauHat_ne_neg_e0_of_ne_zero s (p := (1 / 2 : ℝ) • euc2Unit t)
        (smul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by rw [euc2Unit_norm]; norm_num)))
      have hsq := kinkTauHat_norm_sq s ((1 / 2 : ℝ) • euc2Unit t)
      have hcd : kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t) 1 ^ 2 + kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t) 2 ^ 2 ≠ 0 :=
        fun h0 => by
          have : (1 - kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t) 0) * (1 + kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t) 0) = 0 := by nlinarith
          rcases mul_eq_zero.mp this with h | h; exact h1m h; exact h1p h
      have hht := householder_transition_exact hsq hcd
      ext i; fin_cases i
      · rfl
      · change s_h t = -⟪houseP1 (kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t)), houseN2 (kinkTauHat s ((1 / 2 : ℝ) • euc2Unit t))⟫
        dsimp only [s_h]; rw [hht.2.1, hht.2.2.1]; ring
    have hqkh_c1 : ContDiff ℝ 1 q_kh := by
      have hEq : q_kh = fun t => unitCircleConj (WithLp.toLp 2 ![c_h t, s_h t]) := by
        funext t
        have h1 := congrFun hconj_eq t
        rw [h1]
        ext i; fin_cases i <;> simp [unitCircleConj]
      rw [hEq]
      exact (contDiff_unitCircleConj.of_le (by simp)).comp
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
          (contDiff_pi.mpr fun i => by fin_cases i; exact hch_c1; exact hsh_c1))
    have hqkh_unit : ∀ t, q_kh t 0 ^ 2 + q_kh t 1 ^ 2 = 1 := fun t => by
      have h1 := congrFun hconj_eq t
      have hc0 : c_h t = q_kh t 0 := congrArg (fun v : Euc 2 => v 0) h1
      have hs0 : s_h t = -q_kh t 1 := congrArg (fun v : Euc 2 => v 1) h1
      have hu := hcs_unit t; rw [hc0, hs0, neg_sq] at hu; exact hu
    rw [hconj_eq, windingInt_conj hqkh_c1 hqkh_unit (by simp [q_kh, he2π]), kinkMap_householder_transition_winding s]
    cases s <;> norm_num
  refine ⟨g_new, ν₀', ν₁', hgnew_sm, hgnew_imm, hgnew_eq_g_34, hgnew_eq_col, hgnew_avoid, hgnew_small,
    hgnew_in_U₁, hgnew_trans, hgnew_fin, hν₀'_sm, hν₁'_sm, hν'_props, hdet'_pos, ?_⟩
  rw [hstepA, hstepB, hstepC, hstepD, add_comm]

end Part2SingleKinkInsertion

/-! ## Part 3 — Even-Winding Reduction & Unconditional Inner Framed Whitney Disc Builder -/

section Part3UnconditionalFramedDiscs

/-- **Iterative Even-Winding Reduction to Zero Winding (`exists_zero_winding_immersion_of_even_4d`)**:
Starting from ANY self-transverse `C^∞` immersion `g` with **EVEN** relative normal winding `2 * m`
(`m : ℤ`) on `‖u‖ = 127/128`, inserts `|m|` positive or negative Whitney kinks inside `ball 0 (3/4)`
to achieve **EXACTLY ZERO** relative winding while keeping `T`, `U₁`, `R_ext`, collar agreement,
`K_obs` avoidance, `< δ_half` control diameter, and self-transversality! -/
theorem exists_zero_winding_immersion_of_even_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_half : ControlRadius}
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {φ : Euc4 → M}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen)
    (hφ_bij : ∀ z ∈ whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (φ z) ∘ φ) z))
    {U₁ : Set (Euc 2)} {R_ext : ℝ}
    (hU₁_open : IsOpen U₁) (hR_gt1 : 1 < R_ext) (hR_le : R_ext ≤ 33 / 32)
    (hcbR_U₁ : Metric.closedBall (0 : Euc 2) R_ext ⊆ U₁)
    {K_tube : Set M} (T : CompactSubmanifoldTube 4 M K_tube)
    {g : Euc 2 → M}
    (hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U₁)
    (hg_imm : ∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g u)
    (hg_eq : ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_ext → g u = φ (whitneyInnerCoreEuc4 u))
    (hg_avoid : ∀ u : Euc 2, ‖u‖ ≤ 63 / 64 → g u ∉ K_obs)
    (hg_small : HasControlDiameter r δ_half (g '' ClosedD2))
    (hg_in_U₁ : ∀ u ∈ Metric.closedBall (0 : Euc 2) R_ext, g u ∈ T.U₁)
    (hg_trans : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v)
    (hg_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ g p.1.1 = g p.2.1}.Finite)
    {ν₀ ν₁ : Euc 2 → Euc T.N}
    (hν₀_sm : ContDiffOn ℝ ∞ ν₀ (Metric.ball (0 : Euc 2) R_ext))
    (hν₁_sm : ContDiffOn ℝ ∞ ν₁ (Metric.ball (0 : Euc 2) R_ext))
    (hν_props : ∀ u ∈ Metric.ball (0 : Euc 2) R_ext,
      ‖ν₀ u‖ = 1 ∧ ‖ν₁ u‖ = 1 ∧ ⟪ν₀ u, ν₁ u⟫ = 0 ∧
      T.P_tan (g u) (ν₀ u) = ν₀ u ∧ T.P_tan (g u) (ν₁ u) = ν₁ u ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₀ u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₁ u⟫ = 0)
    (hdet_pos : ∀ u : Euc 2, 63 / 64 < ‖u‖ → ‖u‖ < R_ext →
      ⟪ν₀ u, collarGSNormal0 T g φ u⟫ * ⟪ν₁ u, collarGSNormal1 T g φ u⟫ -
      ⟪ν₁ u, collarGSNormal0 T g φ u⟫ * ⟪ν₀ u, collarGSNormal1 T g φ u⟫ = 1)
    (hEven : Even (windingInt (fun t =>
      WithLp.toLp 2 ![⟪ν₀ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit t)⟫,
                      ⟪ν₁ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit t)⟫]))) :
    ∃ (g_z : Euc 2 → M) (ν₀' ν₁' : Euc 2 → Euc T.N),
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g_z U₁ ∧
      (∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g_z u) ∧
      (∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_ext → g_z u = φ (whitneyInnerCoreEuc4 u)) ∧
      (∀ u : Euc 2, ‖u‖ ≤ 63 / 64 → g_z u ∉ K_obs) ∧
      HasControlDiameter r δ_half (g_z '' ClosedD2) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) R_ext, g_z u ∈ T.U₁) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g_z g_z u v) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ g_z p.1.1 = g_z p.2.1}.Finite ∧
      ContDiffOn ℝ ∞ ν₀' (Metric.ball (0 : Euc 2) R_ext) ∧
      ContDiffOn ℝ ∞ ν₁' (Metric.ball (0 : Euc 2) R_ext) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) R_ext,
        ‖ν₀' u‖ = 1 ∧ ‖ν₁' u‖ = 1 ∧ ⟪ν₀' u, ν₁' u⟫ = 0 ∧
        T.P_tan (g_z u) (ν₀' u) = ν₀' u ∧ T.P_tan (g_z u) (ν₁' u) = ν₁' u ∧
        ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g_z) u h, ν₀' u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g_z) u h, ν₁' u⟫ = 0) ∧
      (∀ u : Euc 2, 63 / 64 < ‖u‖ → ‖u‖ < R_ext →
        ⟪ν₀' u, collarGSNormal0 T g_z φ u⟫ * ⟪ν₁' u, collarGSNormal1 T g_z φ u⟫ -
        ⟪ν₁' u, collarGSNormal0 T g_z φ u⟫ * ⟪ν₀' u, collarGSNormal1 T g_z φ u⟫ = 1) ∧
      windingInt (fun t =>
        WithLp.toLp 2 ![⟪ν₀' ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g_z φ ((127 / 128 : ℝ) • euc2Unit t)⟫,
                        ⟪ν₁' ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g_z φ ((127 / 128 : ℝ) • euc2Unit t)⟫]) = 0 := by
  -- Induction on `n : ℕ` where `|windingInt| = 2 * n`!
  have hind : ∀ (n : ℕ) (s_dir : Bool) (g₀ : Euc 2 → M) (νa νb : Euc 2 → Euc T.N),
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₀ U₁ →
      (∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g₀ u) →
      (∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_ext → g₀ u = φ (whitneyInnerCoreEuc4 u)) →
      (∀ u : Euc 2, ‖u‖ ≤ 63 / 64 → g₀ u ∉ K_obs) →
      HasControlDiameter r δ_half (g₀ '' ClosedD2) →
      (∀ u ∈ Metric.closedBall (0 : Euc 2) R_ext, g₀ u ∈ T.U₁) →
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g₀ g₀ u v) →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ g₀ p.1.1 = g₀ p.2.1}.Finite →
      ContDiffOn ℝ ∞ νa (Metric.ball (0 : Euc 2) R_ext) →
      ContDiffOn ℝ ∞ νb (Metric.ball (0 : Euc 2) R_ext) →
      (∀ u ∈ Metric.ball (0 : Euc 2) R_ext,
        ‖νa u‖ = 1 ∧ ‖νb u‖ = 1 ∧ ⟪νa u, νb u⟫ = 0 ∧
        T.P_tan (g₀ u) (νa u) = νa u ∧ T.P_tan (g₀ u) (νb u) = νb u ∧
        ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g₀) u h, νa u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g₀) u h, νb u⟫ = 0) →
      (∀ u : Euc 2, 63 / 64 < ‖u‖ → ‖u‖ < R_ext →
        ⟪νa u, collarGSNormal0 T g₀ φ u⟫ * ⟪νb u, collarGSNormal1 T g₀ φ u⟫ -
        ⟪νb u, collarGSNormal0 T g₀ φ u⟫ * ⟪νa u, collarGSNormal1 T g₀ φ u⟫ = 1) →
      windingInt (fun t =>
        WithLp.toLp 2 ![⟪νa ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g₀ φ ((127 / 128 : ℝ) • euc2Unit t)⟫,
                        ⟪νb ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g₀ φ ((127 / 128 : ℝ) • euc2Unit t)⟫]) =
        (if s_dir then (2 * (n : ℤ)) else -(2 * (n : ℤ))) →
      ∃ (g_z : Euc 2 → M) (ν₀' ν₁' : Euc 2 → Euc T.N),
        ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g_z U₁ ∧
        (∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g_z u) ∧
        (∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_ext → g_z u = φ (whitneyInnerCoreEuc4 u)) ∧
        (∀ u : Euc 2, ‖u‖ ≤ 63 / 64 → g_z u ∉ K_obs) ∧
        HasControlDiameter r δ_half (g_z '' ClosedD2) ∧
        (∀ u ∈ Metric.closedBall (0 : Euc 2) R_ext, g_z u ∈ T.U₁) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g_z g_z u v) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ g_z p.1.1 = g_z p.2.1}.Finite ∧
        ContDiffOn ℝ ∞ ν₀' (Metric.ball (0 : Euc 2) R_ext) ∧
        ContDiffOn ℝ ∞ ν₁' (Metric.ball (0 : Euc 2) R_ext) ∧
        (∀ u ∈ Metric.ball (0 : Euc 2) R_ext,
          ‖ν₀' u‖ = 1 ∧ ‖ν₁' u‖ = 1 ∧ ⟪ν₀' u, ν₁' u⟫ = 0 ∧
          T.P_tan (g_z u) (ν₀' u) = ν₀' u ∧ T.P_tan (g_z u) (ν₁' u) = ν₁' u ∧
          ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g_z) u h, ν₀' u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g_z) u h, ν₁' u⟫ = 0) ∧
        (∀ u : Euc 2, 63 / 64 < ‖u‖ → ‖u‖ < R_ext →
          ⟪ν₀' u, collarGSNormal0 T g_z φ u⟫ * ⟪ν₁' u, collarGSNormal1 T g_z φ u⟫ -
          ⟪ν₁' u, collarGSNormal0 T g_z φ u⟫ * ⟪ν₀' u, collarGSNormal1 T g_z φ u⟫ = 1) ∧
        windingInt (fun t =>
          WithLp.toLp 2 ![⟪ν₀' ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g_z φ ((127 / 128 : ℝ) • euc2Unit t)⟫,
                          ⟪ν₁' ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g_z φ ((127 / 128 : ℝ) • euc2Unit t)⟫]) = 0 := by
    intro n
    induction n with
    | zero =>
      intro s_dir g₀ νa νb hsm himm heq hav hsmal hin htr hfin hνa hνb hνp hdp hw
      exact ⟨g₀, νa, νb, hsm, himm, heq, hav, hsmal, hin, htr, hfin, hνa, hνb, hνp, hdp, by cases s_dir <;> simpa using hw⟩
    | succ k ih =>
      intro s_dir g₀ νa νb hsm himm heq hav hsmal hin htr hfin hνa hνb hνp hdp hw
      obtain ⟨g₁, νa₁, νb₁, hsm₁, himm₁, _, heq₁, hav₁, hsmal₁, hin₁, htr₁, hfin₁, hνa₁, hνb₁, hνp₁, hdp₁, hw₁⟩ :=
        insert_single_kink_shifts_winding_4d hr hK_obs hφ_sm hφ_bij hU₁_open hR_gt1 hR_le hcbR_U₁ T
          hsm himm heq hav hsmal hin htr hfin hνa hνb hνp hdp s_dir
      refine ih s_dir g₁ νa₁ νb₁ hsm₁ himm₁ heq₁ hav₁ hsmal₁ hin₁ htr₁ hfin₁ hνa₁ hνb₁ hνp₁ hdp₁ ?_
      rw [hw₁, hw]
      cases s_dir <;> simp <;> ring
  rcases hEven with ⟨m, hm⟩
  by_cases hm0 : 0 ≤ m
  · lift m to ℕ using hm0
    exact hind m true g ν₀ ν₁ hg_sm hg_imm hg_eq hg_avoid hg_small hg_in_U₁ hg_trans hg_fin
      hν₀_sm hν₁_sm hν_props hdet_pos (by simp; omega)
  · push Not at hm0
    have hneg : 0 ≤ -m := by omega
    lift -m to ℕ using hneg with n hn
    exact hind n false g ν₀ ν₁ hg_sm hg_imm hg_eq hg_avoid hg_small hg_in_U₁ hg_trans hg_fin
      hν₀_sm hν₁_sm hν_props hdet_pos (by simp; omega)

/-- **Spin-Compatible / Even-Framed Outer Whitney Collar (`IsSpinCompatibleWhitneyCollar`)**:
A smooth open outer Whitney collar embedding `φ : Euc4 → M` is *spin-compatible* (the exact
BKKPR §11.1 & §15.2.3 condition that `w₂(M) = 0` on relative 2-spheres and `φ` carries the
bounding `Spin(4)` framing around `∂D²`) if for every `C^∞` immersion `g` on `ball 0 R_ext`
(`1 < R_ext ≤ 33/32`) matching `φ ∘ whitneyInnerCoreEuc4` on `{63/64 ≤ ‖u‖ ≤ R_ext}`, inside any
`CompactSubmanifoldTube T` and oriented global orthonormal normal 2-frame `(ν₀, ν₁)`, the `SO(2)`
collar transition loop `q` on `‖u‖ = 127/128` has a closed `Spin(4)` half-angle lift
(`euc2Unit (angleLift q θ₀ (2π) / 2) = euc2Unit (angleLift q θ₀ 0 / 2)`, equivalently
`Even (windingInt q)` by `spin4_rot23_closed_lift_iff_even`). -/
def IsSpinCompatibleWhitneyCollar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (φ : Euc4 → M) : Prop :=
  ∀ {K_tube : Set M} (T : CompactSubmanifoldTube 4 M K_tube)
    {g : Euc 2 → M} {U₁ : Set (Euc 2)} {R_ext : ℝ},
    IsOpen U₁ → 1 < R_ext → R_ext ≤ 33 / 32 →
    Metric.closedBall (0 : Euc 2) R_ext ⊆ U₁ →
    ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U₁ →
    (∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g u) →
    (∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_ext → g u = φ (whitneyInnerCoreEuc4 u)) →
    (∀ u ∈ Metric.closedBall (0 : Euc 2) R_ext, g u ∈ T.U₁) →
    ∀ {ν₀ ν₁ : Euc 2 → Euc T.N},
      ContDiffOn ℝ ∞ ν₀ (Metric.ball (0 : Euc 2) R_ext) →
      ContDiffOn ℝ ∞ ν₁ (Metric.ball (0 : Euc 2) R_ext) →
      (∀ u ∈ Metric.ball (0 : Euc 2) R_ext,
        ‖ν₀ u‖ = 1 ∧ ‖ν₁ u‖ = 1 ∧ ⟪ν₀ u, ν₁ u⟫ = 0 ∧
        T.P_tan (g u) (ν₀ u) = ν₀ u ∧ T.P_tan (g u) (ν₁ u) = ν₁ u ∧
        ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₀ u⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ g) u h, ν₁ u⟫ = 0) →
      (∀ u : Euc 2, 63 / 64 < ‖u‖ → ‖u‖ < R_ext →
        ⟪ν₀ u, collarGSNormal0 T g φ u⟫ * ⟪ν₁ u, collarGSNormal1 T g φ u⟫ -
        ⟪ν₁ u, collarGSNormal0 T g φ u⟫ * ⟪ν₀ u, collarGSNormal1 T g φ u⟫ = 1) →
      let q : ℝ → Euc 2 := fun t =>
        WithLp.toLp 2 ![⟪ν₀ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit t)⟫,
                        ⟪ν₁ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit t)⟫]
      ∃ θ₀ : ℝ, q 0 = euc2Unit θ₀ ∧
        euc2Unit (angleLift q θ₀ (2 * Real.pi) / 2) = euc2Unit (angleLift q θ₀ 0 / 2)

/-- Helper: `whitneyInnerCoreEuc4 u` avoids `whitneyModelBigCollar` for ALL `‖u‖ ≤ 63 / 64`
(strengthening `whitneyInnerCoreEuc4_not_mem_bigCollar_of_norm_le` from `31/32` to `63/64`, since
`(1/8) * (63/64) = 126/1024 < 127/1024`!). -/
lemma whitneyInnerCoreEuc4_not_mem_bigCollar_of_norm_le_63_64 {u : Euc 2} (hu : ‖u‖ ≤ 63 / 64) :
    whitneyInnerCoreEuc4 u ∉ whitneyModelBigCollar := by
  intro ⟨_, hrad⟩
  simp only [whitneyInnerCoreEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hrad
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg u]

/-- Helper: `whitneyInnerCoreEuc4 u` avoids `whitneyModelOuterCollar` for ALL `‖u‖ < 1`. -/
lemma whitneyInnerCoreEuc4_not_mem_outerCollar_of_norm_lt_one {u : Euc 2} (hu : ‖u‖ < 1) :
    whitneyInnerCoreEuc4 u ∉ whitneyModelOuterCollar := by
  intro ⟨_, hrad⟩
  simp only [whitneyInnerCoreEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hrad
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg u]

/-- Collar control radius for Step 3 inner Whitney disc construction:
`δ_col := chainControlRadius (chainControlRadius (chainControlRadius δ_det 2) 2) 2`. -/
def step3CollarRadius (δ_det : ControlRadius) : ControlRadius :=
  chainControlRadius (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega)) 2 (by omega)

lemma step3CollarRadius_le (δ_det : ControlRadius) (x : HalfLine) :
    step3CollarRadius δ_det x ≤ δ_det x := by
  have h1 := chainControlRadius_le (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega)) (N := 2) (by omega) x
  have h2 := chainControlRadius_le (chainControlRadius δ_det 2 (by omega)) (N := 2) (by omega) x
  have h3 := chainControlRadius_le δ_det (N := 2) (by omega) x
  have hpos := δ_det.pos x
  have hpos2 := (chainControlRadius δ_det 2 (by omega)).pos x
  have hpos3 := (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega)).pos x
  dsimp only [step3CollarRadius]; linarith

set_option maxHeartbeats 800000 in
/-- **UNCONDITIONAL FRAMED INNER WHITNEY DISC THEOREM (`exists_cinfFramedDisc_rel_inward_collar_4d`)**:
Given a `SmoothOuterCollarSystem C` (at scale `step3CollarRadius δ_det`),
its standard system `S_sys` and expanded system `S_big` (containing `C.φ k '' thinBox (1/4096)`),
the `4`-chain filling hypothesis `hfill_M` at scale `step3CollarRadius δ_det`, and spin-compatibility
of `C.φ k`, **UNCONDITIONALLY** constructs a genuine **`D : CInfFramedDisc (C.b_int k)`** satisfying:
1. `HasControlDiameter r δ_det (Set.range D.framing)`
2. Full 4×4 `bijective_fderiv` everywhere on `StandardHandle`
3. Finite self-transverse interior double points (`disc_dp_open` + `disc_finite_dp`)
4. Disjoint from all other collar boundaries (`disc_disjoint_bdy_ne`) and its own boundary on
   `handleInterior` (`disc_int_disjoint_bdy`)
5. Exact agreement `discCoreMap4D D u = C.φ k (whitneyInnerCoreEuc4 u)` for `63/64 ≤ ‖u‖ ≤ R_c` (`R_c > 1`)
6. Complete avoidance `D.core u ∉ S_big.ObsAll` for `‖u‖ ≤ 63/64`! -/
theorem exists_cinfFramedDisc_rel_inward_collar_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_det : ControlRadius}
    {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (hφ_small_det : ∀ l : χ,
      HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen))
    (S_sys : AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) χ)
    (hS_sph : S_sys.sph = SmoothOuterCollarSystem.sph belt att)
    (hS_colCore : ∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hSbig_sph : S_big.sph = SmoothOuterCollarSystem.sph belt att)
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))
    (k : χ)
    (hSpin : IsSpinCompatibleWhitneyCollar (C.φ k)) :
    ∃ D : CInfFramedDisc (C.b_int k),
      HasControlDiameter r δ_det (Set.range D.framing) ∧
      (∀ q : StandardHandle,
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 q)) ∘ D.extMap) (handleToEuc4 q))) ∧
      (∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y → (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
      {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ D.core q.1 = D.core q.2}.Finite ∧
      (∀ l : χ, l ≠ k → Disjoint (Set.range D.framing) (Set.range (C.b_int l).map)) ∧
      Disjoint (D.framing '' handleInterior) (Set.range (C.b_int k).map) ∧
      (∀ u : ClosedD2, ‖(u : Euc 2)‖ ≤ 63 / 64 → D.core u ∉ S_big.ObsAll) ∧
      (∃ R_c > (1 : ℝ), ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_c →
        discCoreMap4D D u = C.φ k (whitneyInnerCoreEuc4 u)) ∧
      (∀ u : ClosedD2, 63 / 64 ≤ ‖(u : Euc 2)‖ → D.core u = C.φ k (whitneyInnerCoreEuc4 u.1)) := by
  classical
  let δ_half : ControlRadius := chainControlRadius δ_det 2 (by omega)
  let δ_circ : ControlRadius := step3CollarRadius δ_det
  -- Helper: `C.φ k (whitneyInnerCoreEuc4 u) ∉ S_sys.ObsSph` for ALL `15/16 ≤ ‖u‖ ≤ 33/32`!
  have hφ_core_not_sph : ∀ u : Euc 2, 15 / 16 ≤ ‖u‖ → ‖u‖ ≤ 33 / 32 →
      C.φ k (whitneyInnerCoreEuc4 u) ∉ (⋃ i : ι₁ ⊕ ι₂, Set.range (SmoothOuterCollarSystem.sph belt att i).core) := by
    intro u hlo hhi hmem
    have hthick : whitneyInnerCoreEuc4 u ∈ whitneyModelOuterThickOpen :=
      whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) hlo (by linarith)
    rcases mem_iUnion.mp hmem with ⟨i, hi⟩
    cases i with
    | inl x =>
      by_cases hx : x = pairX k
      · subst hx
        have hB : C.φ k (whitneyInnerCoreEuc4 u) ∈
            C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 1 ∧ z 2 = 0} := by
          rw [← C.φ_B_thick k]; exact ⟨hi, whitneyInnerCoreEuc4 u, hthick, rfl⟩
        rcases hB with ⟨z, ⟨hz_th, hz1, _⟩, hEq⟩
        have hz_eq : z = whitneyInnerCoreEuc4 u := congrArg Subtype.val
          ((C.φ_open k).injective (show C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
            C.φ k (⟨whitneyInnerCoreEuc4 u, hthick⟩ : whitneyModelOuterThickOpen).1 from hEq))
        rw [hz_eq] at hz1
        have hu1_ge : -(33 / 32 : ℝ) ≤ u 1 := (abs_le.mp (by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (1 : Fin 2)).trans hhi)).1
        change 3 / 2 + (1 / 8 : ℝ) * u 1 = 1 at hz1
        linarith
      · exact Set.disjoint_left.mp (C.φ_otherB_thick k x hx) hi ⟨whitneyInnerCoreEuc4 u, hthick, rfl⟩
    | inr y =>
      by_cases hy : y = pairY k
      · subst hy
        have hA : C.φ k (whitneyInnerCoreEuc4 u) ∈
            C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 2 - 2 * z 0 ^ 2 ∧ z 3 = 0} := by
          rw [← C.φ_A_thick k]; exact ⟨hi, whitneyInnerCoreEuc4 u, hthick, rfl⟩
        rcases hA with ⟨z, ⟨hz_th, hz1, _⟩, hEq⟩
        have hz_eq : z = whitneyInnerCoreEuc4 u := congrArg Subtype.val
          ((C.φ_open k).injective (show C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
            C.φ k (⟨whitneyInnerCoreEuc4 u, hthick⟩ : whitneyModelOuterThickOpen).1 from hEq))
        rw [hz_eq] at hz1
        have hu0 : |u 0| ≤ 33 / 32 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (0 : Fin 2)).trans hhi
        have hu1 : |u 1| ≤ 33 / 32 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (1 : Fin 2)).trans hhi
        change 3 / 2 + (1 / 8 : ℝ) * u 1 = 2 - 2 * ((1 / 8 : ℝ) * u 0) ^ 2 at hz1
        nlinarith [(abs_le.mp hu0).1, (abs_le.mp hu0).2, (abs_le.mp hu1).2]
      · exact Set.disjoint_left.mp (C.φ_otherA_thick k y hy) hi ⟨whitneyInnerCoreEuc4 u, hthick, rfl⟩
  -- Helper: `C.φ k (whitneyInnerCoreEuc4 u) ∉ S_big.ObsAll` for `31/32 ≤ ‖u‖ ≤ 63/64`!
  have hcol_avoid_big : ∀ u : Euc 2, 31 / 32 ≤ ‖u‖ → ‖u‖ ≤ 63 / 64 →
      C.φ k (whitneyInnerCoreEuc4 u) ∉ S_big.ObsAll := by
    intro u hlo hhi hmem
    have hthick := whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) (by linarith) (by linarith)
    rcases hmem with hS | hC
    · exact hφ_core_not_sph u (by linarith) (by linarith) (by simpa only [AnnularSphereCollarDualSystem.ObsSph, hSbig_sph] using hS)
    · rcases mem_iUnion.mp hC with ⟨l, hl⟩
      rw [hSbig_colCore l] at hl
      rcases hl with ⟨z, hz_big, hEq⟩
      have hz_th : z ∈ whitneyModelOuterThickOpen := by
        rw [← whitneyBigCollarTubeParam_image_Q3Closed_one] at hz_big
        exact whitneyBigCollarTubeParam_image_open_subset_outerThickOpen
          (Set.image_mono (Set.prod_mono Subset.rfl fun y hy =>
            lt_of_le_of_lt (show q3Gauge y ≤ 1 from hy) (by norm_num)) hz_big)
      by_cases hlk : l = k
      · subst hlk
        have hz_eq : z = whitneyInnerCoreEuc4 u := congrArg Subtype.val
          ((C.φ_open l).injective (show C.φ l (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
            C.φ l (⟨whitneyInnerCoreEuc4 u, hthick⟩ : whitneyModelOuterThickOpen).1 from hEq))
        exact whitneyInnerCoreEuc4_not_mem_bigCollar_of_norm_le_63_64 hhi (hz_eq ▸ hz_big)
      · exact Set.disjoint_left.mp (C.φ_pw hlk) ⟨z, hz_th, hEq⟩ ⟨whitneyInnerCoreEuc4 u, hthick, rfl⟩
  -- Helper: `C.φ k (whitneyInnerCoreEuc4 u) ∉ S_sys.ObsAll` for `31/32 ≤ ‖u‖ < 1`!
  have hcol_avoid_sys : ∀ u : Euc 2, 31 / 32 ≤ ‖u‖ → ‖u‖ < 1 →
      C.φ k (whitneyInnerCoreEuc4 u) ∉ S_sys.ObsAll := by
    intro u hlo hhi hmem
    have hthick := whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) (by linarith) (by linarith)
    rcases hmem with hS | hC
    · exact hφ_core_not_sph u (by linarith) (by linarith) (by simpa only [AnnularSphereCollarDualSystem.ObsSph, hS_sph] using hS)
    · rcases mem_iUnion.mp hC with ⟨l, hl⟩
      rw [hS_colCore l] at hl
      rcases hl with ⟨z, hz_col, hEq⟩
      have hz_th := whitneyModelOuterCollar_subset_outerThickOpen' hz_col
      by_cases hlk : l = k
      · subst hlk
        have hz_eq : z = whitneyInnerCoreEuc4 u := congrArg Subtype.val
          ((C.φ_open l).injective (show C.φ l (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
            C.φ l (⟨whitneyInnerCoreEuc4 u, hthick⟩ : whitneyModelOuterThickOpen).1 from hEq))
        exact whitneyInnerCoreEuc4_not_mem_outerCollar_of_norm_lt_one hhi (hz_eq ▸ hz_col)
      · exact Set.disjoint_left.mp (C.φ_pw hlk) ⟨z, hz_th, hEq⟩ ⟨whitneyInnerCoreEuc4 u, hthick, rfl⟩
  have hSsys_sub_Sbig : S_sys.ObsAll ⊆ S_big.ObsAll := by
    intro m hm
    rcases hm with hS | hC
    · left; simpa only [AnnularSphereCollarDualSystem.ObsSph, hS_sph, hSbig_sph] using hS
    · right; rcases mem_iUnion.mp hC with ⟨l, hl⟩
      rw [hS_colCore l] at hl
      exact mem_iUnion.mpr ⟨l, by rw [hSbig_colCore l]; exact Set.image_mono whitneyModelOuterCollar_subset_bigCollar hl⟩
  -- Helper: `C.K_W ⊆ S_sys.ObsAll`!
  have hKW_sub_Ssys : C.K_W ⊆ S_sys.ObsAll := by
    intro m hm
    rcases hm with hS | hO
    · left; simpa only [AnnularSphereCollarDualSystem.ObsSph, hS_sph] using hS
    · right; rcases mem_iUnion.mp hO with ⟨l, z, hz_open, hEq⟩
      refine mem_iUnion.mpr ⟨l, ?_⟩
      rw [hS_colCore l]
      exact ⟨z, ⟨hz_open.1, hz_open.2.le⟩, hEq⟩
  -- Helper: `C.φ k (whitneyInnerExt (euc2ProdToEuc4 (u, v))) ∉ C.K_W` for `1016/1024 ≤ ‖u‖ < 1`, `‖v‖ ≤ 1`!
  have hφ_int_disj_KW : ∀ u v : Euc 2, 1016 / 1024 ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
      C.φ k (whitneyInnerExt (euc2ProdToEuc4 (u, v))) ∉ C.K_W := by
    intro u v hu_lo hu_lt1 hv hmem
    have hthick : whitneyInnerExt (euc2ProdToEuc4 (u, v)) ∈ whitneyModelOuterThickOpen :=
      whitneyInnerExt_mem_outerThickOpen (by linarith) (by linarith) hv
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hnot_open : whitneyInnerExt (euc2ProdToEuc4 (u, v)) ∉ whitneyModelOuterOpen := by
      intro ⟨_, hrad⟩
      have h0 : whitneyInnerExt (euc2ProdToEuc4 (u, v)) 0 = (1 / 8 : ℝ) * u 0 := rfl
      have h1 : whitneyInnerExt (euc2ProdToEuc4 (u, v)) 1 = 3 / 2 + (1 / 8 : ℝ) * u 1 := rfl
      rw [h0, h1] at hrad
      nlinarith [norm_nonneg u]
    rcases hmem with hS | hO
    · rcases mem_iUnion.mp hS with ⟨i, hi⟩
      cases i with
      | inl x =>
        by_cases hx : x = pairX k
        · subst hx
          have hB : C.φ k (whitneyInnerExt (euc2ProdToEuc4 (u, v))) ∈
              C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 1 ∧ z 2 = 0} := by
            rw [← C.φ_B_thick k]; exact ⟨hi, whitneyInnerExt (euc2ProdToEuc4 (u, v)), hthick, rfl⟩
          rcases hB with ⟨z, ⟨hz_th, hz1, _⟩, hEq⟩
          have hz_eq : z = whitneyInnerExt (euc2ProdToEuc4 (u, v)) := congrArg Subtype.val
            ((C.φ_open k).injective (show C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
              C.φ k (⟨whitneyInnerExt (euc2ProdToEuc4 (u, v)), hthick⟩ : whitneyModelOuterThickOpen).1 from hEq))
          rw [hz_eq] at hz1
          have hu1 : -(1 : ℝ) ≤ u 1 := (abs_le.mp (by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (1 : Fin 2)).trans hu_lt1.le)).1
          change 3 / 2 + (1 / 8 : ℝ) * u 1 = 1 at hz1
          linarith
        · exact Set.disjoint_left.mp (C.φ_otherB_thick k x hx) hi ⟨whitneyInnerExt (euc2ProdToEuc4 (u, v)), hthick, rfl⟩
      | inr y =>
        by_cases hy : y = pairY k
        · subst hy
          have hA : C.φ k (whitneyInnerExt (euc2ProdToEuc4 (u, v))) ∈
              C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 2 - 2 * z 0 ^ 2 ∧ z 3 = 0} := by
            rw [← C.φ_A_thick k]; exact ⟨hi, whitneyInnerExt (euc2ProdToEuc4 (u, v)), hthick, rfl⟩
          rcases hA with ⟨z, ⟨hz_th, hz1, _⟩, hEq⟩
          have hz_eq : z = whitneyInnerExt (euc2ProdToEuc4 (u, v)) := congrArg Subtype.val
            ((C.φ_open k).injective (show C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
              C.φ k (⟨whitneyInnerExt (euc2ProdToEuc4 (u, v)), hthick⟩ : whitneyModelOuterThickOpen).1 from hEq))
          rw [hz_eq] at hz1
          have hu0 : |u 0| ≤ 1 := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (0 : Fin 2)).trans hu_lt1.le
          have hu1 : |u 1| ≤ 1 := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (1 : Fin 2)).trans hu_lt1.le
          change 3 / 2 + (1 / 8 : ℝ) * u 1 = 2 - 2 * ((1 / 8 : ℝ) * u 0) ^ 2 at hz1
          nlinarith [(abs_le.mp hu0).1, (abs_le.mp hu0).2, (abs_le.mp hu1).2]
        · exact Set.disjoint_left.mp (C.φ_otherA_thick k y hy) hi ⟨whitneyInnerExt (euc2ProdToEuc4 (u, v)), hthick, rfl⟩
    · rcases mem_iUnion.mp hO with ⟨l, z, hz_open, hEq⟩
      have hz_th := whitneyModelOuterCollar_subset_outerThickOpen' ⟨hz_open.1, hz_open.2.le⟩
      by_cases hlk : l = k
      · subst hlk
        have hz_eq : z = whitneyInnerExt (euc2ProdToEuc4 (u, v)) := congrArg Subtype.val
          ((C.φ_open l).injective (show C.φ l (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
            C.φ l (⟨whitneyInnerExt (euc2ProdToEuc4 (u, v)), hthick⟩ : whitneyModelOuterThickOpen).1 from hEq))
        exact hnot_open (hz_eq ▸ hz_open)
      · exact Set.disjoint_left.mp (C.φ_pw hlk) ⟨z, hz_th, hEq⟩ ⟨whitneyInnerExt (euc2ProdToEuc4 (u, v)), hthick, rfl⟩
  -- Step 1: Smooth inner disc `D_sm` avoiding `S_big.ObsAll` on `‖u‖ ≤ 63/64`, with control `< δ_half`!
  have hcollar_small : HasControlDiameter r δ_circ
      (C.φ k '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | 31 / 32 ≤ ‖u‖ ∧ ‖u‖ ≤ 1})) := by
    have hsub : C.φ k '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | 31 / 32 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) ⊆
        C.φ k '' whitneyModelOuterThickOpen := by
      rintro _ ⟨_, ⟨u, ⟨h1, h2⟩, rfl⟩, rfl⟩
      exact ⟨whitneyInnerCoreEuc4 u, whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) (by linarith) (by linarith), rfl⟩
    have hle : ∀ x : HalfLine, chainControlRadius δ_circ 4 (by omega) x ≤ δ_circ x := fun x => by
      have h1 := chainControlRadius_le δ_circ (N := 4) (by omega) x
      have hpos := δ_circ.pos x; linarith
    exact fun x hx y hy => lt_of_lt_of_le ((C.φ_small k).mono hsub x hx y hy) (hle _)
  obtain ⟨D_sm, V, hV_open, hD2_V, hDsm_sm, hDsm_col, hDsm_avoid, hDsm_small⟩ :=
    exists_smooth_inner_disc_avoiding_bigCollar_4d (δ_det := δ_half) hr S_big hfill_M
      isOpen_whitneyModelOuterThickOpen (C.φ_sm k)
      (fun u h1 h2 => whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) (by linarith) (by linarith))
      hcol_avoid_big hcollar_small
  -- Verify `D_sm` is an injective immersion on the collar annulus `{125/128 ≤ ‖u‖ ≤ 1}`!
  have hφ_core_imm : ∀ u : Euc 2, 15 / 16 < ‖u‖ → ‖u‖ < 33 / 32 →
      IsManifoldImmersionAt 2 4 (fun x => C.φ k (whitneyInnerCoreEuc4 x)) u := by
    intro u hlo hhi
    have hth := whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) hlo.le (by linarith)
    let e := chartAt Euc4 (C.φ k (whitneyInnerCoreEuc4 u))
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (C.φ k (whitneyInnerCoreEuc4 u))
    have hsrc : C.φ k (whitneyInnerCoreEuc4 u) ∈ e.source := mem_chart_source Euc4 _
    have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun x => C.φ k (whitneyInnerCoreEuc4 x)) u :=
      ((C.φ_sm k).contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hth)).comp u
        contDiff_whitneyInnerCoreEuc4.contDiffAt.contMDiffAt
    rw [isManifoldImmersionAt_iff_chart hmd he hsrc]
    have heφ_cd : ContDiffAt ℝ ∞ (e ∘ C.φ k) (whitneyInnerCoreEuc4 u) := contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)).comp _
        ((C.φ_sm k).contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hth)))
    have hfd := ((heφ_cd.differentiableAt (by simp)).hasFDerivAt.comp u
      (contDiff_whitneyInnerCoreEuc4.differentiable (by simp) u).hasFDerivAt).fderiv
    rw [show e ∘ (fun x => C.φ k (whitneyInnerCoreEuc4 x)) = (e ∘ C.φ k) ∘ whitneyInnerCoreEuc4 from rfl, hfd]
    refine (C.φ_bij k _ hth).1.comp ?_
    have hlin : HasFDerivAt whitneyInnerCoreEuc4
        ({ toFun := fun v : Euc 2 => WithLp.toLp 2 ![(1 / 8 : ℝ) * v 0, (1 / 8 : ℝ) * v 1, 0, 0]
           map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
           map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring } : Euc 2 →ₗ[ℝ] Euc4).toContinuousLinearMap u := by
      let L : Euc 2 →L[ℝ] Euc4 :=
        ({ toFun := fun v : Euc 2 => WithLp.toLp 2 ![(1 / 8 : ℝ) * v 0, (1 / 8 : ℝ) * v 1, 0, 0]
           map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
           map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring } : Euc 2 →ₗ[ℝ] Euc4).toContinuousLinearMap
      have hEq : whitneyInnerCoreEuc4 = fun v => WithLp.toLp 2 ![(0 : ℝ), 3 / 2, 0, 0] + L v := by
        funext v; ext i; fin_cases i <;> simp [whitneyInnerCoreEuc4, L]
      rw [hEq]; exact (L.hasFDerivAt (x := u)).const_add _
    rw [hlin.fderiv]
    intro a b hab
    have h0 := congrArg (fun z : Euc4 => z 0) hab
    have h1 := congrArg (fun z : Euc4 => z 1) hab
    refine PiLp.ext fun i => ?_; fin_cases i
    · change a 0 = b 0; change (1 / 8 : ℝ) * a 0 = (1 / 8 : ℝ) * b 0 at h0; linarith
    · change a 1 = b 1; change (1 / 8 : ℝ) * a 1 = (1 / 8 : ℝ) * b 1 at h1; linarith
  -- Extend `D_sm` cleanly past `‖u‖ = 1` onto `ball 0 (33/32)` BEFORE generic perturbation,
  -- so `D_sm_ext = φ ∘ whitneyInnerCoreEuc4` on `{125/128 ≤ ‖u‖ < 33/32}`!
  let D_sm_ext : Euc 2 → M := fun u =>
    if ‖u‖ ≤ 127 / 128 then D_sm u else C.φ k (whitneyInnerCoreEuc4 u)
  let V_ext : Set (Euc 2) := (V ∩ Metric.ball (0 : Euc 2) 1) ∪ {u : Euc 2 | 125 / 128 < ‖u‖ ∧ ‖u‖ < 33 / 32}
  have hVext_open : IsOpen V_ext :=
    (hV_open.inter Metric.isOpen_ball).union
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hcb_Vext : Metric.closedBall (0 : Euc 2) (65 / 64) ⊆ V_ext := fun u hu => by
    have hle : ‖u‖ ≤ 65 / 64 := mem_closedBall_zero_iff.mp hu
    by_cases h1 : ‖u‖ < 1
    · exact Or.inl ⟨hD2_V (mem_closedBall_zero_iff.mpr h1.le), mem_ball_zero_iff.mpr h1⟩
    · push Not at h1; exact Or.inr ⟨by linarith, by linarith⟩
  have hDsm_ext_on_D2 : ∀ u ∈ ClosedD2, D_sm_ext u = D_sm u := fun u hu => by
    have hle := mem_closedBall_zero_iff.mp hu
    dsimp only [D_sm_ext]; split_ifs with h1
    · rfl
    · push Not at h1; exact (hDsm_col u (by linarith) hle).symm
  have hDsm_ext_col : ∀ u : Euc 2, 125 / 128 ≤ ‖u‖ → ‖u‖ ≤ 65 / 64 →
      D_sm_ext u = C.φ k (whitneyInnerCoreEuc4 u) := fun u hlo hhi => by
    dsimp only [D_sm_ext]; split_ifs with h1
    · exact hDsm_col u hlo (by linarith)
    · rfl
  have hDsm_ext_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_sm_ext V_ext := by
    intro u hu
    rcases hu with ⟨huV, hu1⟩ | ⟨hlo, hhi⟩
    · have hO : IsOpen (V ∩ Metric.ball (0 : Euc 2) 1) := hV_open.inter Metric.isOpen_ball
      have hev : D_sm_ext =ᶠ[𝓝 u] D_sm := by
        filter_upwards [hO.mem_nhds ⟨huV, hu1⟩] with x hx
        exact hDsm_ext_on_D2 x (Metric.ball_subset_closedBall hx.2)
      exact ((hDsm_sm.contMDiffAt (hV_open.mem_nhds huV)).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hO : IsOpen {x : Euc 2 | 125 / 128 < ‖x‖ ∧ ‖x‖ < 33 / 32} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hev : D_sm_ext =ᶠ[𝓝 u] fun x => C.φ k (whitneyInnerCoreEuc4 x) := by
        filter_upwards [hO.mem_nhds ⟨hlo, hhi⟩] with x hx
        dsimp only [D_sm_ext]; split_ifs with h1
        · exact hDsm_col x hx.1.le (by linarith)
        · rfl
      have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun x => C.φ k (whitneyInnerCoreEuc4 x)) u :=
        ((C.φ_sm k).contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds
          (whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) (by linarith) (by linarith)))).comp u
          contDiff_whitneyInnerCoreEuc4.contDiffAt.contMDiffAt
      exact (hmd.congr_of_eventuallyEq hev).contMDiffWithinAt
  -- Step 2: Generic relative self-transverse immersion `g₀` fixing `{63/64 ≤ ‖u‖}` identically!
  have hf0_imm_ann : ∀ u : Euc 2, 251 / 256 ≤ ‖u‖ → ‖u‖ ≤ 1 → IsManifoldImmersionAt 2 4 D_sm_ext u := by
    intro u hlo hhi
    have hO : IsOpen {x : Euc 2 | 125 / 128 < ‖x‖ ∧ ‖x‖ < 33 / 32} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hev : D_sm_ext =ᶠ[𝓝 u] fun x => C.φ k (whitneyInnerCoreEuc4 x) := by
      filter_upwards [hO.mem_nhds ⟨by linarith, by linarith⟩] with x hx
      dsimp only [D_sm_ext]; split_ifs with h1
      · exact hDsm_col x hx.1.le (by linarith)
      · rfl
    have hgu : D_sm_ext u = C.φ k (whitneyInnerCoreEuc4 u) := hev.self_of_nhds
    let e := chartAt Euc4 (C.φ k (whitneyInnerCoreEuc4 u))
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (C.φ k (whitneyInnerCoreEuc4 u))
    have hsrc : C.φ k (whitneyInnerCoreEuc4 u) ∈ e.source := mem_chart_source Euc4 _
    have hmd1 := hDsm_ext_sm.contMDiffAt (x := u) (hVext_open.mem_nhds (hcb_Vext (mem_closedBall_zero_iff.mpr (by linarith))))
    have hmd2 : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun x => C.φ k (whitneyInnerCoreEuc4 x)) u :=
      ((C.φ_sm k).contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds
        (whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) (by linarith) (by linarith)))).comp u
        contDiff_whitneyInnerCoreEuc4.contDiffAt.contMDiffAt
    have hev_e : (e ∘ D_sm_ext) =ᶠ[𝓝 u] (e ∘ fun x => C.φ k (whitneyInnerCoreEuc4 x)) :=
      hev.mono fun x hx => congrArg e hx
    rw [isManifoldImmersionAt_iff_chart hmd1 he (hgu.symm ▸ hsrc), hev_e.fderiv_eq]
    exact (isManifoldImmersionAt_iff_chart hmd2 he hsrc).mp (hφ_core_imm u (by linarith) (by linarith))
  have hf0_inj_ann : Set.InjOn D_sm_ext {u : Euc 2 | 251 / 256 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    rintro u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ hEq
    rw [hDsm_ext_col u (by linarith) (by linarith), hDsm_ext_col v (by linarith) (by linarith)] at hEq
    have hth_u := whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) (by linarith) (by linarith)
    have hth_v := whitneyInnerCoreEuc4_mem_outerThickOpen (u := v) (by linarith) (by linarith)
    have h2 : whitneyInnerCoreEuc4 u = whitneyInnerCoreEuc4 v := congrArg Subtype.val
      ((C.φ_open k).injective (show C.φ k (⟨_, hth_u⟩ : whitneyModelOuterThickOpen).1 =
        C.φ k (⟨_, hth_v⟩ : whitneyModelOuterThickOpen).1 from hEq))
    refine PiLp.ext fun i => ?_; fin_cases i
    · change u 0 = v 0
      have h0 := congrArg (fun z : Euc4 => z 0) h2
      change (1 / 8 : ℝ) * u 0 = (1 / 8 : ℝ) * v 0 at h0; linarith
    · change u 1 = v 1
      have h1 := congrArg (fun z : Euc4 => z 1) h2
      change 3 / 2 + (1 / 8 : ℝ) * u 1 = 3 / 2 + (1 / 8 : ℝ) * v 1 at h1; linarith
  have hDsm_ext_small : HasControlDiameter r δ_half (D_sm_ext '' ClosedD2) := by
    have hEq : D_sm_ext '' ClosedD2 = D_sm '' ClosedD2 := by
      ext m; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (hDsm_ext_on_D2 u hu).symm⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, hDsm_ext_on_D2 u hu⟩
    rw [hEq]; exact hDsm_small
  obtain ⟨g₀, U₀, hU₀_open, hD2_U₀, hU₀_V, hg₀_sm_V, hg₀_fix, hg₀_avoid, hg₀_small, hg₀_imm_U₀, hg₀_trans, hg₀_fin⟩ :=
    exists_rel_generic_immersion_fixing_annulus_4d (r_in := 251 / 256) (r_out := 63 / 64)
      hr S_big.isClosed_ObsAll (by norm_num) (by norm_num) (by norm_num)
      hVext_open ((Metric.closedBall_subset_closedBall (by norm_num)).trans hcb_Vext)
      hDsm_ext_sm hf0_imm_ann hf0_inj_ann
      (fun u hu => by rw [hDsm_ext_on_D2 u (Metric.closedBall_subset_closedBall (by norm_num) hu)]; exact hDsm_avoid u (mem_closedBall_zero_iff.mp hu))
      hDsm_ext_small
  -- Note `g₀` is ALREADY defined and `C^∞` on `V_ext ⊇ closedBall 0 (65/64)`, fixes `{63/64 ≤ ‖u‖}` identically!
  -- Let `R_ext := 65 / 64` and `U₁ := U₀ ∪ {u | 63/64 < ‖u‖ ∧ ‖u‖ < 33/32}`!
  let R_ext : ℝ := 65 / 64
  let U₁ : Set (Euc 2) := U₀ ∪ {u : Euc 2 | 63 / 64 < ‖u‖ ∧ ‖u‖ < 33 / 32}
  have hU₁_open : IsOpen U₁ := hU₀_open.union
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hcbR_U₁ : Metric.closedBall (0 : Euc 2) R_ext ⊆ U₁ := fun u hu => by
    by_cases h1 : ‖u‖ ≤ 1
    · exact Or.inl (hD2_U₀ (mem_closedBall_zero_iff.mpr h1))
    · push Not at h1; exact Or.inr ⟨by linarith, by have := mem_closedBall_zero_iff.mp hu; dsimp only [R_ext] at this; linarith⟩
  have hU₁_V : U₁ ⊆ V_ext := Set.union_subset hU₀_V fun u hu => Or.inr ⟨by linarith [hu.1], hu.2⟩
  have hg₀_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₀ U₁ := hg₀_sm_V.mono hU₁_V
  have hg₀_eq_col : ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_ext → g₀ u = C.φ k (whitneyInnerCoreEuc4 u) :=
    fun u hlo hhi => (hg₀_fix u hlo).trans (hDsm_ext_col u (by linarith) hhi)
  have hg₀_imm : ∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g₀ u := fun u hu => by
    rcases hu with hu₀ | ⟨hlo, hhi⟩
    · exact hg₀_imm_U₀ u hu₀
    · have hO : IsOpen {x : Euc 2 | 63 / 64 < ‖x‖ ∧ ‖x‖ < 33 / 32} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hev : g₀ =ᶠ[𝓝 u] fun x => C.φ k (whitneyInnerCoreEuc4 x) := by
        filter_upwards [hO.mem_nhds ⟨hlo, hhi⟩] with x hx
        rw [hg₀_fix x hx.1.le]; dsimp only [D_sm_ext]; split_ifs with h1
        · exact hDsm_col x (by linarith [hx.1]) (by linarith)
        · rfl
      have hgu : g₀ u = C.φ k (whitneyInnerCoreEuc4 u) := hev.self_of_nhds
      let e := chartAt Euc4 (C.φ k (whitneyInnerCoreEuc4 u))
      have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (C.φ k (whitneyInnerCoreEuc4 u))
      have hsrc : C.φ k (whitneyInnerCoreEuc4 u) ∈ e.source := mem_chart_source Euc4 _
      have hmd1 := hg₀_sm.contMDiffAt (hU₁_open.mem_nhds (Or.inr ⟨hlo, hhi⟩))
      have hmd2 : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun x => C.φ k (whitneyInnerCoreEuc4 x)) u :=
        ((C.φ_sm k).contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds
          (whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) (by linarith) (by linarith)))).comp u
          contDiff_whitneyInnerCoreEuc4.contDiffAt.contMDiffAt
      have hev_e : (e ∘ g₀) =ᶠ[𝓝 u] (e ∘ fun x => C.φ k (whitneyInnerCoreEuc4 x)) :=
        hev.mono fun x hx => congrArg e hx
      rw [isManifoldImmersionAt_iff_chart hmd1 he (hgu.symm ▸ hsrc), hev_e.fderiv_eq]
      exact (isManifoldImmersionAt_iff_chart hmd2 he hsrc).mp (hφ_core_imm u (by linarith) (by linarith))
  -- Step 3: Build `CompactSubmanifoldTube 4 M (g₀ '' closedBall 0 R_ext)` and oriented normal frame `(ν₀, ν₁)`!
  have : Nonempty M := ⟨g₀ 0⟩
  have hKtube_cpt : IsCompact (g₀ '' Metric.closedBall (0 : Euc 2) R_ext) :=
    (isCompact_closedBall (0 : Euc 2) R_ext).image_of_continuousOn (hg₀_sm.continuousOn.mono hcbR_U₁)
  obtain ⟨T⟩ := exists_compactSubmanifoldTube (n := 4) hKtube_cpt
  have hg₀_in_U₁ : ∀ u ∈ Metric.closedBall (0 : Euc 2) R_ext, g₀ u ∈ T.U₁ :=
    fun u hu => T.K_subset_U₁ ⟨u, hu, rfl⟩
  obtain ⟨ν₀, ν₁, hν₀_sm, hν₁_sm, hν_props, hdet_pos⟩ :=
    exists_global_oriented_normal_frame_on_ball_fd T (C.φ_sm k) (C.φ_bij k)
      hU₁_open (by norm_num : (1 : ℝ) < R_ext) (by norm_num : R_ext ≤ 33 / 32)
      hcbR_U₁ hg₀_sm hg₀_imm hg₀_eq_col hg₀_in_U₁
  -- Step 4: Spin compatibility + `spin4_rot23_closed_lift_iff_even` ⇒ `Even (windingInt)`!
  have hEven : Even (windingInt (fun t =>
      WithLp.toLp 2 ![⟪ν₀ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g₀ (C.φ k) ((127 / 128 : ℝ) • euc2Unit t)⟫,
                      ⟪ν₁ ((127 / 128 : ℝ) • euc2Unit t), collarGSNormal0 T g₀ (C.φ k) ((127 / 128 : ℝ) • euc2Unit t)⟫])) := by
    obtain ⟨θ₀, hθ₀_eq, hlift⟩ := hSpin T hU₁_open (by norm_num) (by norm_num) hcbR_U₁
      hg₀_sm hg₀_imm hg₀_eq_col hg₀_in_U₁ hν₀_sm hν₁_sm hν_props hdet_pos
    have hcol := collarGSNormal_props T (C.φ_sm k) (C.φ_bij k) (by norm_num : (1 : ℝ) < R_ext) (by norm_num)
      (fun u _ h2 => T.U₁_subset_U₀ (hg₀_in_U₁ u (mem_closedBall_zero_iff.mpr h2.le)))
      (fun u h1 h2 => hg₀_eq_col u h1.le h2.le)
    let c127 : ℝ → Euc 2 := fun t => (127 / 128 : ℝ) • euc2Unit t
    have hc127_cd : ContDiff ℝ 1 c127 := (contDiff_euc2Unit.of_le (by simp)).const_smul _
    have hc127_A : ∀ t, c127 t ∈ {u : Euc 2 | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_ext} := fun t => by
      have hn : ‖c127 t‖ = 127 / 128 := by simp [c127, norm_smul, euc2Unit_norm]
      exact ⟨by rw [hn]; norm_num, by rw [hn]; norm_num [R_ext]⟩
    have hq_c1 : ContDiff ℝ 1 (fun t =>
        WithLp.toLp 2 ![⟪ν₀ (c127 t), collarGSNormal0 T g₀ (C.φ k) (c127 t)⟫,
                        ⟪ν₁ (c127 t), collarGSNormal0 T g₀ (C.φ k) (c127 t)⟫]) := by
      have hA_sub : {u : Euc 2 | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_ext} ⊆ Metric.ball (0 : Euc 2) R_ext :=
        fun u hu => mem_ball_zero_iff.mpr hu.2
      have hQ : ContDiffOn ℝ 1 (fun u => WithLp.toLp 2 ![⟪ν₀ u, collarGSNormal0 T g₀ (C.φ k) u⟫,
          ⟪ν₁ u, collarGSNormal0 T g₀ (C.φ k) u⟫]) {u : Euc 2 | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_ext} :=
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
          fin_cases i
          · exact (hν₀_sm.mono hA_sub).inner ℝ hcol.2.2.1
          · exact (hν₁_sm.mono hA_sub).inner ℝ hcol.2.2.1)).of_le (by simp)
      exact hQ.comp_contDiff hc127_cd hc127_A
    have hq_unit : ∀ t, (WithLp.toLp 2 ![⟪ν₀ (c127 t), collarGSNormal0 T g₀ (C.φ k) (c127 t)⟫,
        ⟪ν₁ (c127 t), collarGSNormal0 T g₀ (C.φ k) (c127 t)⟫] : Euc 2) 0 ^ 2 +
        (WithLp.toLp 2 ![⟪ν₀ (c127 t), collarGSNormal0 T g₀ (C.φ k) (c127 t)⟫,
        ⟪ν₁ (c127 t), collarGSNormal0 T g₀ (C.φ k) (c127 t)⟫] : Euc 2) 1 ^ 2 = 1 := fun t => by
      have hμ := hcol.2.2.2.2 (c127 t) (hc127_A t)
      have hR : c127 t ∈ Metric.ball (0 : Euc 2) R_ext := mem_ball_zero_iff.mpr (hc127_A t).2
      exact (normalFrame_transition_algebra T
        (hg₀_sm.contMDiffAt (hU₁_open.mem_nhds (hcbR_U₁ (Metric.ball_subset_closedBall hR))))
        (T.U₁_subset_U₀ (hg₀_in_U₁ (c127 t) (Metric.ball_subset_closedBall hR))) hμ.1
        (hν_props (c127 t) hR)
        ⟨hμ.2.2.2.2.2.1, hμ.2.2.2.2.2.2.1, hμ.2.2.2.2.2.2.2.1,
         hμ.2.2.2.2.2.2.2.2.1, hμ.2.2.2.2.2.2.2.2.2.1, hμ.2.2.2.2.2.2.2.2.2.2⟩).1
    have hq_per : (WithLp.toLp 2 ![⟪ν₀ (c127 (2 * Real.pi)), collarGSNormal0 T g₀ (C.φ k) (c127 (2 * Real.pi))⟫,
        ⟪ν₁ (c127 (2 * Real.pi)), collarGSNormal0 T g₀ (C.φ k) (c127 (2 * Real.pi))⟫] : Euc 2) =
        WithLp.toLp 2 ![⟪ν₀ (c127 0), collarGSNormal0 T g₀ (C.φ k) (c127 0)⟫,
        ⟪ν₁ (c127 0), collarGSNormal0 T g₀ (C.φ k) (c127 0)⟫] := by
      have he : euc2Unit (2 * Real.pi) = euc2Unit 0 := by ext i; fin_cases i <;> simp [euc2Unit]
      simp [c127, he]
    exact (spin4_rot23_closed_lift_iff_even hq_c1 hq_unit hq_per hθ₀_eq).mp hlift
  -- Step 5: Insert `|w / 2|` Whitney kinks to reach **EXACT ZERO WINDING**!
  obtain ⟨g_z, ν₀', ν₁', hgz_sm, hgz_imm, hgz_eq, hgz_avoid_big, hgz_small, hgz_in_U₁,
      hgz_trans, hgz_fin, hν₀'_sm, hν₁'_sm, hν'_props, hdet'_pos, hwind0⟩ :=
    exists_zero_winding_immersion_of_even_4d hr S_big.isClosed_ObsAll (C.φ_sm k) (C.φ_bij k)
      hU₁_open (by norm_num : (1 : ℝ) < R_ext) (by norm_num) hcbR_U₁ T
      hg₀_sm hg₀_imm hg₀_eq_col (fun u hu => hg₀_avoid u (mem_closedBall_zero_iff.mpr hu))
      hg₀_small hg₀_in_U₁ hg₀_trans hg₀_fin hν₀_sm hν₁_sm hν_props hdet_pos hEven
  -- Verify `g_z u ∉ S_sys.ObsAll` on `‖u‖ ≤ 1018 / 1024`!
  have hgz_avoid_sys : ∀ u : Euc 2, ‖u‖ ≤ 1018 / 1024 → g_z u ∉ S_sys.ObsAll := fun u hu => by
    by_cases h63 : ‖u‖ ≤ 63 / 64
    · exact fun hmem => hgz_avoid_big u h63 (hSsys_sub_Sbig hmem)
    · push Not at h63
      rw [hgz_eq u h63.le (by dsimp only [R_ext]; linarith)]
      exact hcol_avoid_sys u (by linarith) (by linarith)
  -- Step 6: Build genuine `D : CInfFramedDisc (C.b_int k)` via `cinfFramedDisc_of_zero_winding_4d`!
  obtain ⟨D, hD_core, ⟨R_c, hRc_gt1, hD_core_ext⟩, hD_small, hD_bij, hD_inner_avoid, hD_outer, _⟩ :=
    cinfFramedDisc_of_zero_winding_4d hr S_sys.isClosed_ObsAll hKW_sub_Ssys
      (C.φ_sm k) (C.φ_bij k) (hφ_small_det k) (C.b_int k) (fun _ => rfl) hφ_int_disj_KW
      hU₁_open (by norm_num : (1 : ℝ) < R_ext) (by norm_num) hcbR_U₁
      hgz_sm hgz_imm hgz_eq hgz_avoid_sys hgz_small T hgz_in_U₁
      hν₀'_sm hν₁'_sm hν'_props hdet'_pos hwind0
  -- Discharge EVERY `disc_*` property!
  refine ⟨D, hD_small, hD_bij, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `disc_dp_open`
    intro x y hxy hEq
    rw [hD_core x, hD_core y] at hEq
    have hlt1 : ∀ a b : ClosedD2, a ≠ b → g_z a.1 = g_z b.1 → (a : Euc 2) ∈ OpenD2 := by
      intro a b hab hgz_ab
      by_contra hnot
      have ha1 : ‖(a : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hnot))
      have ha_big : g_z a.1 ∈ S_big.ObsAll := by
        rw [hgz_eq a.1 (by linarith) (by dsimp only [R_ext]; linarith)]
        right; refine mem_iUnion.mpr ⟨k, ?_⟩
        rw [hSbig_colCore k]
        exact ⟨whitneyInnerCoreEuc4 a.1, whitneyModelOuterCollar_subset_bigCollar
          (whitneyInnerParam_mem_outerCollar_of_attaching (⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), by
            change (a : Euc 2) ∈ BoundaryS1; rw [mem_sphere_zero_iff_norm]; exact ha1⟩ : attachingRegion)), rfl⟩
      by_cases hb : ‖(b : Euc 2)‖ ≤ 63 / 64
      · exact hgz_avoid_big b.1 hb (hgz_ab ▸ ha_big)
      · push Not at hb
        rw [hgz_eq a.1 (by linarith) (by dsimp only [R_ext]; linarith),
          hgz_eq b.1 hb.le (le_trans (mem_closedBall_zero_iff.mp b.2) (by dsimp only [R_ext]; norm_num))] at hgz_ab
        have hth_a := whitneyInnerCoreEuc4_mem_outerThickOpen (u := a.1) (by linarith) (by linarith)
        have hth_b := whitneyInnerCoreEuc4_mem_outerThickOpen (u := b.1) (by linarith) (le_trans (mem_closedBall_zero_iff.mp b.2) (by norm_num))
        have hw_eq : whitneyInnerCoreEuc4 a.1 = whitneyInnerCoreEuc4 b.1 := congrArg Subtype.val
          ((C.φ_open k).injective (show C.φ k (⟨_, hth_a⟩ : whitneyModelOuterThickOpen).1 =
            C.φ k (⟨_, hth_b⟩ : whitneyModelOuterThickOpen).1 from hgz_ab))
        apply hab; apply Subtype.ext; refine PiLp.ext fun i => ?_; fin_cases i
        · change a.1 0 = b.1 0
          have h0 := congrArg (fun z : Euc4 => z 0) hw_eq
          change (1 / 8 : ℝ) * a.1 0 = (1 / 8 : ℝ) * b.1 0 at h0; linarith
        · change a.1 1 = b.1 1
          have h1 := congrArg (fun z : Euc4 => z 1) hw_eq
          change 3 / 2 + (1 / 8 : ℝ) * a.1 1 = 3 / 2 + (1 / 8 : ℝ) * b.1 1 at h1; linarith
    exact ⟨hlt1 x y hxy hEq, hlt1 y x hxy.symm hEq.symm⟩
  · -- `disc_finite_dp`
    refine hgz_fin.subset ?_
    rintro ⟨a, b⟩ ⟨hne, hEq⟩
    exact ⟨hne, by rwa [hD_core a, hD_core b] at hEq⟩
  · -- `disc_disjoint_bdy_ne`
    intro l hlk
    rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q_b, hEq⟩
    by_cases h1 : ‖(q.1 : Euc 2)‖ ≤ 1017 / 1024
    · refine hD_inner_avoid q h1 ?_
      rw [← hEq]
      right; refine mem_iUnion.mpr ⟨l, ?_⟩
      rw [hS_colCore l]
      exact ⟨whitneyInnerParam q_b.1, whitneyInnerParam_mem_outerCollar_of_attaching q_b, rfl⟩
    · push Not at h1
      obtain ⟨ρ_q, hρ_pos, hρ_le, hfr⟩ := hD_outer q h1.le
      have hmem_k : D.framing q ∈ C.φ k '' whitneyModelOuterThickOpen := by
        rw [hfr]
        refine ⟨whitneyInnerExt (euc2ProdToEuc4 (q.1.1, ρ_q • q.2.1)), ?_, rfl⟩
        refine whitneyInnerExt_mem_outerThickOpen (by linarith) (by linarith [mem_closedBall_zero_iff.mp q.1.2]) ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        nlinarith [mem_closedBall_zero_iff.mp q.2.2, norm_nonneg q.2.1]
      have hmem_l : D.framing q ∈ C.φ l '' whitneyModelOuterThickOpen := by
        rw [← hEq]
        exact ⟨whitneyInnerParam q_b.1,
          whitneyModelOuterCollar_subset_outerThickOpen' (whitneyInnerParam_mem_outerCollar_of_attaching q_b), rfl⟩
      exact Set.disjoint_left.mp (C.φ_pw hlk.symm) hmem_k hmem_l
  · -- `disc_int_disjoint_bdy`
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq_int, rfl⟩ ⟨q_b, hEq⟩
    by_cases h1 : ‖(q.1 : Euc 2)‖ ≤ 1017 / 1024
    · refine hD_inner_avoid q h1 ?_
      rw [← hEq]
      right; refine mem_iUnion.mpr ⟨k, ?_⟩
      rw [hS_colCore k]
      exact ⟨whitneyInnerParam q_b.1, whitneyInnerParam_mem_outerCollar_of_attaching q_b, rfl⟩
    · push Not at h1
      obtain ⟨ρ_q, hρ_pos, hρ_le, hfr⟩ := hD_outer q h1.le
      have hth1 : whitneyInnerExt (euc2ProdToEuc4 (q.1.1, ρ_q • q.2.1)) ∈ whitneyModelOuterThickOpen :=
        whitneyInnerExt_mem_outerThickOpen (by linarith) (by linarith [mem_closedBall_zero_iff.mp q.1.2]) (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
          nlinarith [mem_closedBall_zero_iff.mp q.2.2, norm_nonneg q.2.1])
      have hth2 := whitneyModelOuterCollar_subset_outerThickOpen' (whitneyInnerParam_mem_outerCollar_of_attaching q_b)
      have hz_eq : whitneyInnerExt (euc2ProdToEuc4 (q.1.1, ρ_q • q.2.1)) = whitneyInnerParam q_b.1 := congrArg Subtype.val
        ((C.φ_open k).injective (show C.φ k (⟨_, hth1⟩ : whitneyModelOuterThickOpen).1 =
          C.φ k (⟨_, hth2⟩ : whitneyModelOuterThickOpen).1 from hfr.symm.trans hEq.symm))
      have h0 := congrArg (fun z : Euc4 => z 0) hz_eq
      have h1' := congrArg (fun z : Euc4 => z 1) hz_eq
      change (1 / 8 : ℝ) * q.1.1 0 = (1 / 8 : ℝ) * q_b.1.1.1 0 at h0
      change 3 / 2 + (1 / 8 : ℝ) * q.1.1 1 = 3 / 2 + (1 / 8 : ℝ) * q_b.1.1.1 1 at h1'
      have hu_eq : q.1.1 = q_b.1.1.1 := PiLp.ext fun i => by
        fin_cases i
        · change q.1.1 0 = q_b.1.1.1 0; linarith
        · change q.1.1 1 = q_b.1.1.1 1; linarith
      have hq1_lt1 : ‖(q.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hq_int.1
      have hqb_eq1 : ‖(q_b.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q_b.2
      rw [hu_eq] at hq1_lt1; linarith
  · -- `D.core u ∉ S_big.ObsAll` on `‖u‖ ≤ 63 / 64`
    intro u hu; rw [hD_core u]; exact hgz_avoid_big u.1 hu
  · -- `discCoreMap4D D u = C.φ k (whitneyInnerCoreEuc4 u)` on `63/64 ≤ ‖u‖ ≤ min R_c R_ext`
    refine ⟨min R_c R_ext, lt_min hRc_gt1 (by norm_num), fun u hlo hhi => ?_⟩
    rw [hD_core_ext u (le_trans hhi (min_le_left _ _))]
    exact hgz_eq u hlo (le_trans hhi (min_le_right _ _))
  · -- `D.core u = C.φ k (whitneyInnerCoreEuc4 u.1)` on `63/64 ≤ ‖u‖`
    intro u hu
    rw [hD_core u]
    exact hgz_eq u.1 hu (le_trans (mem_closedBall_zero_iff.mp u.2) (by norm_num))

end Part3UnconditionalFramedDiscs

end Poincare4DModern.Outer

