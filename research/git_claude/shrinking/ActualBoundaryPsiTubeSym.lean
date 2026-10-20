import ActualBoundaryPsiTorusChartSurf

/-!
# E2.6c: the window symmetry exchanges the two window tubes

Same task (CL-ACTUAL-BOUNDARY-PSI), `E2-SIGMA-SOURCE-DESIGN.md`. The window symmetry is `R (θ, w) = (-θ, i w)` in the
level and the tube-chart base coordinate. On the whole floor band `sI ≤ σ ≤ sIII` (tube A: arc I end, hook A, arc III
start) the library Whitehead tube chart satisfies

  **`tubeChart_sym`**: `tubeChart (cA + cB - σ, ζ) = (-(tubeChart (σ, ζ)).1, i · (tubeChart (σ, ζ)).2)`,

so `R` maps the floor band of tube A onto the ceiling band of tube B (arc I start, hook B, arc III end), keeping the
cross-section coordinate `ζ` and reversing the core parameter. Checked piece by piece: arc I (`ΘI(σ'' - 2π) = 2π - ΘI σ`,
frames `lq, 0` ↦ `liq, π/2`), the hooks (`φB(cA + cB - σ) = φA σ`, `θB = -θA`), arc III (`ΘIII σ'' = 2π - ΘIII σ`, frames
`π` ↦ `3π/2`).

Not claimed: the band part of `Σ'` (which also needs the source band correspondences), the cells, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TorusCore

open Complex Set Metric Topology
open Poincare4D.BingShrinking.Whitehead

theorem cA_add_cB : cA + cB = 4 * Real.pi - 3 / 8 := by rw [cA_eq, cB_eq]; ring

theorem exp_pi_div_two_mul_I : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I]; push_cast; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

theorem exp_three_pi_div_two_mul_I : Complex.exp (((Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  rw [show ((Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_div_two_mul_I]; ring

theorem coe_two_pi_sub (x : ℝ) : (((2 * Real.pi - x : ℝ)) : Real.Angle) = -((x : ℝ) : Real.Angle) := by
  rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, zero_sub]

theorem ΘI_ge_of_sI {σ : ℝ} (h : sI ≤ σ) : thF' ≤ ΘI σ := by
  rw [← ΘI_sI]; unfold ΘI; linarith

theorem ΘIII_ge_of_sIII {σ : ℝ} (h : σ ≤ sIII) : thF' ≤ ΘIII σ := by
  rw [← ΘIII_sIII]; unfold ΘIII; linarith

/-- **The window symmetry on the floor band**: `R` exchanges tube A and tube B, keeping `ζ`. -/
theorem tubeChart_sym {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) (ζ : ℂ) :
    tubeChart ((((cA + cB - σ : ℝ)) : Real.Angle), ζ) =
      (-(tubeChart (((σ : ℝ) : Real.Angle), ζ)).1, Complex.I * (tubeChart (((σ : ℝ) : Real.Angle), ζ)).2) := by
  have hp := Real.two_le_pi
  have hab := cA_add_cB
  rcases lt_or_ge σ sW1 with hσ1 | hσ1
  · -- arc I: the floor end maps to the ceiling start
    have hA : sW4 < cA + cB - σ - 2 * Real.pi := by
      rw [hab]; unfold sW4; unfold sW1 at hσ1; linarith
    have hB : cA + cB - σ - 2 * Real.pi < sW1 := by
      rw [hab]; unfold sW1 sI at *; linarith
    have hcoe : (((cA + cB - σ : ℝ)) : Real.Angle) = (((cA + cB - σ - 2 * Real.pi : ℝ)) : Real.Angle) := by
      rw [Real.Angle.coe_sub _ (2 * Real.pi), Real.Angle.coe_two_pi, sub_zero]
    have hΘ : ΘI (cA + cB - σ - 2 * Real.pi) = 2 * Real.pi - ΘI σ := by rw [hab]; unfold ΘI; ring
    have hlow : 2 * Real.pi - ΘI σ ≤ 3 / 8 - 1 / 128 := by
      have := ΘI_ge_of_sI h1; unfold thF' at this; linarith
    have hlow2 : 2 * Real.pi - ΘI σ ≤ 1 / 2 := by linarith
    have hhi : 3 / 8 + 1 / 128 ≤ ΘI σ := le_trans thF'_ge (ΘI_ge_of_sI h1)
    have hhi2 : 1 ≤ ΘI σ := le_trans thF'_ge_one (ΘI_ge_of_sI h1)
    rw [hcoe, tubeChart_arcI hA hB, tubeChart_arcI (lt_of_lt_of_le sW4_lt_sI h1) hσ1]
    simp only [arcMap, hΘ, WI_of_le hlow, AI_of_le hlow2, WI_of_ge hhi, AI_of_ge hhi2, frameMap, Bool.false_eq_true,
      ↓reduceIte]
    refine Prod.ext (coe_two_pi_sub _) ?_
    dsimp only
    rw [exp_pi_div_two_mul_I]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, lq, liq]
    push_cast; ring
  rcases le_or_gt σ sW2 with hσ2 | hσ2
  · -- the hooks
    have hB1 : sW3 ≤ cA + cB - σ := by rw [hab]; unfold sW3; unfold sW2 at hσ2; linarith
    have hB2 : cA + cB - σ ≤ sW4 + 2 * Real.pi := by rw [hab]; unfold sW4; unfold sW1 at hσ1; linarith
    have hφ : φB (cA + cB - σ) = φA σ := by unfold φB φA; ring
    rw [tubeChart_hookB hB1 hB2, tubeChart_hookA hσ1 hσ2, hφ]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [neg_add, ← Real.Angle.coe_neg θA, ← Real.Angle.coe_neg (wtε * _)]
      congr 1
      congr 1
      ring
    · dsimp only
      linear_combination (-((wtr * ζ.im : ℝ) : ℂ)) * Complex.I_sq
  · -- arc III: the floor start maps to the ceiling end
    have hA : sW2 < cA + cB - σ := by rw [hab]; unfold sW2 sIII at *; linarith
    have hB : cA + cB - σ < sW3 := by rw [hab]; unfold sW3; unfold sW2 at hσ2; linarith
    have hΘ : ΘIII (cA + cB - σ) = 2 * Real.pi - ΘIII σ := by rw [hab]; unfold ΘIII; ring
    have hlow : 2 * Real.pi - ΘIII σ ≤ 3 / 8 - 1 / 128 := by
      have := ΘIII_ge_of_sIII h2; unfold thF' at this; linarith
    have hlow2 : 2 * Real.pi - ΘIII σ ≤ 1 / 2 := by linarith
    have hhi : 3 / 8 + 1 / 128 ≤ ΘIII σ := le_trans thF'_ge (ΘIII_ge_of_sIII h2)
    have hhi2 : 1 ≤ ΘIII σ := le_trans thF'_ge_one (ΘIII_ge_of_sIII h2)
    rw [tubeChart_arcIII hA hB, tubeChart_arcIII hσ2 (lt_of_le_of_lt h2 sIII_lt_sW3)]
    simp only [arcMap, WIII, AIII, hΘ, WI_of_le hlow, AI_of_le hlow2, WI_of_ge hhi, AI_of_ge hhi2, frameMap,
      ↓reduceIte, add_zero]
    refine Prod.ext (coe_two_pi_sub _) ?_
    dsimp only
    rw [exp_three_pi_div_two_mul_I, Complex.exp_pi_mul_I]
    simp only [lq, liq]
    push_cast; ring

end Poincare4D.ActualBoundaryPsi.TorusCore
