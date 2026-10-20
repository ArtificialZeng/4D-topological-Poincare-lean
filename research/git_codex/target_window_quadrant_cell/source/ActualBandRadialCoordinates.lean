import ActualBoundaryPsiTubeSym

/-!
Radial coordinates for the original floor band, including its transverse interior.
The first-coordinate identity uses the original piecewise tube formulas and does
not require the transverse parameter to lie on its boundary circle.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowFrontier

open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.BingShrinking.Whitehead

/-- The unwrapped floor-band level agrees with the original tube level for every
transverse parameter, including parameters in the open disk. -/
theorem tubeChart_band_fst_all {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) (ζ : ℂ) :
    (tubeChart ((σ : Real.Angle), ζ)).1 = ((bandLev (σ, ζ) : ℝ) : Real.Angle) := by
  unfold bandLev
  rcases lt_trichotomy σ sW1 with hσ | hσ | hσ
  · rw [tubeChart_arcI (lt_of_lt_of_le sW4_lt_sI h1) hσ, ite_eq_left hσ.le]
    rfl
  · subst hσ
    rw [tubeChart_hookA le_rfl sW1_lt_sW2.le, ite_eq_left le_rfl, φA_sW1,
      Real.cos_pi_div_two, mul_zero, mul_zero, Real.Angle.coe_zero, add_zero,
      TorusCore.ΘI_sW1, Real.Angle.coe_add, Real.Angle.coe_two_pi, zero_add]
  · rcases le_or_gt σ sW2 with hσ2 | hσ2
    · rw [tubeChart_hookA hσ.le hσ2, ite_eq_right (not_le.mpr hσ), ite_eq_left hσ2,
        ← Real.Angle.coe_add,
        show 2 * Real.pi + θA + wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φA σ)) =
          (θA + wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φA σ))) + 2 * Real.pi by ring,
        Real.Angle.coe_add _ (2 * Real.pi), Real.Angle.coe_two_pi, add_zero]
    · rw [tubeChart_arcIII hσ2 (lt_of_le_of_lt h2 sIII_lt_sW3),
        ite_eq_right (not_le.mpr hσ), ite_eq_right (not_le.mpr hσ2)]
      rfl

/-- Shrink the original transverse parameter, keeping its band longitude fixed. -/
def radialBand (s : Bool) (p : ℝ × ℂ) (t : unitInterval) : ℝ × ℂ :=
  bandPt (xor s true) (p.1, (t : ℝ) • p.2)

@[simp] theorem radialBand_one (s : Bool) (p : ℝ × ℂ) :
    radialBand s p 1 = bandPt (xor s true) p := by
  simp [radialBand]

/-- The radial path is continuous in the original tube chart and the same
unwrapped piecewise level; it is defined through the complete transverse disk. -/
theorem continuous_radialBand (s : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    Continuous (radialBand s p) := by
  have hlevel : Continuous (fun t : unitInterval => bandLev (p.1, (t : ℝ) • p.2)) := by
    unfold bandLev
    dsimp only
    split_ifs <;> fun_prop
  have hparameter : Continuous (fun t : unitInterval =>
      ((p.1 : Real.Angle), (t : ℝ) • p.2)) :=
    continuous_const.prodMk (continuous_subtype_val.smul continuous_const)
  have htube : Continuous (fun t : unitInterval =>
      tubeChart ((p.1 : Real.Angle), (t : ℝ) • p.2)) := by
    apply tubeChart.continuousOn.comp_continuous hparameter
    intro t
    apply mem_tubeChart_source
    rw [norm_smul, Real.norm_of_nonneg t.property.1, hp.2.2]
    unfold wtR
    linarith [t.property.2]
  exact hlevel.prodMk (continuous_const.mul
    ((continuous_bconj (xor s true)).comp (continuous_snd.comp htube)))

end Poincare4D.ActualBoundaryPsi.TargetWindowFrontier
