import InteriorChartTransport
import InteriorModelOnCore

/-! Noncriticality of the actual ORIGINAL interior rounding, using DS075's
proved uniform spatial germ.  This removes no outside-core assumptions because
none are present: every assertion is on the original smooth `R₂` chart core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.ActualInteriorCorrectionRegularity

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeCriticalAttachment ActualInteriorMorseCorrection ActualInteriorModelOnCore

variable {m k : ℕ} {hk : k ≤ m + 1} {c η : ℝ}
  {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : X → ℝ}
  {D : MorseChart (m + 1) k hk c I f} {q : RoundingData D η}

/-- The original family is differentiable at every original core point.  This
uses only the proved chart germ and smooth model, not global smoothness of f. -/
theorem original_family_mdifferentiableAt {y : MorseModel (m + 1)}
    (hy : morseNorm (m + 1) y < q.R₂) (s : ℝ) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s) (D.χ y) := by
  have hsymm := D.χ.left_inv
    (D.closedBall_subset_source y (le_of_lt (lt_of_lt_of_le hy q.R₂_le)))
  have hmodel : MDifferentiableAt 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, ℝ)
      (modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s) (D.χ.symm (D.χ y)) := by
    rw [hsymm]
    exact (differentiableAt_modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y).mdifferentiableAt
  have hpull := hmodel.comp (D.χ y)
    ((chart_and_inverse_contMDiffAt (D := D) (q := q) hy).2.mdifferentiableAt (by simp))
  exact hpull.congr_of_eventuallyEq
    ((eventually_family_eq_model (D := D) (q := q) (D.χ y) ⟨y, hy, rfl⟩).mono
      (fun z hz => hz s))

/-- The ACTUAL original family is regular on the moving model strip in the
whole open smooth chart core. No same-value critical-point uniqueness is used. -/
theorem original_family_mfderiv_ne_zero {y : MorseModel (m + 1)}
    (hy : morseNorm (m + 1) y < q.R₂) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hval : |modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y| ≤ 2 * q.τ) :
    mfderiv I 𝓘(ℝ, ℝ)
      (morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s) (D.χ y) ≠ 0 := by
  have hloc : morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s =ᶠ[𝓝 (D.χ y)]
      (fun z => modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s (D.χ.symm z)) :=
    (eventually_family_eq_model (D := D) (q := q) (D.χ y) ⟨y, hy, rfl⟩).mono (fun z hz => hz s)
  rw [Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) hloc]
  exact model_pullback_mfderiv_ne_zero (D := D) (q := q) hy s hs hval

/-- The actual correction changes the original family by a spatial constant. -/
theorem function_add_interiorCorrection_eq (s : ℝ) :
    (fun z : X => f z + interiorCorrection (D := D) (q := q) (z, s)) =
      (fun z : X => morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s z +
        c - q.ε * (1 - 2 * s)) := by
  funext z
  simp only [interiorCorrection]
  ring

/-- The actual original `f + interiorCorrection` has nonzero differential on
the moving model strip. This is the finite simultaneous patch's local producer. -/
theorem add_interiorCorrection_mfderiv_ne_zero {y : MorseModel (m + 1)}
    (hy : morseNorm (m + 1) y < q.R₂) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hval : |modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y| ≤ 2 * q.τ) :
    mfderiv I 𝓘(ℝ, ℝ)
      (fun z : X => f z + interiorCorrection (D := D) (q := q) (z, s)) (D.χ y) ≠ 0 := by
  suffices h : ∀ a : X → ℝ,
      a = (fun z => morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s z +
        c - q.ε * (1 - 2 * s)) → mfderiv I 𝓘(ℝ, ℝ) a (D.χ y) ≠ 0 by
    exact h _ (function_add_interiorCorrection_eq (D := D) (q := q) s)
  intro a ha
  subst a
  have hmd := original_family_mdifferentiableAt (D := D) (q := q) hy s
  change mfderiv I 𝓘(ℝ, ℝ)
    ((morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s + fun _ : X => c) -
      fun _ : X => q.ε * (1 - 2 * s)) (D.χ y) ≠ 0
  rw [mfderiv_sub (hmd.add (mdifferentiableAt_const (c := c)))
    (mdifferentiableAt_const (c := q.ε * (1 - 2 * s))),
    mfderiv_add hmd (mdifferentiableAt_const (c := c))]
  simpa only [mfderiv_const, add_zero, sub_zero] using
    original_family_mfderiv_ne_zero (D := D) (q := q) hy s hs hval

end Poincare4D.ActualInteriorCorrectionRegularity

#print axioms Poincare4D.ActualInteriorCorrectionRegularity.original_family_mdifferentiableAt
#print axioms Poincare4D.ActualInteriorCorrectionRegularity.original_family_mfderiv_ne_zero
#print axioms Poincare4D.ActualInteriorCorrectionRegularity.function_add_interiorCorrection_eq
#print axioms Poincare4D.ActualInteriorCorrectionRegularity.add_interiorCorrection_mfderiv_ne_zero
