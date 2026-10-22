import ComplementaryPlaneTarget
import NormalQuotientAlgebra

noncomputable section
set_option autoImplicit false
open Function

namespace Poincare4D.ActualComplementaryPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- An actual complement of the actual range, chosen only from A. -/
def chosenComplement (A : ℂ →L[ℝ] V) : Submodule ℝ V :=
  Classical.choose (Submodule.exists_isCompl A.range)

omit [FiniteDimensional ℝ V] in
theorem chosenComplement_isCompl (A : ℂ →L[ℝ] V) :
    IsCompl A.range (chosenComplement A) :=
  Classical.choose_spec (Submodule.exists_isCompl A.range)

theorem chosenComplement_finrank (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) :
    Module.finrank ℝ (chosenComplement A) = 2 := by
  have h := Submodule.finrank_add_eq_of_isCompl (chosenComplement_isCompl A)
  have hR : Module.finrank ℝ A.range = 2 := by
    rw [LinearMap.finrank_range_of_inj hA, Complex.finrank_real_complex]
  rw [hR, hV] at h
  omega

/-- Actual normal coordinates on the chosen complement, with no frame input. -/
def normalCoordinateEquiv (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) :
    ℂ ≃ₗ[ℝ] chosenComplement A :=
  LinearEquiv.ofFinrankEq ℂ (chosenComplement A) (by rw [Complex.finrank_real_complex,
    chosenComplement_finrank hV A hA])

/-- A continuous linear equivalence whose first column is the prescribed A. -/
def productExtension (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) : (ℂ × ℂ) ≃L[ℝ] V :=
  (((LinearEquiv.ofInjective A.toLinearMap hA).prodCongr
    (normalCoordinateEquiv hV A hA)).trans
      (A.range.prodEquivOfIsCompl (chosenComplement A) (chosenComplement_isCompl A))).toContinuousLinearEquiv

@[simp] theorem productExtension_left (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) (u : ℂ) :
    productExtension hV A hA (u, 0) = A u := by
  simp [productExtension]

/-- Actual second column of the constructed equivalence. -/
def normalColumn (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) : ℂ →L[ℝ] V :=
  (productExtension hV A hA).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)

@[simp] theorem productExtension_right (hV : Module.finrank ℝ V = 4)
    (A : ℂ →L[ℝ] V) (hA : Injective A) (v : ℂ) :
    productExtension hV A hA (0, v) = normalColumn hV A hA v := rfl

end Poincare4D.ActualComplementaryPlane
