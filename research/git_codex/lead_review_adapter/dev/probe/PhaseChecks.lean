import IdealOneStepAdapterTarget
import IdealStep

noncomputable section
set_option autoImplicit false
namespace IndependentPhaseReview
open Set
open Poincare4D.IdealAdapter
open Poincare4D.IdealDesign
open Poincare4D.ActualDesignOpenCharts

-- The unary raw correction is exactly the NEGATIVE constant phase for either sign.
theorem unary_phase (s : Bool) (Z : ℂ) :
    correctionPhase (fun _ : Fin 1 => s) 0 Z =
      angleH ((-idealShift : ℝ) : Real.Angle) := by
  unfold correctionPhase childPhase
  rw [Poincare4D.ActualMultiChildFramed.innerPhaseExtension_one, one_mul]
  simp only [angleH_apply, Real.Angle.coe_neg, Real.Angle.toCircle_neg]

example : nodeSupport 0 = ∅ := by
  simp [nodeSupport]

-- Real phase lifting has a continuous circle-valued input on the entire plane.
example {n : ℕ} (s : Fin n → Bool) (k : Fin n) : Continuous (correctionPhase s k) := by
  exact ((continuous_childPhase s k).comp
    ((continuous_id.sub continuous_const).const_smul (childC (n := n))⁻¹)).mul continuous_const

-- Correcting the angular coordinate leaves the normal coordinate unchanged, for both mirrors.
example {n : ℕ} (s : Fin n → Bool) (k : Fin n) (x : TorusAmbient) :
    (stepChart s k x).2 = (idealStep s k x).2 := rfl

-- The outer hosting radius is strictly smaller than half the adjacent centre spacing.
example (n : ℕ) : 2 * ((9 / 4 : ℝ) * childC (n := n)) < 2 / ((n : ℝ) + 1) := by
  rw [Poincare4D.ActualTypeIIHatchMeridian.childC_eq]
  have hn : (0 : ℝ) < n + 1 := by positivity
  field_simp
  nlinarith

end IndependentPhaseReview
