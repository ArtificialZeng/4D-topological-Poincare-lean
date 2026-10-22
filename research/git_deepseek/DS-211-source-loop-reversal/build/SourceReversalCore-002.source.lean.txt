import SourceReversalTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical unitInterval
namespace Poincare4D.ActualSourceLoopReversal
open ActualIntegerFramingObstruction

theorem rev_mem (t : I) : (1 - (t : ℝ)) ∈ I := by
  constructor <;> linarith [t.property.1, t.property.2]

/-- Genuine continuous reversal of source time on the unit interval. -/
def rev : C(I,I) where
  toFun t := ⟨1 - (t : ℝ), rev_mem t⟩
  continuous_toFun :=
    (continuous_const.sub continuous_subtype_val).subtype_mk rev_mem

@[simp] theorem rev_apply (t : I) : ((rev t : I) : ℝ) = 1 - (t : ℝ) := rfl

@[simp] theorem rev_zero : rev (0 : I) = 1 := by
  ext
  simp

@[simp] theorem rev_one : rev (1 : I) = 0 := by
  ext
  simp

/-- The ACTUAL source-circle identity: reversing source time inverts the
source parameter. This is the true source inversion, not target conjugation. -/
theorem circleParameter_rev (t : I) :
    circleParameter (((1 - (t : ℝ) : ℝ) : Turns)) =
      (circleParameter (((t : ℝ) : Turns)))⁻¹ := by
  have hsub : (((1 - (t : ℝ) : ℝ) : Turns)) = -(((t : ℝ) : Turns)) := by
    rw [AddCircle.coe_sub]
    rw [show (((1 : ℝ) : Turns)) = 0 by simp]
    rw [zero_sub]
  rw [hsub]
  rw [← AddCircle.coe_neg (p := (1 : ℝ)) (x := (t : ℝ))]
  rw [circleParameter_coe, circleParameter_coe]
  rw [show 2 * Real.pi * (-(t : ℝ)) = -(2 * Real.pi * (t : ℝ)) by ring]
  rw [Circle.exp_neg]

/-- Source inversion reverses the ORIGINAL integerWinding. -/
theorem sourceReversalTarget_holds : sourceReversalTarget := by
  intro c
  let f : C(I,ℝ) := (realArgument c).comp rev
  have hf : ∀ t : I, Complex.exp ((f t : ℂ) * Complex.I) =
      normalizedValue (sourceReverseLoop c (circleParameter ((t : ℝ) : Turns))) := by
    intro t
    have h := realArgument_phase c (rev t)
    rw [rev_apply, circleParameter_rev t] at h
    simpa [f, sourceReverseLoop] using h
  have hdisp := realArgument_independent (sourceReverseLoop c) f hf
  have hf10 : f 1 - f 0 = realArgument c 0 - realArgument c 1 := by
    simp [f, rev_zero, rev_one]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (by norm_num) Real.pi_ne_zero
  apply Int.cast_injective (α := ℝ)
  apply mul_left_cancel₀ hpi
  rw [Int.cast_neg]
  calc
    2 * Real.pi * (integerWinding (sourceReverseLoop c) : ℝ)
        = realArgument (sourceReverseLoop c) 1 - realArgument (sourceReverseLoop c) 0 :=
          (realArgument_endpoint _).symm
    _ = f 1 - f 0 := hdisp.symm
    _ = realArgument c 0 - realArgument c 1 := hf10
    _ = 2 * Real.pi * (-(integerWinding c : ℝ)) := by
          linarith [realArgument_endpoint c]

end Poincare4D.ActualSourceLoopReversal
