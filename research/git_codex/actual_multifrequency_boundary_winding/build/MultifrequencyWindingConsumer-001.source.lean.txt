import MultifrequencyWindingCore
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical
namespace Poincare4D.ActualMultifrequencyBoundaryWinding
open ActualIntegerFramingObstruction ActualWindingSourcePower
open ActualIntegerFrequencyQuotient ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip

/-- Exact frozen raw type, with no supplied successful loop. -/
theorem exact_raw_consumer : multifrequencyBoundaryWindingTarget :=
  multifrequencyBoundaryWindingTarget_holds

/-- Expanded original coefficient formula for every integer frequency and every real u. -/
theorem original_bottom_reading_consumer (m : ℤ) (u : ℝ) :
    integerWinding (Rcircle.comp (sourcePower m)) = -m ∧
    (Rcircle ((Circle.exp (2*Real.pi*flatTime u))^m) : ℂ) =
      Complex.equivRealProdCLM.symm
        (-Real.sin (angle_m m u)*Real.cos (angle_m m u) /
          (Real.sqrt (1+Real.sin (angle_m m u)^2/4) *
            (Real.sqrt (1+Real.sin (angle_m m u)^2/4)-Real.sin (angle_m m u)/2)),
         -1+Real.sin (angle_m m u)^2 /
          (Real.sqrt (1+Real.sin (angle_m m u)^2/4) *
            (Real.sqrt (1+Real.sin (angle_m m u)^2/4)-Real.sin (angle_m m u)/2))) :=
  ⟨Rcircle_power_winding m,Rcircle_bottomReading m u⟩

theorem actual_bottomReading_ne_zero (m : ℤ) (u : ℝ) : bottomReading m u ≠ 0 := by
  rw [←Rcircle_bottomReading m u]
  exact (Rcircle _).property

#print axioms exact_raw_consumer
#print axioms original_bottom_reading_consumer
end Poincare4D.ActualMultifrequencyBoundaryWinding
