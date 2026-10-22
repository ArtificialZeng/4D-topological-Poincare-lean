import RealLinearDeformation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace unitInterval
open scoped Classical
namespace Poincare4D.ActualFramingCoordinateNaturality
open ActualIntegerFramingObstruction ActualWindingTwistAdditivity

/-- Arbitrary original punctured loops under arbitrary REAL-linear plane
isomorphisms. The actual determinant decides the signed degree. -/
theorem linearWindingNaturalityTarget_holds : linearWindingNaturalityTarget := by
  intro A c
  have hH := integerWinding_homotopy
    (show (linearLoop A c).Homotopic (loopProduct (firstColumnLoop A) (orientationLoop A c)) from
      ⟨realLinearLoopHomotopy A c⟩)
  have hreduce : integerWinding (linearLoop A c)=integerWinding (orientationLoop A c) :=
    hH.trans (integerWinding_constant_product ⟨A 1,first_column_ne_zero A⟩ _)
  rw [hreduce]
  by_cases hd : 0<LinearMap.det (A : ℂ→ₗ[ℝ]ℂ)
  · have hv : 0<(normalizedSecond A).im := (determinant_positive_iff_imag_positive A).mp hd
    simp [orientationSign,hd,orientationLoop,hv]
  · have hv : ¬0<(normalizedSecond A).im :=
      fun h=>hd ((determinant_positive_iff_imag_positive A).mpr h)
    simp [orientationSign,hd,orientationLoop,hv,integerWinding_conjugateLoop]

theorem integerWinding_real_linear_positive (A : ℂ ≃L[ℝ] ℂ)
    (hA : 0<LinearMap.det (A : ℂ→ₗ[ℝ]ℂ)) (c : C(Circle,Punctured)) :
    integerWinding (linearLoop A c)=integerWinding c := by
  rw [linearWindingNaturalityTarget_holds]
  simp [orientationSign,hA]

theorem integerWinding_real_linear_negative (A : ℂ ≃L[ℝ] ℂ)
    (hA : LinearMap.det (A : ℂ→ₗ[ℝ]ℂ)<0) (c : C(Circle,Punctured)) :
    integerWinding (linearLoop A c)= -integerWinding c := by
  rw [linearWindingNaturalityTarget_holds]
  simp [orientationSign,not_lt.mpr hA.le]

end Poincare4D.ActualFramingCoordinateNaturality
#print axioms Poincare4D.ActualFramingCoordinateNaturality.linearWindingNaturalityTarget_holds
