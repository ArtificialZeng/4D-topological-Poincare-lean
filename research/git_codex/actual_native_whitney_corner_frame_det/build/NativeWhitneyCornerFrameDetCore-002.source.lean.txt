import NativeWhitneyCornerFrameDetLiteral
import RealLinearNormalForm

noncomputable section
set_option autoImplicit false
open Function

namespace Poincare4D.ActualNativeWhitneyCornerFrameDet
open ActualNativeStartData (sphereComplexCoordinates)
open MixedCornerFrame (quarterTurn quarterTurn_apply_zero quarterTurn_apply_one)
open ActualFramingCoordinateNaturality (real_det_formula real_linear_expansion)

theorem nativeWhitneyCornerQuarterTurnCoordinatesTarget_holds :
    nativeWhitneyCornerQuarterTurnCoordinatesTarget := by
  intro a
  apply Complex.ext
  · rw [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
    change (quarterTurn a) 0 = -a 1
    exact quarterTurn_apply_zero a
  · rw [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]
    change (quarterTurn a) 1 = a 0
    exact quarterTurn_apply_one a

theorem nativeWhitneyCornerFrameDetTarget_holds :
    nativeWhitneyCornerFrameDetTarget := by
  intro L a A hL ha hOne hI
  let B : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  let z := sphereComplexCoordinates a
  have hz : z ≠ 0 :=
    fun h => ha (sphereComplexCoordinates.injective (h.trans sphereComplexCoordinates.map_zero.symm))
  have hPos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hDetB : LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) = LinearMap.det L.toLinearMap := rfl
  have hA₀ : A 1 = z.re • B 1 + z.im • B Complex.I :=
    hOne.trans (real_linear_expansion B z)
  have hA₁ : A Complex.I = (-z.im) • B 1 + z.re • B Complex.I := by
    have hRead : A Complex.I = B (Complex.I * z) :=
      hI.trans (congrArg L (nativeWhitneyCornerQuarterTurnCoordinatesTarget_holds a))
    rw [hRead,real_linear_expansion B]
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,
      one_mul,zero_sub,zero_add]
  have hDet : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
      Complex.normSq z * LinearMap.det L.toLinearMap := by
    rw [real_det_formula A,←hDetB,real_det_formula B,hA₀,hA₁,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    ring
  refine ⟨hPos,hDet,?_⟩
  rw [hDet,sign_mul,sign_pos hPos,one_mul]

end Poincare4D.ActualNativeWhitneyCornerFrameDet
#print axioms Poincare4D.ActualNativeWhitneyCornerFrameDet.nativeWhitneyCornerQuarterTurnCoordinatesTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyCornerFrameDet.nativeWhitneyCornerFrameDetTarget_holds
