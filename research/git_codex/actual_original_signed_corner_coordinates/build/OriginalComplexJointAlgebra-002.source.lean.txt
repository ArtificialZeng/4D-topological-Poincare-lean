import OriginalJointCoordinateFactor
import OriginalSourceDerivativeTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualOriginalSignedCornerCoordinates
open ActualIntersectionSign ActualEndpointIntersectionCoefficients
open CleanArcRealization WhitneyBoundaryRealization

/-- Actual complex sheet derivative in the existing ordered ambient basis. -/
def complexSheetMatrix (L : ℂ →L[ℝ] FourSpace) : SheetMatrix :=
  LinearMap.toMatrix Complex.basisOneI fourBasis L.toLinearMap

/-- Actual source-transition matrix, without an orientation normalization. -/
def complexTransitionMatrix (T : (ℝ×ℝ) →L[ℝ] ℂ) : SourceMatrix :=
  !![(T (1,0)).re,(T (0,1)).re;(T (1,0)).im,(T (0,1)).im]

/-- The determinant is the actual transverse coefficient times the fixed
positive longitudinal clock speed; it need not itself be positive. -/
theorem complexTransitionMatrix_det (T : (ℝ×ℝ) →L[ℝ] ℂ) (hT : T (1,0)=2) :
    (complexTransitionMatrix T).det = 2*(T (0,1)).im := by
  simp [complexTransitionMatrix,Matrix.det_fin_two,hT]

theorem intersectionDet_eq_jointMatrix (L R : ℂ →L[ℝ] FourSpace) :
    intersectionDet L R = (jointMatrix (complexSheetMatrix L) (complexSheetMatrix R)).det := by
  rw [intersectionDet,Module.Basis.det_apply]
  congr 1
  ext i j
  fin_cases j <;> simp [Module.Basis.toMatrix_apply,complexSheetMatrix,
    LinearMap.toMatrix_apply,jointMatrix,Complex.basisOneI]

/-- Matrix of the literal canonical columns obtained by transporting the
actual source chart derivative. -/
def transportedComplexSheetMatrix (L : ℂ →L[ℝ] FourSpace)
    (T : (ℝ×ℝ) →L[ℝ] ℂ) : SheetMatrix :=
  fun i j => fourBasis.repr (L (T (if j=0 then (1,0) else (0,1)))) i

theorem transportedComplexSheetMatrix_eq_mul (L : ℂ →L[ℝ] FourSpace)
    (T : (ℝ×ℝ) →L[ℝ] ℂ) :
    transportedComplexSheetMatrix L T = complexSheetMatrix L * complexTransitionMatrix T := by
  have hsplit (z : ℂ) : L z = z.re • L 1 + z.im • L Complex.I := by
    have hz : z=z.re • (1:ℂ)+z.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hz,map_add,map_smul,map_smul]
  ext i j
  fin_cases j <;> dsimp only [transportedComplexSheetMatrix] <;> rw [hsplit] <;>
    simp [complexSheetMatrix,complexTransitionMatrix,Matrix.mul_apply,Fin.sum_univ_two,
      LinearMap.toMatrix_apply,Complex.basisOneI,mul_comm]

theorem transported_complex_joint_det (L R : ℂ →L[ℝ] FourSpace)
    (TL TR : (ℝ×ℝ) →L[ℝ] ℂ) (hL : TL (1,0)=2) (hR : TR (1,0)=2) :
    (jointMatrix (transportedComplexSheetMatrix L TL)
      (transportedComplexSheetMatrix R TR)).det =
      intersectionDet L R * (4*(TL (0,1)).im*(TR (0,1)).im) := by
  rw [transportedComplexSheetMatrix_eq_mul,transportedComplexSheetMatrix_eq_mul,
    jointMatrix_source_det,←intersectionDet_eq_jointMatrix,
    complexTransitionMatrix_det TL hL,complexTransitionMatrix_det TR hR]
  ring

end Poincare4D.ActualOriginalSignedCornerCoordinates
