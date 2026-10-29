import HalfAxisScaleCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualHalfModelPositiveDeterminant
open Set Function Metric Topology
open InteriorHalfSpace (E4 euclideanProduct)
open HalfSpaceCollar (E3)
open GlobalSelfPlumbing (Ambient)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas

lemma expMap_hasFDerivAt (x : E4) :
    HasFDerivAt expMap (axisScale (Real.exp (x 0))) x := by
  have h0 : HasFDerivAt (fun z : E4 => Real.exp (z 0))
      (Real.exp (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.exp
  have ht : HasFDerivAt (fun z : E4 => (euclideanProduct z).2)
      ((ContinuousLinearMap.snd ℝ ℝ E3).comp euclideanProduct.toContinuousLinearMap) x :=
    ((ContinuousLinearMap.snd ℝ ℝ E3).comp euclideanProduct.toContinuousLinearMap).hasFDerivAt
  have hd := euclideanProduct.symm.hasFDerivAt.comp x (h0.prodMk ht)
  have heq : euclideanProduct.symm.toContinuousLinearMap.comp
      ((Real.exp (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).prod
        ((ContinuousLinearMap.snd ℝ ℝ E3).comp euclideanProduct.toContinuousLinearMap)) =
      axisScale (Real.exp (x 0)) := by
    ext v
    rfl
  rw [heq] at hd
  exact hd

lemma logMap_hasFDerivAt (y : E4) (hy : 0 < y 0) :
    HasFDerivAt logMap (axisScale ((y 0)⁻¹)) y := by
  have h0 : HasFDerivAt (fun z : E4 => Real.log (z 0))
      ((y 0)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.log (ne_of_gt hy)
  have ht : HasFDerivAt (fun z : E4 => (euclideanProduct z).2)
      ((ContinuousLinearMap.snd ℝ ℝ E3).comp euclideanProduct.toContinuousLinearMap) y :=
    ((ContinuousLinearMap.snd ℝ ℝ E3).comp euclideanProduct.toContinuousLinearMap).hasFDerivAt
  have hd := euclideanProduct.symm.hasFDerivAt.comp y (h0.prodMk ht)
  have heq : euclideanProduct.symm.toContinuousLinearMap.comp
      (((y 0)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).prod
        ((ContinuousLinearMap.snd ℝ ℝ E3).comp euclideanProduct.toContinuousLinearMap)) =
      axisScale ((y 0)⁻¹) := by
    ext v
    rfl
  rw [heq] at hd
  exact hd

lemma expMap_fderiv_det_pos (x : E4) :
    0 < LinearMap.det (fderiv ℝ expMap x).toLinearMap := by
  rw [(expMap_hasFDerivAt x).fderiv,axisScale_det]
  exact Real.exp_pos _

lemma logMap_fderiv_det_pos (y : E4) (hy : 0 < y 0) :
    0 < LinearMap.det (fderiv ℝ logMap y).toLinearMap := by
  rw [(logMap_hasFDerivAt y hy).fderiv,axisScale_det]
  exact inv_pos.mpr hy

end Poincare4D.ActualHalfModelPositiveDeterminant
#print axioms Poincare4D.ActualHalfModelPositiveDeterminant.expMap_fderiv_det_pos
#print axioms Poincare4D.ActualHalfModelPositiveDeterminant.logMap_fderiv_det_pos
