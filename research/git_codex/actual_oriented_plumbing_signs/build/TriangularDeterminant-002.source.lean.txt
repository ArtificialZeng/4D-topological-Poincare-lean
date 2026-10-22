import OrientedPlumbingTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualOrientedPlumbingSigns
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy

theorem det_triangular (C : TriangularChange) :
    LinearMap.det C.Lambda.toLinearEquiv.toLinearMap = normalDet C := by
  let b := (Complex.basisOneI.prod Complex.basisOneI).reindex
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
  have hm : LinearMap.toMatrix b b C.Lambda.toLinearEquiv.toLinearMap =
      (!![1,0,(C.A 1).re,(C.A Complex.I).re;
          0,1,(C.A 1).im,(C.A Complex.I).im;
          0,0,(C.B 1).re,(C.B Complex.I).re;
          0,0,(C.B 1).im,(C.B Complex.I).im] : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LinearMap.toMatrix_apply,b,Module.Basis.repr_reindex_apply,
        Module.Basis.reindex_apply,finSumFinEquiv,Fin.addCases,C.formula]
  rw [← LinearMap.det_toMatrix b,hm,normalDet,complex_det_formula]
  norm_num [Matrix.det_succ_row_zero,Matrix.det_fin_three,Matrix.det_fin_two,
    Matrix.det_fin_one,Fin.sum_univ_succ,Fin.succAbove]
  ring

end Poincare4D.ActualOrientedPlumbingSigns
