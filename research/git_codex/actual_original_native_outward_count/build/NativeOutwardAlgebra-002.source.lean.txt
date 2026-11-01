import NativeOutwardTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Manifold Classical
namespace Poincare4D.ActualOriginalNativeOutwardCount
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open CanonicalSphereArcNormal ActualSphereCoorientationIndex ActualEndpointIntersectionCoefficients
open WholeWhitneyCollar ActualEndpointWhitneyDeterminants

theorem determinant_ordered_columns (L : V2 →L[ℝ] V2) :
    LinearMap.det L.toLinearMap=normalDet
      (L ((EuclideanSpace.basisFun (Fin 2) ℝ) 0))
      (L ((EuclideanSpace.basisFun (Fin 2) ℝ) 1)) := by
  rw [←LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis]
  change (L ((EuclideanSpace.basisFun (Fin 2) ℝ) 0)) 0 *
      (L ((EuclideanSpace.basisFun (Fin 2) ℝ) 1)) 1 -
    (L ((EuclideanSpace.basisFun (Fin 2) ℝ) 1)) 0 *
      (L ((EuclideanSpace.basisFun (Fin 2) ℝ) 0)) 1 = _
  unfold normalDet
  ring

theorem sourcePair_basis (v w : V2) (i : Fin 2) :
    sourcePair v w ((EuclideanSpace.basisFun (Fin 2) ℝ) i)=![v,w] i := by
  fin_cases i
  · change ((EuclideanSpace.basisFun (Fin 2) ℝ) 0) 0 • v +
      ((EuclideanSpace.basisFun (Fin 2) ℝ) 0) 1 • w=v
    simp
  · change ((EuclideanSpace.basisFun (Fin 2) ℝ) 1) 0 • v +
      ((EuclideanSpace.basisFun (Fin 2) ℝ) 1) 1 • w=w
    simp

/-- True determinant multiplication on the full native ordered pair. -/
theorem native_reading_determinant (F : V2 →L[ℝ] V2) (γ : ℝ → CellBoundary 3) (t : ℝ) :
    arcReadingDet F γ t=LinearMap.det F.toLinearMap *
      LinearMap.det (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1)
        (canonicalNativeNormal γ t)).toLinearMap := by
  let P := sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1) (canonicalNativeNormal γ t)
  have h := determinant_ordered_columns (F.comp P)
  dsimp only [P] at h
  simp only [ContinuousLinearMap.comp_apply,sourcePair_basis,Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [show (F.comp P).toLinearMap=F.toLinearMap.comp P.toLinearMap from rfl,LinearMap.det_comp] at h
  exact h.symm

end Poincare4D.ActualOriginalNativeOutwardCount
