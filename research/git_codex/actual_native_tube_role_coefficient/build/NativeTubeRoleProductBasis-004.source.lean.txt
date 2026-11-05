import NativeTubeRoleOrientationAlgebra
import NativeTubeRoleOrientationTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Manifold Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology.Manifold
open ActualWhitneyMeetingEndpointSignComparison ActualNativeOrientationNextSpec

def actualNormalProductReferenceOrientation :
    Orientation ℝ (NativeTwo × NativeTwo) (Fin (Module.finrank ℝ (NativeTwo × NativeTwo))) :=
  tangentOrientationEquiv productFourEquiv.symm.toLinearEquiv standardNativeOrientation

theorem actual_fold_reference_orientation :
    tangentOrientationEquiv productFourEquiv.toLinearEquiv actualNormalProductReferenceOrientation =
      standardNativeOrientation :=
  tangentOrientationEquiv_symm productFourEquiv.symm.toLinearEquiv standardNativeOrientation

/-- The explicit ordered normal/source basis has the actual folded reference
orientation; there is no unproved compatibility of an arbitrary frame. -/
theorem actual_standard_product_basis_reference :
    (by simpa [NativeTwo,Module.finrank_prod] using actualStandardNormalProductBasis.orientation :
      Orientation ℝ (NativeTwo × NativeTwo) (Fin (Module.finrank ℝ (NativeTwo × NativeTwo)))) =
        actualNormalProductReferenceOrientation := by
  apply (tangentOrientationEquiv productFourEquiv.toLinearEquiv).injective
  rw [actual_fold_reference_orientation]
  have hV : Module.finrank ℝ (NativeTwo × NativeTwo) = 4 := by simp [NativeTwo,Module.finrank_prod]
  have hW : Module.finrank ℝ NativeFour = 4 := by simp [NativeFour]
  have h := congrArg (fun B => B.orientation) actual_standard_product_basis_fold
  rw [Basis.orientation_map] at h
  change tangentOrientationEquiv productFourEquiv.toLinearEquiv
    (cast (congrArg (fun k => Orientation ℝ (NativeTwo × NativeTwo) (Fin k)) hV.symm)
      actualStandardNormalProductBasis.orientation) =
    cast (congrArg (fun k => Orientation ℝ NativeFour (Fin k)) hW.symm)
      ((Pi.basisFun ℝ (Fin 4)).map ActualIntersectionSign.euclideanCoordinates4.symm.toLinearEquiv).orientation
  rw [actual_tangent_orientation_rank_transport productFourEquiv.toLinearEquiv 4 hV hW]
  exact congrArg (fun o => cast (congrArg (fun k => Orientation ℝ NativeFour (Fin k)) hW.symm) o) h

/-- One reversed source basis vector reverses the product orientation. This
is the second-factor version of the standard product-basis calculation. -/
theorem actual_negative_source_product_basis_orientation :
    (((actualStandardNormalPlaneBasis.prod
        (actualStandardNormalPlaneBasis.unitsSMul (Function.update 1 (0 : Fin 2) (-1)))).reindex
      finSumFinEquiv)).orientation = -actualStandardNormalProductBasis.orientation := by
  have hb : actualStandardNormalPlaneBasis.prod
        (actualStandardNormalPlaneBasis.unitsSMul (Function.update 1 (0 : Fin 2) (-1))) =
      (actualStandardNormalPlaneBasis.prod actualStandardNormalPlaneBasis).unitsSMul
        (Function.update 1 (Sum.inr (0 : Fin 2)) (-1)) := by
    ext j <;> cases j <;>
      simp only [Basis.unitsSMul_apply,Basis.prod_apply,Function.update_apply,Sum.elim_inl,Sum.elim_inr] <;>
      (split_ifs <;> simp_all [Basis.unitsSMul_apply,Units.smul_def])
  rw [hb,Basis.orientation_reindex,Basis.orientation_neg_single,Orientation.reindex_neg]
  rfl

#print axioms actual_fold_reference_orientation
#print axioms actual_standard_product_basis_reference
#print axioms actual_negative_source_product_basis_orientation
end Poincare4D.ActualNativeTubeRoleCoefficient
