import NativeTubeRoleTangentRead

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ActualSmoothMorseNormalProducts ActualWhitneyMeetingEndpointSignComparison TransverseSphereIntersections

/-- The true product manifold field and true smooth product field agree in
actual own-point coordinates, including all rank-index transports. -/
theorem actual_product_smooth_own_chart_value (s : ℝ) (w : NormalSphereProduct s) :
    (actualNormalSphereProductSmoothOrientation s).val w =
      (by simpa [NativeTwo,Module.finrank_prod] using
        (Orientation.map (Fin (Module.finrank ℝ NativeTwo + Module.finrank ℝ NativeTwo))
          (chartTangentEquiv NormalProductModel w).toLinearEquiv
          ((actualNormalSphereProductManifoldOrientation s).orientation w)) :
        Orientation ℝ (NativeTwo × NativeTwo) (Fin (Module.finrank ℝ (NativeTwo × NativeTwo)))) := by
  have hd : Module.finrank ℝ NativeTwo + Module.finrank ℝ NativeTwo =
      Module.finrank ℝ (NativeTwo × NativeTwo) := by simp only [Module.finrank_prod]
  have h1 : Module.finrank ℝ NativeTwo + Module.finrank ℝ NativeTwo = 4 := by simp [NativeTwo]
  have h2 : Module.finrank ℝ (NativeTwo × NativeTwo) = 4 := by simp [NativeTwo,Module.finrank_prod]
  unfold actualNormalSphereProductSmoothOrientation
  rw [actual_manifold_smooth_native_value]
  change Orientation.map (Fin (Module.finrank ℝ (NativeTwo × NativeTwo)))
      (chartTangentEquiv NormalProductModel w).toLinearEquiv
      ((cast (congrArg (fun k => DifferentialGeometry.ManifoldOrientation NormalProductModel
        (NormalSphereProduct s) k) h2.symm)
        (cast (congrArg (fun k => DifferentialGeometry.ManifoldOrientation NormalProductModel
          (NormalSphereProduct s) k) h1) (actualNormalSphereProductManifoldOrientation s))).orientation w) =
    cast (congrArg (fun k => Orientation ℝ (NativeTwo × NativeTwo) (Fin k)) h2.symm)
      (cast (congrArg (fun k => Orientation ℝ (NativeTwo × NativeTwo) (Fin k)) h1)
        (Orientation.map (Fin (Module.finrank ℝ NativeTwo + Module.finrank ℝ NativeTwo))
          (chartTangentEquiv NormalProductModel w).toLinearEquiv
          ((actualNormalSphereProductManifoldOrientation s).orientation w)))
  rw [actual_manifold_orientation_cast_value NormalProductModel h2.symm,
    actual_manifold_orientation_cast_value NormalProductModel h1,
    actual_orientation_map_cast h2.symm,actual_orientation_map_cast h1]

#print axioms actual_product_smooth_own_chart_value
end Poincare4D.ActualNativeTubeRoleCoefficient
