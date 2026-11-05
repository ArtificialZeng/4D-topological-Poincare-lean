import NativeTubeRoleProductReading
import NativeTubeRoleProductBasis

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ActualSmoothMorseNormalProducts ActualWhitneyMeetingEndpointSignComparison TransverseSphereIntersections

section General
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The manifold/smooth conversion's native value is exactly the REAL
OWN-POINT chart image of the tangent orientation. -/
theorem actual_manifold_smooth_native_value
    (o : DifferentialGeometry.ManifoldOrientation I M (Module.finrank ℝ E)) (x : M) :
    (smoothOrientationOfManifoldOrientation I o).val x =
      Orientation.map (Fin (Module.finrank ℝ E)) (chartTangentEquiv I x).toLinearEquiv (o.orientation x) := by
  change o.orientation x = Orientation.map _ (chartTangentEquiv I x).toLinearEquiv (o.orientation x)
  rw [chartTangentEquiv_eq_model]
  induction (o.orientation x) using Module.Ray.ind with
  | h a ha => rfl

/-- Explicit rank transport of a genuine manifold orientation preserves its
actual point field. The locality proof and dimension field are transported too. -/
theorem actual_manifold_orientation_cast_value {n m : ℕ} (h : n = m)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    (cast (congrArg (fun k => DifferentialGeometry.ManifoldOrientation I M k) h) o).orientation x =
      cast (congrArg (fun k => Orientation ℝ (TangentSpace I x) (Fin k)) h) (o.orientation x) := by
  cases h
  rfl
end General

/-- Explicit finite-index basis transport preserves its true orientation. -/
theorem actual_basis_cast_orientation {V : Type} [AddCommGroup V] [Module ℝ V]
    {n m : ℕ} (h : n = m) (B : Basis (Fin n) ℝ V) :
    (cast (congrArg (fun k => Basis (Fin k) ℝ V) h) B).orientation =
      cast (congrArg (fun k => Orientation ℝ V (Fin k)) h) B.orientation := by
  cases h
  rfl

theorem actual_orientation_cast_neg {V : Type} [AddCommGroup V] [Module ℝ V]
    {n m : ℕ} (h : n = m) (o : Orientation ℝ V (Fin n)) :
    cast (congrArg (fun k => Orientation ℝ V (Fin k)) h) (-o) =
      -cast (congrArg (fun k => Orientation ℝ V (Fin k)) h) o := by
  cases h
  rfl

/-- Actual normal factor reading through its OWN-POINT chart. -/
theorem actual_normal_ball_manifold_native_value {s : ℝ} (b : NormalBall s) :
    Orientation.map (Fin (Module.finrank ℝ NativeTwo))
      (chartTangentEquiv 𝓘(ℝ,NativeTwo) b).toLinearEquiv
      ((actualNormalBallManifoldOrientation s).orientation b) =
      (by simpa [NativeTwo] using actualStandardNormalPlaneBasis.orientation :
        Orientation ℝ NativeTwo (Fin (Module.finrank ℝ NativeTwo))) := by
  have h : (smoothOrientationOfManifoldOrientation 𝓘(ℝ,NativeTwo)
      (actualNormalBallManifoldOrientation s)).val b = (actualNormalBallSmoothOrientation s).val b :=
    congrFun (actual_normalBall_manifold_orientation_spec s) b
  exact (actual_manifold_smooth_native_value 𝓘(ℝ,NativeTwo) (actualNormalBallManifoldOrientation s) b).symm.trans
    (h.trans (actual_normal_ball_smooth_orientation_value b))

/-- Actual sphere factor reading through its OWN-POINT chart, with the real
outward source orientation retained. -/
theorem actual_cell_sphere_manifold_native_value (u : CellBoundary 3) :
    Orientation.map (Fin (Module.finrank ℝ NativeTwo))
      (chartTangentEquiv 𝓘(ℝ,NativeTwo) u).toLinearEquiv
      (actualCellSphereManifoldOrientation.orientation u) =
      (by simpa [NativeTwo] using actualNativeSphereOutwardField (sourceSphere u) :
        Orientation ℝ NativeTwo (Fin (Module.finrank ℝ NativeTwo))) := by
  have h : (smoothOrientationOfManifoldOrientation 𝓘(ℝ,NativeTwo)
      actualCellSphereManifoldOrientation).val u = actualCellSphereSmoothOutwardOrientation.val u :=
    congrFun actual_cellSphere_manifold_orientation_spec u
  exact (actual_manifold_smooth_native_value 𝓘(ℝ,NativeTwo) actualCellSphereManifoldOrientation u).symm.trans
    (h.trans ((actual_cell_sphere_smooth_orientation_value u).trans
      (actual_sphere_smooth_orientation_value (sourceSphere u))))


#print axioms actual_manifold_smooth_native_value
#print axioms actual_normal_ball_manifold_native_value
#print axioms actual_cell_sphere_manifold_native_value
end Poincare4D.ActualNativeTubeRoleCoefficient
