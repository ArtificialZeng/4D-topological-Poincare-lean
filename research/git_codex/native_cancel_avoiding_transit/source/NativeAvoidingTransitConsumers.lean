import NativeAvoidingTransit

/-! Frozen Producer2: actual chosen transit times and calibrated equality
from finite-time avoidance, without a global antitone or Boundaryless input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeAvoidingTransit
open DifferentialGeometry.Topology NativeCancelTimeCalculus
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n→ℝ) H}
  [IsManifold I ∞ M] [T2Space M] {f : M→ℝ} {a b : ℝ}
  {c : SourceData I f a b} (T : Transit c)

/-- Exact first frozen raw target. -/
theorem exact_raw_times_consumer : avoidingTransitTimesTarget T :=
  avoidingTransitTimesTarget_holds T

/-- Exact second frozen raw target, including points outside the open strip. -/
theorem exact_raw_calibration_consumer : avoidingTransitCalibrationTarget T :=
  avoidingTransitCalibrationTarget_holds T

/-- Expanded real consumer for the forthcoming native open neighborhood.
No assumed hit-time equality, global antitone, interiority or Boundaryless. -/
theorem actual_calibrated_point_consumer (A : Set M)
    (hunit : ∀ z, f z∈Icc a b → z∉A → dfV I f T.cancellationField z = -1)
    {x : M} (havoid : ∀ t∈Icc (-(b-a)) (b-a),T.cancellationFlow t x∉A) :
    NativeRelativeCancelTransit.calibrated T x=f x :=
  calibrated_eq_of_finite_avoidance T A hunit havoid

#print exact_raw_times_consumer
#print exact_raw_calibration_consumer
#print actual_calibrated_point_consumer
#print axioms actual_calibrated_point_consumer
end Poincare4D.NativeAvoidingTransit
