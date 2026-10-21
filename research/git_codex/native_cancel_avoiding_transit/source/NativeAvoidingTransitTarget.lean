import NativeRelativeCancelTransit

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

/-- Pure pointwise field rate outside A and finite-time avoidance imply the
ACTUAL Classical.choose transit times equal the original height differences. -/
def avoidingTransitTimesTarget : Prop :=
  ∀ (A : Set M)
    (_hunit : ∀ z, f z∈Icc a b → z∉A → dfV I f T.cancellationField z = -1)
    (x : M) (_hx : f x∈Icc a b),
    (∀ t∈Icc (-(b-a)) (b-a), T.cancellationFlow t x∉A) →
    T.τ₀ x=f x-a ∧ T.τ₁ x=b-f x

/-- The actual existing inverse-profile calibration is unchanged at every
point with finite-time orbit avoidance; points outside the open strip need
no extra height-band assumption. -/
def avoidingTransitCalibrationTarget : Prop :=
  ∀ (A : Set M)
    (_hunit : ∀ z, f z∈Icc a b → z∉A → dfV I f T.cancellationField z = -1)
    (x : M),
    (∀ t∈Icc (-(b-a)) (b-a), T.cancellationFlow t x∉A) →
    NativeRelativeCancelTransit.calibrated T x=f x

#print avoidingTransitTimesTarget
#print avoidingTransitCalibrationTarget
end Poincare4D.NativeAvoidingTransit
