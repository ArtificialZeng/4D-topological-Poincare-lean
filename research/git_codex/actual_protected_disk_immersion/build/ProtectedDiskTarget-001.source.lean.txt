import OpenHomotopyMain

/-! The actual compact-support choice for a protected disk crossing. Boundary
values may move. This supplies no attaching-collar equivalence or Whitney/DET. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedDiskImmersion
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour)

def protectedDiskImmersionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ → X), Continuous δ →
    ∀ (R : ℝ), 0 < R → ∀ (p : ℂ), p ∈ ball (0 : ℂ) R →
    ∀ (V : Set ℂ), IsOpen V → p ∈ V → V ⊆ ball (0 : ℂ) R →
    (∀ z, JFour.IsInteriorPoint (δ z)) →
    (∀ z, z ∉ closedBall (0 : ℂ) (2 * R) → ContMDiffAt IPlane JFour ∞ δ z) →
    (∀ z ∈ V, ContMDiffAt IPlane JFour ∞ δ z ∧
      Injective (mfderiv IPlane JFour δ z)) →
    ∀ (E : Set X), IsClosed E →
    (∀ z ∈ closedBall (0 : ℂ) R, δ z ∈ E ↔ z = p) →
    ∃ d : ℂ → X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z, JFour.IsInteriorPoint (d z)) ∧ Continuous d ∧
      ∃ r : ℝ, 0 < r ∧ closedBall p r ⊆ V ∧
        ∃ C : Set ℂ, IsCompact C ∧ C ⊆ ball (0 : ℂ) (3 * R) ∧
          (∀ z, z ∉ C → d =ᶠ[𝓝 z] δ) ∧
          ∃ H : ContinuousMap (unitInterval × ℂ) X,
            (∀ z, H (0,z) = δ z ∧ H (1,z) = d z) ∧
            (∀ t z, z ∈ closedBall p r → H (t,z) = δ z) ∧
            (∀ t z, z ∉ ball (0 : ℂ) (3 * R) → H (t,z) = δ z) ∧
            ∀ t z, z ∈ closedBall (0 : ℂ) R → (H (t,z) ∈ E ↔ z = p)

end Poincare4D.ActualProtectedDiskImmersion
#print Poincare4D.ActualProtectedDiskImmersion.protectedDiskImmersionTarget
