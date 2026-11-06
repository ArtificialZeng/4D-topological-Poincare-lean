import NativeWhitneyLowerTwistIsolationTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerTwistPasting
open WholeWhitneyCollar (lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistClosedBox)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Interpolate the old and new coordinates inside the literal isolated box. -/
def lowerTwistInterpolate (b q : ℂ → LowerTwistSource) (p : unitInterval × ℂ) :
    LowerTwistSource :=
  (1 - (p.1 : ℝ)) • b p.2 + (p.1 : ℝ) • q p.2

open Classical in
/-- The actual insertion family, defined on the original source with all other points fixed. -/
def lowerTwistHomotopy (β : ℂ → X)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (D : Set ℂ) (b q : ℂ → LowerTwistSource) (p : unitInterval × ℂ) : X :=
  if p.2 ∈ D then Ψ (lowerTwistInterpolate b q p) else β p.2

def nativeWhitneyLowerTwistPastingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r : ℝ) (V : Set X) (D K : Set ℂ) (b q : ℂ → LowerTwistSource),
    ContMDiff IPlane JFour ∞ β →
    (∀ z ∈ planeCoordinates ⁻¹' lens,
      Injective (mfderiv IPlane JFour β z) ∧ JFour.IsInteriorPoint (β z)) →
    IsOpen D → IsCompact K → K ⊆ D →
    lowerTwistClosedBox r ⊆ Ψ.source → Ψ '' lowerTwistClosedBox r ⊆ V →
    ContDiff ℝ ∞ b → ContDiff ℝ ∞ q →
    (∀ z ∈ D, b z ∈ lowerTwistClosedBox r ∧ q z ∈ lowerTwistClosedBox r) →
    (∀ z ∈ D, Ψ (b z) = β z) →
    EqOn q b (D ∩ Kᶜ) →
    EqOn q b (D ∩ (planeCoordinates ⁻¹' frontier lens)) →
    (∀ z ∈ D ∩ (planeCoordinates ⁻¹' lens), Injective (fderiv ℝ q z)) →
    let H := lowerTwistHomotopy β Ψ D b q
    let β' : ℂ → X := fun z => H (1,z)
    Continuous H ∧ (∀ z, H (0,z) = β z) ∧
    (∀ a : unitInterval, EqOn (fun z => H (a,z)) β (planeCoordinates ⁻¹' frontier lens)) ∧
    (∀ a : unitInterval, EqOn (fun z => H (a,z)) β Kᶜ) ∧
    (∀ a : unitInterval, ∀ z ∈ D, H (a,z) ∈ V) ∧
    (∀ a : unitInterval, ∀ z ∈ planeCoordinates ⁻¹' lens, JFour.IsInteriorPoint (H (a,z))) ∧
    ContMDiff IPlane JFour ∞ β' ∧ EqOn β' (Ψ ∘ q) D ∧
    (∀ z ∈ Kᶜ, β' =ᶠ[𝓝 z] β) ∧
    ∀ z ∈ planeCoordinates ⁻¹' lens, Injective (mfderiv IPlane JFour β' z)

end Poincare4D.ActualNativeWhitneyLowerTwistPasting
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistPasting.nativeWhitneyLowerTwistPastingTarget
