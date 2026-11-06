import NativeWhitneyLowerTwistFitTarget
import NativeWhitneyLowerTwistPastingTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyGlobalIntegerTwist
open WholeWhitneyCollar (lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistIsolation
  (lowerTwistClosedBox LowerTwistIsolationData lowerTwistOriginalBoundaryClean)
open ActualNativeWhitneyLowerTwistFit
open ActualNativeWhitneyLowerTwistPasting (lowerTwistHomotopy)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ClosedBoundaryTwistPatch (straightBaseline)

def lowerTwistActualDomain (δ : ℝ) : Set ℂ :=
  lowerTwistFitInverse δ ⁻¹' lowerTwistFitDomain

def lowerTwistActualSupport (δ : ℝ) : Set ℂ :=
  lowerTwistFitSource δ '' lowerTwistFitSupport

def lowerTwistActualHomotopy {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (β : ℂ → X)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (δ : ℝ) (m : ℤ) : unitInterval × ℂ → X :=
  lowerTwistHomotopy β Ψ (lowerTwistActualDomain δ)
    (lowerTwistFitAffine δ ∘ straightBaseline ∘ lowerTwistFitInverse δ)
    (lowerTwistFitAffine δ ∘ lowerTwistFitCut m ∘ lowerTwistFitInverse δ)

def lowerTwistActualDisk {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (β : ℂ → X)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (δ : ℝ) (m : ℤ) (z : ℂ) : X :=
  lowerTwistActualHomotopy β Ψ δ m (1,z)

/-- All changes take place in the same chart and on the same original parameter disk. -/
structure GlobalIntegerTwistData {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r : ℝ) (V sphereSheet forbidden : Set X) (δ : ℝ) (m : ℤ) : Prop where
  fit : LowerTwistFitData β Ψ r V sphereSheet δ m
  homotopy_continuous : Continuous (lowerTwistActualHomotopy β Ψ δ m)
  homotopy_start : ∀ z, lowerTwistActualHomotopy β Ψ δ m (0,z) = β z
  whole_frontier_fixed : ∀ a : unitInterval,
    EqOn (fun z => lowerTwistActualHomotopy β Ψ δ m (a,z)) β
      (planeCoordinates ⁻¹' frontier lens)
  outside_support_fixed : ∀ a : unitInterval,
    EqOn (fun z => lowerTwistActualHomotopy β Ψ δ m (a,z)) β (lowerTwistActualSupport δ)ᶜ
  homotopy_room : ∀ a : unitInterval, ∀ z ∈ lowerTwistActualDomain δ,
    lowerTwistActualHomotopy β Ψ δ m (a,z) ∈ V ∧
      lowerTwistActualHomotopy β Ψ δ m (a,z) ∉ forbidden
  homotopy_interior : ∀ a : unitInterval, ∀ z ∈ planeCoordinates ⁻¹' lens,
    JFour.IsInteriorPoint (lowerTwistActualHomotopy β Ψ δ m (a,z))
  smooth : ContMDiff IPlane JFour ∞ (lowerTwistActualDisk β Ψ δ m)
  model_read : ∀ w ∈ lowerTwistFitDomain,
    lowerTwistActualDisk β Ψ δ m (lowerTwistFitSource δ w) = lowerTwistFitMap Ψ δ m w
  exterior_germ : ∀ z ∉ lowerTwistActualSupport δ,
    lowerTwistActualDisk β Ψ δ m =ᶠ[𝓝 z] β
  rank : ∀ z ∈ planeCoordinates ⁻¹' lens,
    Injective (mfderiv IPlane JFour (lowerTwistActualDisk β Ψ δ m) z)
  whole_boundary_clean : lowerTwistOriginalBoundaryClean (lowerTwistActualDisk β Ψ δ m)
  on_disk_sphere_hits : ∀ z ∈ planeCoordinates ⁻¹' lens, z ∈ lowerTwistActualDomain δ →
    (lowerTwistActualDisk β Ψ δ m z ∈ sphereSheet ↔
      z ∈ planeCoordinates ⁻¹' frontier lens ∨ z ∈ lowerTwistFitSource δ '' addedSource m)
  added_finite : (lowerTwistFitSource δ '' addedSource m).Finite

def nativeWhitneyGlobalIntegerTwistTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (ε : ℝ) (tubeTarget sphereSheet forbidden : Set X) (m : ℤ),
    ContMDiff IPlane JFour ∞ β →
    (∀ z ∈ planeCoordinates ⁻¹' lens,
      Injective (mfderiv IPlane JFour β z) ∧ JFour.IsInteriorPoint (β z)) →
    lowerTwistOriginalBoundaryClean β →
    (∀ q ∈ Ψ.source, Ψ q ∈ sphereSheet ↔ q.2.1 = 0 ∧ q.2.2 = 0) →
    LowerTwistIsolationData β ε Ψ tubeTarget forbidden →
    ∃ (r δ : ℝ) (V : Set X), IsOpen V ∧ V ⊆ tubeTarget ∧
      IsCompact (Ψ '' lowerTwistClosedBox r) ∧ Ψ '' lowerTwistClosedBox r ⊆ V ∧
      Disjoint V (β '' ((planeCoordinates ⁻¹' lens) \ ActualNativeWhitneyLowerTwistIsolation.lowerTwistDiskRoom ε)) ∧
      GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m

end Poincare4D.ActualNativeWhitneyGlobalIntegerTwist
#print axioms Poincare4D.ActualNativeWhitneyGlobalIntegerTwist.nativeWhitneyGlobalIntegerTwistTarget
