import NativeWhitneyGlobalIntegerTwistTarget
import SourceDiskCoordinates
import WholeBoundaryTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Bundle Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistRelativeCoordinates
open ActualBoundaryTwistStrip (Plane)
open WholeWhitneyCollar (Lens BoundaryComparison)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualNativeWhitneyGlobalIntegerTwist (GlobalIntegerTwistData lowerTwistActualDisk)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualWhitneyCircle (ClosedDisk)
open ActualIntegerFramingObstruction (diskTrivialization)

def lowerTwistRelativeModelInterior : Set Plane :=
  {q | 0 < q.1 ∧ q.1 < 1 ∧ 0 ≤ q.2 ∧ q.2 < 2}

def lowerTwistRelativePatchInterior (δ : ℝ) : Set ℂ :=
  lowerTwistFitSource δ '' lowerTwistRelativeModelInterior

def lowerTwistRelativeExterior (δ : ℝ) : Set ℂ :=
  complexLens \ lowerTwistRelativePatchInterior δ

/-- Reframe the actual replacement disk, retaining every old coordinate read on
the unchanged exterior and the same original source comparison. -/
def nativeWhitneyTwistRelativeCoordinatesTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r δ : ℝ) (V sphereSheet forbidden : Set X) (m : ℤ)
    (hTwist : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m)
    (B : SmoothNormalCoordinateData β hβ complexLens)
    (χ : Lens ≃ₜ ClosedDisk), BoundaryComparison χ →
    let β' := lowerTwistActualDisk β Ψ δ m
    ∃ B' : SmoothNormalCoordinateData β' hTwist.smooth complexLens,
      IsClosed (lowerTwistRelativeExterior δ) ∧
      (∀ z ∈ lowerTwistRelativeExterior δ, β' =ᶠ[𝓝 z] β) ∧
      ∀ (z : complexLens), z.val ∉ lowerTwistRelativePatchInterior δ →
        ∀ v : TangentSpace JFour (β z),
          (diskTrivialization B ⟨z,Submodule.Quotient.mk v⟩).2 =
          (diskTrivialization B' ⟨z,Submodule.Quotient.mk
            (tangentSpaceCast JFour (β z) (β' z) v)⟩).2

end Poincare4D.ActualNativeWhitneyTwistRelativeCoordinates
#print axioms Poincare4D.ActualNativeWhitneyTwistRelativeCoordinates.nativeWhitneyTwistRelativeCoordinatesTarget
