import NativeWhitneyGlobalIntegerTwistTarget
import NativeWhitneyLowerTwistFitCalculus
import IntegerFrequencyQuotientTarget
import SourceDiskCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistPatchTransition
open ActualBoundaryTwistStrip (Four)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistClosedBox)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource lowerTwistFitAffine lowerTwistFitLinear)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk GlobalIntegerTwistData)
open ActualIntegerFrequencyTwistPatch (multiPatch)
open ActualIntegerFrequencyQuotient (multiReading)
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (diskTrivialization)
open ClosedBoundaryTwistPatch (rectangle)

def nativeWhitneyTwistPatchTransitionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r : ℝ) (V sphereSheet forbidden : Set X) (δ : ℝ) (m : ℤ),
    lowerTwistClosedBox r ⊆ Ψ.source →
    ∀ (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m)
      (B : SmoothNormalCoordinateData (lowerTwistActualDisk β Ψ δ m) G.smooth (planeCoordinates ⁻¹' lens)),
      ∃ (z : rectangle → (planeCoordinates ⁻¹' lens)) (L : rectangle → ℂ ≃L[ℝ] ℂ),
        (∀ q, (z q).val = lowerTwistFitSource δ q.val) ∧
        Continuous (fun p : rectangle × ℂ => L p.1 p.2) ∧
        Continuous (fun p : rectangle × ℂ => (L p.1).symm p.2) ∧
        ∀ (q : rectangle) (w : Four),
          let x := lowerTwistFitAffine δ (multiPatch m q.val)
          let v : TangentSpace JFour (lowerTwistActualDisk β Ψ δ m (z q)) :=
            tangentSpaceCast JFour (Ψ x) (lowerTwistActualDisk β Ψ δ m (z q))
              (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) w))
          (diskTrivialization B ⟨z q,Submodule.Quotient.mk v⟩).2 = L q (multiReading m q.val w)

end Poincare4D.ActualNativeWhitneyTwistPatchTransition
#print axioms Poincare4D.ActualNativeWhitneyTwistPatchTransition.nativeWhitneyTwistPatchTransitionTarget
