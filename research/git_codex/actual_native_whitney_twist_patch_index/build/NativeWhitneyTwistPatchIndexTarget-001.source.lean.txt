import NativeWhitneyTwistCommonSignTarget
import WholeBoundaryIndexFinal

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistPatchIndex
open ActualBoundaryTwistStrip (Four)
open ManifoldRelativeImmersion (JFour)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource lowerTwistFitAffine lowerTwistFitLinear)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk GlobalIntegerTwistData)
open ActualIntegerFrequencyTwistPatch (multiPatch)
open ActualIntegerFrequencyQuotient (multiReading)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (diskTrivialization Punctured integerWinding)
open ActualFramingCoordinateNaturality (orientationSign)
open ActualNativeWhitneyTwistCommonSign (lowerTwistSignAnchor)
open ActualTwistWholeBoundaryIndex (planeOf planeOf_mem)

def lowerTwistPatchFrontierBase (q : frontier RectangleRadialExcision.rectangle) :
    ClosedBoundaryTwistPatch.rectangle :=
  ⟨planeOf q.val,(planeOf_mem q.val).mpr
    (RectangleExcisionTakeover.rectangle_closed.closure_subset (frontier_subset_closure q.property))⟩

/-- The actual native normal read of the sheet vector over the entire fitted
rectangle frontier and its winding under the one fixed radial parameterization. -/
def nativeWhitneyTwistPatchIndexTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r : ℝ) (V sphereSheet forbidden : Set X) (δ : ℝ) (m : ℤ)
    (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m)
    (B : SmoothNormalCoordinateData (lowerTwistActualDisk β Ψ δ m) G.smooth complexLens)
    (z : ClosedBoundaryTwistPatch.rectangle → complexLens)
    (L : ClosedBoundaryTwistPatch.rectangle → ℂ ≃L[ℝ] ℂ),
    (∀ q, (z q).val = lowerTwistFitSource δ q.val) →
    Continuous (fun p : ClosedBoundaryTwistPatch.rectangle × ℂ => L p.1 p.2) →
    (∀ (q : ClosedBoundaryTwistPatch.rectangle) (w : Four),
      let x := lowerTwistFitAffine δ (multiPatch m q.val)
      let v : TangentSpace JFour (lowerTwistActualDisk β Ψ δ m (z q)) :=
        tangentSpaceCast JFour (Ψ x) (lowerTwistActualDisk β Ψ δ m (z q))
          (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) w))
      (diskTrivialization B ⟨z q,Submodule.Quotient.mk v⟩).2 = L q (multiReading m q.val w)) →
    ∃ b : Circle ≃ₜ frontier RectangleRadialExcision.rectangle,
      (∀ u, (b u).val = RectangleRadialExcision.boundaryPoint (1/2 : ℝ) u) ∧
      ∃ ρ : C(frontier RectangleRadialExcision.rectangle,Punctured),
        (∀ q : frontier RectangleRadialExcision.rectangle,
          let p := lowerTwistPatchFrontierBase q
          let x := lowerTwistFitAffine δ (multiPatch m (planeOf q.val))
          let v : TangentSpace JFour (lowerTwistActualDisk β Ψ δ m (z p)) :=
            tangentSpaceCast JFour (Ψ x) (lowerTwistActualDisk β Ψ δ m (z p))
              (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) ClosedBoundaryTwistPatch.e1))
          (ρ q).val = (diskTrivialization B ⟨z p,Submodule.Quotient.mk v⟩).2) ∧
        integerWinding (ρ.comp ⟨b,b.continuous⟩) = -(orientationSign (L lowerTwistSignAnchor))*m

end Poincare4D.ActualNativeWhitneyTwistPatchIndex
#print axioms Poincare4D.ActualNativeWhitneyTwistPatchIndex.nativeWhitneyTwistPatchIndexTarget
