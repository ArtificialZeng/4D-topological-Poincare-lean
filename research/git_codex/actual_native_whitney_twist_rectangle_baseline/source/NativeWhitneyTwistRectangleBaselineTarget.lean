import NativeWhitneyTwistPatchIndexTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistRectangleBaseline
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel lowerTwistBaseline)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistClosedBox lowerTwistOriginalSource)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource lowerTwistFitAffine lowerTwistFitLinear)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk GlobalIntegerTwistData)
open ActualNativeWhitneyTwistRelativeCoordinates (lowerTwistRelativePatchInterior)
open ActualNativeWhitneyTwistPatchIndex (lowerTwistPatchFrontierBase)
open ActualIntegerFrequencyTwistPatch (multiPatch)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (diskTrivialization Punctured)
open ActualTwistWholeBoundaryIndex (planeOf)
open ClosedBoundaryTwistPatch (straightBaseline e1)
open RectangleRadialExcision (rectangle)
open RectangleExcisionTakeover (rectangle_closed)

def lowerTwistBaselineInclusion : C(frontier rectangle,rectangle) :=
  ⟨fun p => ⟨p.val,rectangle_closed.closure_subset (frontier_subset_closure p.property)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- On the actual selected old chart the full fitted rectangle has a continuous
nonzero read. Its three unchanged sides give the exact actual new read. -/
def nativeWhitneyTwistRectangleBaselineTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (B : SmoothNormalCoordinateData β hβ complexLens) (r δ : ℝ)
    (V sphereSheet forbidden : Set X) (m : ℤ)
    (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m),
    lowerTwistClosedBox r ⊆ Ψ.source →
    (∀ t ∈ closedBall (1/2 : ℝ) r, ∀ s ∈ closedBall (0 : ℝ) r,
      (lowerTwistOriginalSource (t,s) ∈ complexLens ↔ 0 ≤ s) ∧
      Ψ (lowerTwistBaseline t s) = β (lowerTwistOriginalSource (t,s))) →
    ∃ (zOld : rectangle → complexLens) (oldRead : C(rectangle,Punctured)),
      (∀ p, (zOld p).val = lowerTwistFitSource δ (planeOf p.val)) ∧
      (∀ p : rectangle,
        let x := lowerTwistFitAffine δ (straightBaseline (planeOf p.val))
        let v := tangentSpaceCast JFour (Ψ x) (β (zOld p))
          (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) e1))
        (oldRead p).val = (diskTrivialization B ⟨zOld p,Submodule.Quotient.mk v⟩).2) ∧
      let β' := lowerTwistActualDisk β Ψ δ m
      ∀ (B' : SmoothNormalCoordinateData β' G.smooth complexLens)
        (zNew : ClosedBoundaryTwistPatch.rectangle → complexLens),
        (∀ p, (zNew p).val = lowerTwistFitSource δ p.val) →
        (∀ (z : complexLens), z.val ∉ lowerTwistRelativePatchInterior δ →
          ∀ v : TangentSpace JFour (β z),
            (diskTrivialization B ⟨z,Submodule.Quotient.mk v⟩).2 =
            (diskTrivialization B' ⟨z,Submodule.Quotient.mk
              (tangentSpaceCast JFour (β z) (β' z) v)⟩).2) →
        ∀ (newRead : C(frontier rectangle,Punctured)),
          (∀ p : frontier rectangle,
            let z := zNew (lowerTwistPatchFrontierBase p)
            let x := lowerTwistFitAffine δ (multiPatch m (planeOf p.val))
            let v := tangentSpaceCast JFour (Ψ x) (β' z)
              (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) e1))
            (newRead p).val = (diskTrivialization B' ⟨z,Submodule.Quotient.mk v⟩).2) →
          ∀ p : frontier rectangle, p.val.re = 0 ∨ p.val.re = 1 ∨ p.val.im = 2 →
            (multiPatch m =ᶠ[𝓝 (planeOf p.val)] straightBaseline) ∧
            zNew (lowerTwistPatchFrontierBase p) = zOld (lowerTwistBaselineInclusion p) ∧
            newRead p = oldRead (lowerTwistBaselineInclusion p)

end Poincare4D.ActualNativeWhitneyTwistRectangleBaseline
#print axioms Poincare4D.ActualNativeWhitneyTwistRectangleBaseline.nativeWhitneyTwistRectangleBaselineTarget
