import NativeWhitneyTwistCircleRatioTarget
import NativeWhitneyTwistWindingExcisionTarget
import NativeWhitneyLowerTwistFitCalculus
import WholeBoundaryIndexTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistWindingAtRoom
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistBaseline lowerTwistSheetVector)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource lowerTwistFitAffine lowerTwistFitLinear)
open ActualNativeWhitneyGlobalIntegerTwist (GlobalIntegerTwistData lowerTwistActualDisk)
open ActualNativeWhitneyTwistRelativeCoordinates (lowerTwistRelativePatchInterior)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase lowerFrontier circleFrontier)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (Punctured diskTrivialization integerWinding)
open ActualIntegerFrequencyTwistPatch (multiPatch)
open ActualNativeWhitneyTwistWindingExcision (fittedRectangleInclusion)
open RectangleRadialExcision (rectangle boundaryPoint)
open ClosedBoundaryTwistPatch (straightBaseline e1)
open ActualTwistWholeBoundaryIndex (planeOf)

def nativeWhitneyTwistWindingAtRoomTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r δ : ℝ) (V : Set X) (m sign : ℤ)
    (G : GlobalIntegerTwistData D.β Ψ r V (range S)
      (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S) δ m),
    r ≤ 1/8 →
    let β' := lowerTwistActualDisk D.β Ψ δ m
    let v : ∀ p : Frontier, TangentSpace JFour (β' (frontierBase p)) := fun p =>
      tangentSpaceCast JFour (D.β (frontierBase p)) (β' (frontierBase p)) (D.lift p)
    let Q : Frontier → NormalTotal β' complexLens :=
      fun p => ⟨frontierBase p,Submodule.Quotient.mk (v p)⟩
    ∀ (B' : SmoothNormalCoordinateData β' G.smooth complexLens),
    (∀ (z : complexLens), z.val ∉ lowerTwistRelativePatchInterior δ →
      ∀ w : TangentSpace JFour (D.β z),
        (diskTrivialization D.B ⟨z,Submodule.Quotient.mk w⟩).2 =
        (diskTrivialization B' ⟨z,Submodule.Quotient.mk
          (tangentSpaceCast JFour (D.β z) (β' z) w)⟩).2) →
    Continuous Q →
    (∀ p : Frontier, (Submodule.Quotient.mk (v p) :
      DiskNormalQuotient β' (frontierBase p)) ≠ 0) →
    (∀ u ∈ Icc (0 : ℝ) 1,
      let t := 1/2+δ*(u-1/2)
      let z := lowerTwistFitSource δ (u,0)
      let p := lowerTwistBaseline t 0
      ∃ a : unitInterval, a.val = t ∧ (frontierBase (lowerFrontier a)).val = z ∧
        D.lift (lowerFrontier a) = mfderiv LowerTwistModel JFour Ψ p lowerTwistSheetVector ∧
        v (lowerFrontier a) = mfderiv LowerTwistModel JFour Ψ p lowerTwistSheetVector) →
    ∀ (b : Circle ≃ₜ frontier rectangle),
    (∀ z, (b z).val = boundaryPoint (1/2) z) →
    ∀ (oldRead : C(rectangle,Punctured)) (newRead : C(frontier rectangle,Punctured))
      (zOld : rectangle → complexLens) (zNew : frontier rectangle → complexLens),
    (∀ p, (zOld p).val = lowerTwistFitSource δ (planeOf p.val)) →
    (∀ p, (zNew p).val = lowerTwistFitSource δ (planeOf p.val)) →
    (∀ p : rectangle,
      let x := lowerTwistFitAffine δ (straightBaseline (planeOf p.val))
      let w := tangentSpaceCast JFour (Ψ x) (D.β (zOld p))
        (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) e1))
      (oldRead p).val = (diskTrivialization D.B ⟨zOld p,Submodule.Quotient.mk w⟩).2) →
    (∀ p : frontier rectangle,
      let x := lowerTwistFitAffine δ (multiPatch m (planeOf p.val))
      let w := tangentSpaceCast JFour (Ψ x) (β' (zNew p))
        (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) e1))
      (newRead p).val = (diskTrivialization B' ⟨zNew p,Submodule.Quotient.mk w⟩).2) →
    (∀ p : frontier rectangle, p.val.re = 0 ∨ p.val.re = 1 ∨ p.val.im = 2 →
      newRead p = oldRead (fittedRectangleInclusion p)) →
    integerWinding (newRead.comp ⟨b,b.continuous⟩) = -sign * m →
    ∃ newLoop : C(Circle,Punctured),
      (∀ z, (newLoop z).val = (diskTrivialization B' (Q (circleFrontier D.χ D.comparison z))).2) ∧
      integerWinding newLoop = integerWinding D.loop + sign * m

end Poincare4D.ActualNativeWhitneyTwistWindingAtRoom
#print axioms Poincare4D.ActualNativeWhitneyTwistWindingAtRoom.nativeWhitneyTwistWindingAtRoomTarget
