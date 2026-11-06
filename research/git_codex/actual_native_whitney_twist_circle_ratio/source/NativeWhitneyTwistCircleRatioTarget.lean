import NativeWhitneySignedBoundaryProtectedRoomTarget
import NativeWhitneyTwistRelativeCoordinatesTarget
import BottomRatioTarget
import LoopRatioTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistCircleRatio
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualNativeWhitneyGlobalIntegerTwist (GlobalIntegerTwistData lowerTwistActualDisk)
open ActualNativeWhitneyTwistRelativeCoordinates (lowerTwistRelativePatchInterior)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier circleFrontier)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (Punctured diskTrivialization)
open ActualWhitneyCircle (circleTime)
open ActualLoopRatioWinding (loopQuotient)
open ActualOriginalBoundaryRatioExcision (oneP)

def lowerTwistCircleFitTime (δ u : ℝ) : ℝ :=
  1/2+δ*(u-1/2)

/-- Exact new and old coordinate loops on the one retained original frontier. -/
def nativeWhitneyTwistCircleRatioTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (r δ : ℝ) (V : Set X) (m : ℤ)
    (hTwist : GlobalIntegerTwistData D.β Ψ r V (range S)
      (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S) δ m),
    r ≤ 1/8 →
    let β' := lowerTwistActualDisk D.β Ψ δ m
    let v : ∀ p : Frontier, TangentSpace JFour (β' (frontierBase p)) := fun p =>
      tangentSpaceCast JFour (D.β (frontierBase p)) (β' (frontierBase p)) (D.lift p)
    let Q : Frontier → NormalTotal β' complexLens :=
      fun p => ⟨frontierBase p,Submodule.Quotient.mk (v p)⟩
    ∀ (B' : SmoothNormalCoordinateData β' hTwist.smooth complexLens),
      (∀ (z : complexLens), z.val ∉ lowerTwistRelativePatchInterior δ →
        ∀ w : TangentSpace JFour (D.β z),
          (diskTrivialization D.B ⟨z,Submodule.Quotient.mk w⟩).2 =
          (diskTrivialization B' ⟨z,Submodule.Quotient.mk
            (tangentSpaceCast JFour (D.β z) (β' z) w)⟩).2) →
      Continuous Q →
      (∀ p : Frontier, (Submodule.Quotient.mk (v p) :
        DiskNormalQuotient β' (frontierBase p)) ≠ 0) →
      ∃ (newLoop : C(Circle,Punctured)) (ell : C(unitInterval,Punctured)),
        (∀ z, (newLoop z).val =
          (diskTrivialization B' (Q (circleFrontier D.χ D.comparison z))).2) ∧
        (∀ u : unitInterval, ∃ t : unitInterval,
          (t : ℝ) = lowerTwistCircleFitTime δ u ∧
          (frontierBase (lowerFrontier t)).val = lowerTwistFitSource δ (u,0) ∧
          (ell u).val =
            (diskTrivialization B' (Q (lowerFrontier t))).2 /
            (diskTrivialization D.B
              ⟨frontierBase (lowerFrontier t),
                Submodule.Quotient.mk (D.lift (lowerFrontier t))⟩).2) ∧
        ell 0 = oneP ∧ ell 1 = oneP ∧
        (∀ z : Circle, 0 ≤ z.val.im → loopQuotient newLoop D.loop z =
          ell (Set.projIcc 0 1 zero_le_one (((circleTime z : ℝ)-1/2)/δ+1/2))) ∧
        (∀ z : Circle, z.val.im ≤ 0 → loopQuotient newLoop D.loop z = oneP)

end Poincare4D.ActualNativeWhitneyTwistCircleRatio
#print axioms Poincare4D.ActualNativeWhitneyTwistCircleRatio.nativeWhitneyTwistCircleRatioTarget
