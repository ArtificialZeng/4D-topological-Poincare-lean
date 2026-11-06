import NativeWhitneyTwistNormalFrameTarget

noncomputable section
set_option autoImplicit false
open Set Function Bundle Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistNormalFrame
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualNormalQuotientBundle (NormalTotal NormalFiber)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (diskTrivialization)

theorem continuousWhitneyNormalFrame_exact :
    continuousWhitneyNormalFrameTarget ↔
  (∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (B : SmoothNormalCoordinateData d hd complexLens)
    (w : ∀ z : complexLens, DiskNormalQuotient d z),
    Continuous (fun z : complexLens => (⟨z,w z⟩ : NormalTotal d complexLens)) →
    (∀ z, w z ≠ 0) → Nonempty (WhitneyContinuousNormalFrame B w)) := Iff.rfl

theorem nativeWhitneyTwistNormalFrame_exact :
    nativeWhitneyTwistNormalFrameTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    ∃ F : WhitneyContinuousNormalFrame C.coordinates C.extension,
      ∀ p : Frontier,
        (⟨frontierBase p,F.fiber (frontierBase p) 1⟩ : NormalTotal d complexLens) =
          ⟨frontierBase p,Submodule.Quotient.mk
            (tangentSpaceCast JFour (D.β (frontierBase p)) (d (frontierBase p)) (D.lift p))⟩) := Iff.rfl

end Poincare4D.ActualNativeWhitneyTwistNormalFrame
#print axioms Poincare4D.ActualNativeWhitneyTwistNormalFrame.continuousWhitneyNormalFrame_exact
#print axioms Poincare4D.ActualNativeWhitneyTwistNormalFrame.nativeWhitneyTwistNormalFrame_exact
