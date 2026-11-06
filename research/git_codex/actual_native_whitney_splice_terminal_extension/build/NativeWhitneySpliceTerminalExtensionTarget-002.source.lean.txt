import NativeWhitneySmoothSpliceTransportTarget
import NativeWhitneyTwistNormalFrameTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySpliceTerminalExtension
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualImmersionSelfPairs (doublePointImages)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase circleFrontier sameSourceDiskHomeo)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceBlendNonzero originalSpliceLeft originalSpliceMiddle originalSpliceRight)
open ActualNativeWhitneySmoothSpliceTransport
  (selectedOriginalSmoothSplice correctedSpliceDisk correctedSpliceLift correctedSmoothSpliceProperty)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase)
open ActualIntegerFramingObstruction (Punctured diskTrivialization integerWinding)

section Selected

variable {X ι : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
  {E : ι ≃ expandedSphereHits S g R} {i j : ι}
  {D : ProtectedOriginalSignedBoundaryData S g R E i j}

/-- The terminal smooth boundary class, not the initial extension, gives
the actual prescribed first column on every point of the corrected lens. -/
def correctedSpliceTerminalExtension (C : CorrectedOriginalWhitneyData D)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p))) : Prop :=
  let d := correctedSpliceDisk C
  let e := sameSourceDiskHomeo D.χ
  let p := circleFrontier D.χ D.comparison
  let Q := fun a : Frontier =>
    (⟨frontierBase a,Submodule.Quotient.mk (correctedSpliceLift C v 1 a)⟩ :
      NormalTotal d complexLens)
  ∃ loop : C(Circle,Punctured),
    (∀ u, (loop u).val = (diskTrivialization C.coordinates (Q (p u))).2) ∧
    C.newLoop.Homotopic loop ∧ integerWinding loop = 0 ∧
    ∃ (terminalBoundary : ActualBoundarySection d complexLens e)
      (w : ∀ z : complexLens, DiskNormalQuotient d z),
      (∀ u, (⟨boundaryBase e u,terminalBoundary.value u⟩ : NormalTotal d complexLens) = Q (p u)) ∧
      Continuous (fun z : complexLens => (⟨z,w z⟩ : NormalTotal d complexLens)) ∧
      (∀ z, w z ≠ 0) ∧ (∀ u, w (boundaryBase e u) = terminalBoundary.value u) ∧
      (∀ a : Frontier, (⟨frontierBase a,w (frontierBase a)⟩ : NormalTotal d complexLens) = Q a) ∧
      ∃ F : WhitneyContinuousNormalFrame C.coordinates w,
        (∀ z, F.fiber z 1 = w z) ∧
        (∀ z, 0 < LinearMap.det (F.complexChange z : ℂ →ₗ[ℝ] ℂ)) ∧
        ∀ a : Frontier, (⟨frontierBase a,F.fiber (frontierBase a) 1⟩ :
          NormalTotal d complexLens) = Q a

end Selected

def nativeWhitneySpliceTerminalExtensionTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p))),
    correctedSmoothSpliceProperty C v → correctedSpliceTerminalExtension C v

def nativeWhitneySpliceTerminalExtensionFromPairTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι) (μ : ℤ),
    0 < R → ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) → (∀ z, JFour.IsInteriorPoint (S z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (spherePairs S).Finite → (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    matchedCircleWithBothThickeningsForPairProperty S g R E i j →
    (μ = 1 ∨ μ = -1) →
    (∀ v w, positiveFrame (E i).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2 (E i).property v w = -μ) →
    (∀ v w, positiveFrame (E j).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2 (E j).property v w = μ) →
    ∃ (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D),
      (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) ∧
      (∀ side : Bool, signedSpliceBlendNonzero D.β side D.η
        (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)) ∧
      ∃ v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)),
        selectedOriginalSmoothSplice D v ∧ correctedSmoothSpliceProperty C v ∧
        correctedSpliceTerminalExtension C v

end Poincare4D.ActualNativeWhitneySpliceTerminalExtension
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalExtension.nativeWhitneySpliceTerminalExtensionTarget
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalExtension.nativeWhitneySpliceTerminalExtensionFromPairTarget
