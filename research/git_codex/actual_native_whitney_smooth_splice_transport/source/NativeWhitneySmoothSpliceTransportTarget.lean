import NativeWhitneySignedSmoothSpliceFromPairTarget
import NativeWhitneyTwistCorrectPrescribedTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySmoothSpliceTransport
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualImmersionSelfPairs (doublePointImages)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier upperFrontier)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk lowerTwistActualSupport)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceBlendNonzero signedSpliceNative originalSpliceLeft originalSpliceMiddle
    originalSpliceRight originalSmoothSplice smoothSpliceFixedRegion originalFrontierSpliceHomotopy)

section Selected

variable {X ι : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
  {E : ι ≃ expandedSphereHits S g R} {i j : ι}
  {D : ProtectedOriginalSignedBoundaryData S g R E i j}

/-- The exact signed relative splice on the selected original disk. -/
def selectedOriginalSmoothSplice (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p))) : Prop :=
  (∀ t : unitInterval, v (lowerFrontier t) = originalSmoothSplice D false t.val ∧
    v (upperFrontier t) = originalSmoothSplice D true t.val) ∧
  (∀ side, ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
    (signedSpliceNative D.β side (originalSmoothSplice D side)) t) ∧
  Icc (47/96 : ℝ) (49/96) ⊆ smoothSpliceFixedRegion D.η ∧
  Continuous (fun q : unitInterval × Frontier =>
    (⟨D.β (frontierBase q.2),originalFrontierSpliceHomotopy D v q.1 q.2⟩ :
      TangentBundle JFour X)) ∧
  Continuous (fun q : unitInterval × Frontier =>
    (⟨frontierBase q.2,Submodule.Quotient.mk (originalFrontierSpliceHomotopy D v q.1 q.2)⟩ :
      NormalTotal D.β complexLens)) ∧
  (∀ s p, (Submodule.Quotient.mk (originalFrontierSpliceHomotopy D v s p) :
    DiskNormalQuotient D.β (frontierBase p)) ≠ 0) ∧
  (∀ p, originalFrontierSpliceHomotopy D v 0 p = D.lift p ∧
    originalFrontierSpliceHomotopy D v 1 p = v p) ∧
  ∀ (s t : unitInterval), t.val ∈ smoothSpliceFixedRegion D.η →
    originalFrontierSpliceHomotopy D v s (lowerFrontier t) = D.lift (lowerFrontier t) ∧
    originalFrontierSpliceHomotopy D v s (upperFrontier t) = D.lift (upperFrontier t)

abbrev correctedSpliceDisk (C : CorrectedOriginalWhitneyData D) : ℂ → X :=
  lowerTwistActualDisk D.β C.Ψ C.δ C.m

/-- The same vectors on the literal frontier, cast to the corrected fibers. -/
def correctedSpliceLift (C : CorrectedOriginalWhitneyData D)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)))
    (s : unitInterval) (p : Frontier) : TangentSpace JFour (correctedSpliceDisk C (frontierBase p)) :=
  tangentSpaceCast JFour (D.β (frontierBase p)) (correctedSpliceDisk C (frontierBase p))
    (originalFrontierSpliceHomotopy D v s p)

def correctedSmoothSpliceProperty (C : CorrectedOriginalWhitneyData D)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p))) : Prop :=
  let d := correctedSpliceDisk C
  let H := correctedSpliceLift C v
  (∀ p : Frontier, d (frontierBase p) = D.β (frontierBase p)) ∧
  Continuous (fun q : unitInterval × Frontier => (⟨d (frontierBase q.2),H q.1 q.2⟩ :
    TangentBundle JFour X)) ∧
  Continuous (fun q : unitInterval × Frontier =>
    (⟨frontierBase q.2,Submodule.Quotient.mk (H q.1 q.2)⟩ : NormalTotal d complexLens)) ∧
  (∀ s p, (Submodule.Quotient.mk (H s p) : DiskNormalQuotient d (frontierBase p)) ≠ 0) ∧
  (∀ p : Frontier, (⟨frontierBase p,Submodule.Quotient.mk (H 0 p)⟩ : NormalTotal d complexLens) =
    ⟨frontierBase p,C.extension (frontierBase p)⟩) ∧
  (∀ t : unitInterval, H 1 (lowerFrontier t) = originalSmoothSplice D false t.val ∧
    H 1 (upperFrontier t) = originalSmoothSplice D true t.val) ∧
  (∀ side : Bool, ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
    (signedSpliceNative d side (originalSmoothSplice D side)) t) ∧
  (∀ (s t : unitInterval), t.val ∈ smoothSpliceFixedRegion D.η →
    H s (lowerFrontier t) = H 0 (lowerFrontier t) ∧
    H s (upperFrontier t) = H 0 (upperFrontier t)) ∧
  (∀ (s : unitInterval) (p : Frontier), (frontierBase p).val ∈ lowerTwistActualSupport C.δ →
    H s p = H 0 p)

end Selected

def nativeWhitneySmoothSpliceTransportTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p))),
    selectedOriginalSmoothSplice D v → correctedSmoothSpliceProperty C v

def nativeWhitneySmoothSpliceTransportFromPairTarget : Prop :=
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
        selectedOriginalSmoothSplice D v ∧ correctedSmoothSpliceProperty C v

end Poincare4D.ActualNativeWhitneySmoothSpliceTransport
#print axioms Poincare4D.ActualNativeWhitneySmoothSpliceTransport.nativeWhitneySmoothSpliceTransportTarget
#print axioms Poincare4D.ActualNativeWhitneySmoothSpliceTransport.nativeWhitneySmoothSpliceTransportFromPairTarget
