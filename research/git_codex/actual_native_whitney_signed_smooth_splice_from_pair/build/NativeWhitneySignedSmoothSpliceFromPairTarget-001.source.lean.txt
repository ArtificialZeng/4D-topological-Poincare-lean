import NativeWhitneySignedSpliceBlendsRetainedTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySignedSmoothSpliceFromPair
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
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceBlendNonzero signedSpliceNative originalSpliceLeft originalSpliceMiddle
    originalSpliceRight originalSmoothSplice smoothSpliceFixedRegion originalFrontierSpliceHomotopy)

/-- The original matched pair yields its same protected signed disk with all
four endpoint germs and a smooth lift along each literal edge. The homotopy
starts at that disk's original signed lift and is nonzero in its own normal
quotient throughout, with the same prescribed regions fixed. -/
def nativeWhitneySignedSmoothSpliceFromPairTarget : Prop :=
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
    ∃ D : ProtectedOriginalSignedBoundaryData S g R E i j,
      (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) ∧
      (∀ side : Bool, signedSpliceBlendNonzero D.β side D.η
        (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)) ∧
      ∃ v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)),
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

end Poincare4D.ActualNativeWhitneySignedSmoothSpliceFromPair
#print axioms Poincare4D.ActualNativeWhitneySignedSmoothSpliceFromPair.nativeWhitneySignedSmoothSpliceFromPairTarget
