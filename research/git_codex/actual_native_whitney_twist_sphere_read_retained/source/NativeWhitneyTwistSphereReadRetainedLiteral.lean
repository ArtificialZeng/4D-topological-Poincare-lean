import NativeWhitneyTwistSphereReadRetainedTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistSphereReadRetained
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualImmersionSelfPairs (doublePointImages)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualNativeWhitneyLowerTwistChart (LowerTwistModel)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource lowerTwistFitAffine)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk lowerTwistActualDomain)
open ActualIntegerFrequencyTwistPatch (addedSource multiPatch)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyTwistNewHitTransverse (correctedChartSheetNormal)

theorem nativeWhitneyTwistSphereReadRetainedTarget_literal :
    nativeWhitneyTwistSphereReadRetainedTarget ↔
      ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
        (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
        (E : ι ≃ expandedSphereHits S g R) (i j : ι)
        (D : ProtectedOriginalSignedBoundaryData S g R E i j),
        ∃ Z : CorrectedOriginalWhitneyData D, ∀ x ∈ Z.Ψ.source, Z.Ψ x ∈ range S ↔ x.2.1 = 0 ∧ x.2.2 = 0 := Iff.rfl

theorem nativeWhitneyTwistSphereReadRetainedFromPairTarget_literal :
    nativeWhitneyTwistSphereReadRetainedFromPairTarget ↔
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
          ∃ Z : CorrectedOriginalWhitneyData D, (∀ x ∈ Z.Ψ.source, Z.Ψ x ∈ range S ↔ x.2.1 = 0 ∧ x.2.2 = 0) ∧
          (
            let d := lowerTwistActualDisk D.β Z.Ψ Z.δ Z.m
            (InjOn (fun q => d (lowerTwistFitSource Z.δ q)) (addedSource Z.m)) ∧
            ∀ q ∈ addedSource Z.m,
              let x := lowerTwistFitSource Z.δ q
              let A := mfderiv IPlane LowerTwistModel (Z.Ψ.symm ∘ d) x
              x ∈ interior complexLens ∧ x ∈ lowerTwistActualDomain Z.δ ∧
              d x ∈ Z.Ψ.target ∧ Z.Ψ.symm (d x) = lowerTwistFitAffine Z.δ (multiPatch Z.m q) ∧
              ∃ s : CellBoundary 3, S s = d x ∧ (∀ t, S t = d x → t = s) ∧
                let B := mfderiv SphereModel LowerTwistModel (Z.Ψ.symm ∘ S) s
                B.range = correctedChartSheetNormal.ker ∧
                Bijective (correctedChartSheetNormal.comp A) ∧
                IsCompl A.range B.range) := Iff.rfl

end Poincare4D.ActualNativeWhitneyTwistSphereReadRetained
#print axioms Poincare4D.ActualNativeWhitneyTwistSphereReadRetained.nativeWhitneyTwistSphereReadRetainedTarget_literal
#print axioms Poincare4D.ActualNativeWhitneyTwistSphereReadRetained.nativeWhitneyTwistSphereReadRetainedFromPairTarget_literal
