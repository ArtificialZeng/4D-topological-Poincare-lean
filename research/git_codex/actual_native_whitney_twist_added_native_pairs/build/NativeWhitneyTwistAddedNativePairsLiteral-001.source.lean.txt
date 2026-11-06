import NativeWhitneyTwistAddedNativePairsTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistAddedNativePairs
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistSphereReadRetained (correctedAddedHitGeometry)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk lowerTwistActualDomain)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionSelfPairs (tangentTransport)

theorem nativeWhitneyTwistAddedNativePairsTarget_literal :
    nativeWhitneyTwistAddedNativePairsTarget ↔
      ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
        (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
        (E : ι ≃ expandedSphereHits S g R) (i j : ι)
        (D : ProtectedOriginalSignedBoundaryData S g R E i j)
        (Z : CorrectedOriginalWhitneyData D),
        ContMDiff SphereModel JFour ∞ S → correctedAddedHitGeometry Z →
        let d := lowerTwistActualDisk D.β Z.Ψ Z.δ Z.m
        (addedSource Z.m).Finite ∧
        ∃ s : addedSource Z.m → CellBoundary 3,
          (range (fun q : addedSource Z.m => (lowerTwistFitSource Z.δ q.val,s q))).Finite ∧
          Injective (fun q : addedSource Z.m => d (lowerTwistFitSource Z.δ q.val)) ∧
          ∀ q : addedSource Z.m,
            let x := lowerTwistFitSource Z.δ q.val
            x ∈ interior complexLens ∧ x ∈ lowerTwistActualDomain Z.δ ∧
            JFour.IsInteriorPoint (d x) ∧
            ∃ h : S (s q) = d x,
              (∀ y ∈ complexLens, d y = d x → y = x) ∧
              (∀ t, S t = d x → t = s q) ∧
              IsCompl (mfderiv IPlane JFour d x).range
                (((tangentTransport h).toContinuousLinearMap.comp
                  (mfderiv SphereModel JFour S (s q))).range) := Iff.rfl

end Poincare4D.ActualNativeWhitneyTwistAddedNativePairs
#print axioms Poincare4D.ActualNativeWhitneyTwistAddedNativePairs.nativeWhitneyTwistAddedNativePairsTarget_literal
