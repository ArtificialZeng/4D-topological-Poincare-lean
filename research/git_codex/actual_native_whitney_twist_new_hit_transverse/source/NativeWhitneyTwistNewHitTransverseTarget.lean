import NativeWhitneyTwistCorrectPrescribedTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistNewHitTransverse
open ActualBoundaryTwistStrip (Plane)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource lowerTwistFitAffine)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk lowerTwistActualDomain)
open ActualIntegerFrequencyTwistPatch (addedSource multiPatch)
open ActualWholeWhitneyBoundarySection (complexLens)

/-- Projection in the literal corrected chart normal to its original sphere plane. -/
def correctedChartSheetNormal : LowerTwistSource →L[ℝ] Plane :=
  ContinuousLinearMap.snd ℝ Plane Plane

/-- The finite newly added points, with literal original sphere and fitted-disk
source labels. The chart-sheet read is from the original choice of this same
chart, which the earlier corrected record did not retain. -/
def nativeWhitneyTwistNewHitTransverseTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (Z : CorrectedOriginalWhitneyData D),
    ContMDiff SphereModel JFour ∞ S →
    (∀ s, Injective (mfderiv SphereModel JFour S s)) →
    (∀ z ∈ Z.Ψ.source, Z.Ψ z ∈ range S ↔ z.2.1 = 0 ∧ z.2.2 = 0) →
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
        IsCompl A.range B.range

end Poincare4D.ActualNativeWhitneyTwistNewHitTransverse
#print axioms Poincare4D.ActualNativeWhitneyTwistNewHitTransverse.nativeWhitneyTwistNewHitTransverseTarget
