import BoundaryCoordinateTwist

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWindingTwistAdditivity
open ActualIntegerFramingObstruction ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle

/-- Fully expanded original loop consumer, with the existing winding. -/
theorem raw_windingProduct_consumer :
  (∀ c₁ c₂ : C(Circle,Punctured),
    integerWinding (loopProduct c₁ c₂)=integerWinding c₁+integerWinding c₂) ∧
  (∀ (c : C(Circle,Punctured)) (n : ℤ),
    integerWinding (loopProduct c (standardTwist n))=integerWinding c+n) :=
  windingProductTarget_holds

/-- Fully expanded SAME original prescribed-section coordinate-twist consumer. -/
theorem raw_original_boundaryCoordinateTwist_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) (E : S ≃ₜ ClosedDisk)
    (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (sigma : ActualBoundarySection d S E) (n : ℤ),
    ∃ D : ActualIntegerFramingData d hd S E sigma,
      ∃ sigmaN : ActualBoundarySection d S E,
        (∀ u, sigmaN.value u=twistedBoundaryValue D n u) ∧
        (∀ u, (D.diskCoordinates ⟨boundaryBase E u,sigmaN.value u⟩).2=
          (D.loop u).val*(u : ℂ)^n) ∧
        integerWinding (loopProduct D.loop (standardTwist n))=integerWinding D.loop+n ∧
        (HasNonzeroExtension sigmaN ↔ integerWinding D.loop+n=0) := actualBoundaryCoordinateTwistTarget_holds

end Poincare4D.ActualWindingTwistAdditivity
#print axioms Poincare4D.ActualWindingTwistAdditivity.raw_windingProduct_consumer
#print axioms Poincare4D.ActualWindingTwistAdditivity.raw_original_boundaryCoordinateTwist_consumer
