import ComputedCoefficientBoundaries

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval BigOperators
namespace Poincare4D.ActualSheetCoefficients
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle SignedWhitneyFillings
open SmoothSignedWhitneyBoundaries
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩


/-- Expanded SAME-sheet/same-arc boundary consumer, using computed coefficients. -/
theorem computedCoefficientBoundaryConsumer :
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] (f g : C(SphereTwo,X)),
    Injective f → Injective g →
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f → ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g →
    (∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f x)) →
    (∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 4) g x)) →
    (∀ a b (h : f a=g b), SphereMeetTransverseAt (𝓡∂ 4) f g a b h) →
    ∀ (hfinite : (range f ∩ range g).Finite) (W : SheetWhiskers f g),
    (let _ := hfinite.fintype
      ∑ x : ActualIntersection f g, Finsupp.single (actualIntersectionLabel W x) (actualSheetCoefficient f g x)=
        (0 : FundamentalGroup X W.base →₀ ℤ)) →
    ∃ mate : ActualIntersection f g ≃ ActualIntersection f g,
      Involutive mate ∧ (∀ x, mate x≠x) ∧
      (∀ x, actualIntersectionLabel W (mate x)=actualIntersectionLabel W x) ∧
      (∀ x, actualSheetCoefficient f g (mate x)= -actualSheetCoefficient f g x) ∧
      (∀ x, ∃! p : PositiveIndex (actualSheetCoefficient f g), x=p.val ∨ x=mate p.val) ∧
      ∃ (A : PositiveIndex (actualSheetCoefficient f g) → LiftedSmoothPair (𝓡∂ 4) f g)
        (D : PositiveIndex (actualSheetCoefficient f g) → C(ClosedDisk,X)),
        SignedFamilyGeometry f g mate (actualSheetCoefficient f g) (fun p => (A p).smooth.pair) D ∧
        Pairwise (fun p q => Disjoint (range (circleMap (A p).smooth.pair))
          (range (circleMap (A q).smooth.pair))) ∧
        (∀ p, CornerVelocitiesAt (𝓡∂ 4) (A p).smooth.leftExtension
          (A p).smooth.rightExtension p.val.val 0 ∧
          CornerVelocitiesAt (𝓡∂ 4) (A p).smooth.leftExtension
            (A p).smooth.rightExtension (mate p.val).val 1) := computedCoefficientBoundaryTarget_holds

end Poincare4D.ActualSheetCoefficients

#print axioms Poincare4D.ActualSheetCoefficients.computedCoefficientBoundaryConsumer
