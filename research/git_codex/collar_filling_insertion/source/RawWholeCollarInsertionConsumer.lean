import WholeCollarInsertion

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.CollarFillingInsertion
open WholeWhitneyCollar CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
universe u


attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem actualWholeCollarInsertionConsumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (C : WholeCollar O T Q S a b A)
    (D : C(ClosedDisk,X)),
    (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) →
    ∃ E : Lens ≃ₜ ClosedDisk, BoundaryComparison E ∧ ∃ F : C(Lens,X),
      (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
      (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
      ∃ N : Set WholeWhitneyCollar.Plane, IsOpen N ∧ frontier lens⊆N ∧ N⊆C.neighborhood ∧
        ∀ z : Lens, z.val∈N → F z=C.map z.val := wholeCollarInsertionTarget_holds

end Poincare4D.CollarFillingInsertion
#print axioms Poincare4D.CollarFillingInsertion.actualWholeCollarInsertionConsumer
