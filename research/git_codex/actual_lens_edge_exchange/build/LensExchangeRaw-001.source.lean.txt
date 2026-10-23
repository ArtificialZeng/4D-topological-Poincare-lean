import LensExchangeConsumer

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualLensEdgeExchange
open WholeWhitneyCollar DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

/-- Fully expanded raw geometric target. -/
theorem actual_lens_edge_exchange :
  ContDiff ℝ ∞ sigma ∧ Involutive sigma ∧
  (∃ e : Plane ≃ₘ[ℝ] Plane, (e : Plane → Plane) = sigma ∧
    (e.symm : Plane → Plane) = sigma) ∧
  (∀ t : ℝ, sigma (diam t) = upper t ∧ sigma (upper t) = diam t) ∧
  sigma (diam 0) = diam 0 ∧ sigma (diam 1) = diam 1 ∧
  sigma '' lens = lens ∧ sigma '' interior lens = interior lens ∧
  sigma '' frontier lens = frontier lens ∧
  sigma ⁻¹' lens = lens ∧ sigma ⁻¹' interior lens = interior lens ∧
  sigma ⁻¹' frontier lens = frontier lens ∧
  ∀ (X : Type) (β : Plane → X),
    (β ∘ sigma) '' lens = β '' lens ∧
    (β ∘ sigma) '' interior lens = β '' interior lens ∧
    (β ∘ sigma) '' frontier lens = β '' frontier lens := lensEdgeExchangeTarget_holds

/-- Fully expanded actual original WholeCollar consumer. -/
theorem actual_whole_collar_edge_exchange :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (A : TubeArcData O T Q S a b)
    (C : WholeCollar O T Q S a b A),
    IsOpen (sigma ⁻¹' C.neighborhood) ∧
    frontier lens ⊆ sigma ⁻¹' C.neighborhood ∧
    ContMDiffOn planeModel (𝓡∂ 4) ∞ (C.map ∘ sigma) (sigma ⁻¹' C.neighborhood) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (C.map ∘ sigma) (diam t) = A.arcs.rightExtension t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (C.map ∘ sigma) (upper t) = A.arcs.leftExtension t) ∧
    (C.map ∘ sigma) '' lens = C.map '' lens ∧
    (C.map ∘ sigma) '' interior lens = C.map '' interior lens ∧
    (C.map ∘ sigma) '' frontier lens = C.map '' frontier lens := actualWholeCollarEdgeExchangeTarget_holds

#print axioms Poincare4D.ActualLensEdgeExchange.actual_lens_edge_exchange
#print axioms Poincare4D.ActualLensEdgeExchange.actual_whole_collar_edge_exchange
end Poincare4D.ActualLensEdgeExchange
