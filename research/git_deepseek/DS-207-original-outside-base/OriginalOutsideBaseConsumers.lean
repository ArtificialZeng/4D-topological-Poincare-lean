import OriginalOutsideBase
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalOutsideBase
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient

theorem actualOutsideBaseTarget_expanded :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (n : ℕ) (κ : P.representatives ≃ Fin n)
    (a : ℝ) (ha : CutRadius G a)
    (h : S ≃ₜ ↥(Metric.closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n))),
    (∀ (i : P.representatives) (side : Bool) (u : ℂ) (hu : ‖u‖ ≤ a),
      (h ⟨center (i,side)+u, interior_subset (source_interior_radius G ha (i,side)
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu))⟩).val =
        FiniteKinkPorts.center (κ i,side) + (GlobalSelfPlumbing.portRadius / a) • star u) →
    (∀ (z : S) (i : P.representatives) (side : Bool),
      dist (h z).val (FiniteKinkPorts.center (κ i,side)) < GlobalSelfPlumbing.portRadius ↔
        dist z.val (center (i,side)) < a) ∧
    ∃ O : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n,
      ∀ z : OutsideBase G a, (O z).val = (h z.val).val := by
  exact actualOutsideBaseTarget_holds

#print axioms actualOutsideBaseTarget_expanded
end Poincare4D.ActualOriginalOutsideBase
