import LocalInwardPush

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualRelativeInteriorFilling
open ManifoldRelativeImmersion

theorem localInwardPushConsumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (e : PartialDiffeomorph JFour JFour X (EuclideanHalfSpace 4) ∞)
    (f : ℂ→X) (K P : Set ℂ), Continuous f → IsCompact K → IsClosed P →
    MapsTo f K e.source → Disjoint K P →
    ∃ d : ℂ→X, RelativeReplacement f d Pᶜ ∧
      (∀ z∈K, JFour.IsInteriorPoint (d z)) ∧
      ∀ z, ¬JFour.IsInteriorPoint (d z) → d z=f z := localInwardPushTarget_holds

end Poincare4D.ActualRelativeInteriorFilling
