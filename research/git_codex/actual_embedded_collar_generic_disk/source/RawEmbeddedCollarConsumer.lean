import ActualEmbeddedCollar

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualEmbeddedCollarGenericDisk
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteSelfTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem embeddedCollarConsumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (C : WholeCollar O T Q S a b A)
    (N : Set Plane), IsOpen N → frontier lens⊆N →
    InjOn C.map (frontier lens) ∧
    ∃ (V K : Set Plane), IsOpen V ∧ frontier lens⊆V ∧ V⊆interior K ∧
      IsCompact K ∧ K⊆N∩C.neighborhood ∧ ContinuousOn C.map K ∧ InjOn C.map K ∧
      IsClosedEmbedding (fun z : K=>C.map z.val) ∧
      IsEmbedding (fun z : V=>C.map z.val) ∧
      ∀ z∈K, JFour.IsInteriorPoint (C.map z) := embeddedCollarTarget_holds

end Poincare4D.ActualEmbeddedCollarGenericDisk
