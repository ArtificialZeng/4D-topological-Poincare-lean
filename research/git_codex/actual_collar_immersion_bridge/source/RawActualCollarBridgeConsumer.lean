import ActualCollarBridge

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualCollarImmersionBridge
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


theorem actualCollarImmersionBridgeConsumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (C : WholeCollar O T Q S a b A)
    (F : C(Lens,X)) (N : Set Plane),
    IsOpen N → frontier lens⊆N → N⊆C.neighborhood →
    (∀ z : Lens, z.val∈N → F z=C.map z.val) →
    (∀ z : Lens, JFour.IsInteriorPoint (F z)) →
    ∃ d : Plane→X, ContMDiff planeModel JFour ∞ d ∧
      (∀ z∈lens, Injective (mfderiv planeModel JFour d z)) ∧
      ∃ V : Set Plane, IsOpen V ∧ frontier lens⊆V ∧ V⊆N ∧
        (∀ z∈V, d z=C.map z) ∧
        (∀ t : unitInterval, d (WholeWhitneyCollar.diam t)=A.arcs.leftExtension t) ∧
        (∀ t : unitInterval, d (upper t)=A.arcs.rightExtension t) ∧
        ∃ H : C(unitInterval×Lens,X),
          (∀ z : Lens, H (0,z)=F z ∧ H (1,z)=d z.val) ∧
          ∀ t (z : Lens), z.val∈V → H (t,z)=F z := actualCollarImmersionBridgeTarget_holds

end Poincare4D.ActualCollarImmersionBridge
#print axioms Poincare4D.ActualCollarImmersionBridge.actualCollarImmersionBridgeConsumer
