import ActualRelativeInteriorFilling

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualRelativeInteriorFilling
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem actualRelativeInteriorFillingConsumer :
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
    ∃ (F' : C(Lens,X)) (N' : Set Plane),
      IsOpen N' ∧ frontier lens⊆N' ∧ N'⊆N ∧
      (∀ z : Lens, z.val∈N' → F' z=C.map z.val) ∧
      (∀ z : Lens, JFour.IsInteriorPoint (F' z)) ∧
      ∃ H : C(unitInterval×Lens,X),
        (∀ z : Lens, H (0,z)=F z ∧ H (1,z)=F' z) ∧
        ∀ t (z : Lens), z.val∈N' → H (t,z)=F z := actualRelativeInteriorFillingTarget_holds

end Poincare4D.ActualRelativeInteriorFilling
