import ActualCollarBridgeConsumers
import Mathlib.Topology.UrysohnsLemma

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualRelativeInteriorFilling
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual local compact inward push. The chart and original compact core
are raw geometry, not an inward deformation or successful replacement. -/
def localInwardPushTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (e : PartialDiffeomorph JFour JFour X (EuclideanHalfSpace 4) ∞)
    (f : ℂ→X) (K P : Set ℂ), Continuous f → IsCompact K → IsClosed P →
    MapsTo f K e.source → Disjoint K P →
    ∃ d : ℂ→X, RelativeReplacement f d Pᶜ ∧
      (∀ z∈K, JFour.IsInteriorPoint (d z)) ∧
      ∀ z, ¬JFour.IsInteriorPoint (d z) → d z=f z

/-- Exact ORIGINAL collar filling, without an all-interior image assumption. -/
def actualRelativeInteriorFillingTarget : Prop :=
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
        ∀ t (z : Lens), z.val∈N' → H (t,z)=F z

/-- Same prior smooth/rank-two bridge, now with NO interior-filling input. -/
def actualUnconditionalCollarImmersionTarget : Prop :=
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
    ∃ d : Plane→X, ContMDiff planeModel JFour ∞ d ∧
      (∀ z∈lens, Injective (mfderiv planeModel JFour d z)) ∧
      ∃ V : Set Plane, IsOpen V ∧ frontier lens⊆V ∧ V⊆N ∧
        (∀ z∈V, d z=C.map z) ∧
        (∀ t : unitInterval, d (WholeWhitneyCollar.diam t)=A.arcs.leftExtension t) ∧
        (∀ t : unitInterval, d (upper t)=A.arcs.rightExtension t) ∧
        ∃ H : C(unitInterval×Lens,X),
          (∀ z : Lens, H (0,z)=F z ∧ H (1,z)=d z.val) ∧
          ∀ t (z : Lens), z.val∈V → H (t,z)=F z

end Poincare4D.ActualRelativeInteriorFilling
