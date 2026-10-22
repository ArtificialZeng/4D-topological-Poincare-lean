import RelativeInteriorConsumers
import OriginalCollarInteriority
import LensFillingTransfer
import FiniteSelfTransversalityFinal
import ActualSelfPairsFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualEmbeddedCollarGenericDisk
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteSelfTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- SAME compact Lens source in genuine real continuous-linear coordinates. -/
def smallSource : Set ℂ := planeCoordinates⁻¹'lens

/-- No successful embedding or protected injectivity is an input. -/
def embeddedCollarTarget : Prop :=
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
      ∀ z∈K, JFour.IsInteriorPoint (C.map z)

/-- Strengthened genuine analytic consumer retaining interiority on SMALL.
No all-interior F hypothesis is present. -/
def interiorImmersionTarget : Prop :=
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
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈smallSource, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z∈smallSource, JFour.IsInteriorPoint (d z)) ∧
      ∃ V : Set Plane, IsOpen V ∧ frontier lens⊆V ∧ V⊆N ∧
        (∀ z∈V, d (planeCoordinates.symm z)=C.map z) ∧
        ∃ H : C(unitInterval×Lens,X),
          (∀ z : Lens, H (0,z)=F z ∧ H (1,z)=d (planeCoordinates.symm z.val)) ∧
          ∀ t (z : Lens), z.val∈V → H (t,z)=F z

/-- Exact ORIGINAL-input generic filling in SAME X with native tangent data.
The embedded compact protected collar and its injectivity are OUTPUTS. -/
def actualGenericDiskTarget : Prop :=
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
    ∃ β : ℂ→X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈smallSource, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈smallSource, JFour.IsInteriorPoint (β z)) ∧
      NativeSelfTransverse β smallSource ∧ (selfPairs β smallSource).Finite ∧
      ActualPairInvolution β smallSource ∧ (doublePointImages β smallSource).Finite ∧
      ∃ K : Set Plane, IsCompact K ∧ frontier lens⊆interior K ∧
        K⊆N∩C.neighborhood ∧ IsClosedEmbedding (fun z : K=>C.map z.val) ∧
        (∀ z∈K, β (planeCoordinates.symm z)=C.map z) ∧
        (∀ t : unitInterval, β (planeCoordinates.symm (WholeWhitneyCollar.diam t))=
          A.arcs.leftExtension t) ∧
        (∀ t : unitInterval, β (planeCoordinates.symm (upper t))=A.arcs.rightExtension t) ∧
        ∃ H : C(unitInterval×Lens,X),
          (∀ z : Lens, H (0,z)=F z ∧ H (1,z)=β (planeCoordinates.symm z.val)) ∧
          ∀ t (z : Lens), z.val∈interior K → H (t,z)=F z

end Poincare4D.ActualEmbeddedCollarGenericDisk
