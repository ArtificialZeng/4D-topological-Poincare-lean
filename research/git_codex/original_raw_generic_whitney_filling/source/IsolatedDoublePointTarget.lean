import OriginalNoTripleConsumers
import DoublePointConsumers
import FiniteMatchingRepresentatives

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.OriginalRawGenericWhitneyFilling
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualWhitneyCircle ActualFiniteTripleExclusion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualDoublePointNormalForm

/-- Actual finite representatives, ambient simultaneous normal forms and
isolating neighbourhoods for this SAME map. The last field excludes every
hidden third sheet on the ENTIRE compact source, beyond the two formulas. -/
structure IsolatedDoublePointPacket {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (S : Set ℂ) where
  mate : selfPairs d S→selfPairs d S
  mate_involutive : Involutive mate
  mate_ne : ∀ p, mate p≠p
  mate_swap : ∀ p, (mate p).val=Prod.swap p.val
  representatives : Set (selfPairs d S)
  representatives_finite : representatives.Finite
  representative_orbits : ∀ p,
    (p∈representatives ∨ mate p∈representatives) ∧ ¬(p∈representatives ∧ mate p∈representatives)
  matching_bijective : Bijective (SimultaneousSphereArcs.matchingEndpoints mate representatives)
  image_injective : Injective (fun i : representatives=>d i.val.val.1)
  image_range : range (fun i : representatives=>d i.val.val.1)=doublePointImages d S
  normal_form : ∀ i : representatives,
    DoublePointNormalForm d d i.val.val.1 i.val.val.2 (d i.val.val.1)
  target : representatives→Set X
  target_open : ∀ i, IsOpen (target i)
  target_center : ∀ i, d i.val.val.1∈target i
  target_chart : ∀ i, target i⊆(normal_form i).chart.source
  target_pairwise : Pairwise (fun i j=>Disjoint (target i) (target j))
  target_isolates : ∀ i, target i∩doublePointImages d S={d i.val.val.1}
  source_left : representatives→Set ℂ
  source_right : representatives→Set ℂ
  source_left_open : ∀ i, IsOpen (source_left i)
  source_right_open : ∀ i, IsOpen (source_right i)
  source_left_center : ∀ i, i.val.val.1∈source_left i
  source_right_center : ∀ i, i.val.val.2∈source_right i
  source_disjoint : ∀ i, Disjoint (source_left i) (source_right i)
  source_left_target : ∀ i, MapsTo d (source_left i) (target i)
  source_right_target : ∀ i, MapsTo d (source_right i) (target i)
  source_left_domain : ∀ i z, z∈source_left i →
    z-i.val.val.1∈ball (0 : ℂ) (normal_form i).radius
  source_right_domain : ∀ i z, z∈source_right i →
    z-i.val.val.2∈ball (0 : ℂ) (normal_form i).radius
  source_left_axis : ∀ i z, z∈source_left i →
    (normal_form i).chart (d z)=(z-i.val.val.1,0)
  source_right_axis : ∀ i z, z∈source_right i →
    (normal_form i).chart (d z)=(0,z-i.val.val.2)
  no_hidden_sheet : ∀ i z, z∈S →
    (d z∈target i ↔ z∈source_left i ∨ z∈source_right i)

/-- Full ORIGINAL A/D-only target, with actual finite isolated two-branch charts. -/
def originalRawIsolatedWhitneyFillingTarget : Prop :=
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (D : C(ClosedDisk,X)),
    (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) →
    ∃ (C : WholeCollar O T Q S a b A) (E : Lens≃ₜClosedDisk),
      BoundaryComparison E ∧ ∃ F : C(Lens,X),
        (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
        (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
        ∃ N : Set Plane, IsOpen N ∧ frontier lens⊆N ∧ N⊆C.neighborhood ∧
          (∀ z : Lens, z.val∈N → F z=C.map z.val) ∧
          ∃ β : ℂ→X, ContMDiff IPlane JFour ∞ β ∧
            (∀ z∈planeCoordinates⁻¹'lens, Injective (mfderiv IPlane JFour β z)) ∧
            (∀ z∈planeCoordinates⁻¹'lens, JFour.IsInteriorPoint (β z)) ∧
            NativeSelfTransverse β (planeCoordinates⁻¹'lens) ∧
            selfTriples β (planeCoordinates⁻¹'lens)=∅ ∧
            (∀ x∈planeCoordinates⁻¹'lens, ∀ y∈planeCoordinates⁻¹'lens,
              ∀ z∈planeCoordinates⁻¹'lens, β x=β y → β x=β z → x=y ∨ x=z ∨ y=z) ∧
            (selfPairs β (planeCoordinates⁻¹'lens)).Finite ∧
            ActualPairInvolution β (planeCoordinates⁻¹'lens) ∧
            (doublePointImages β (planeCoordinates⁻¹'lens)).Finite ∧
            Nonempty (IsolatedDoublePointPacket β (planeCoordinates⁻¹'lens)) ∧
            ∃ K : Set Plane, IsCompact K ∧ frontier lens⊆interior K ∧
              K⊆N∩C.neighborhood ∧ IsClosedEmbedding (fun z : K=>C.map z.val) ∧
              (∀ z∈K, β (planeCoordinates.symm z)=C.map z) ∧
              (∀ t : unitInterval,
                β (planeCoordinates.symm (WholeWhitneyCollar.diam t))=A.arcs.leftExtension t) ∧
              (∀ t : unitInterval,
                β (planeCoordinates.symm (upper t))=A.arcs.rightExtension t) ∧
              ∃ H : C(unitInterval×Lens,X),
                (∀ z : Lens, H (0,z)=F z ∧ H (1,z)=β (planeCoordinates.symm z.val)) ∧
                ∀ t (z : Lens), z.val∈interior K → H (t,z)=F z

end Poincare4D.OriginalRawGenericWhitneyFilling
