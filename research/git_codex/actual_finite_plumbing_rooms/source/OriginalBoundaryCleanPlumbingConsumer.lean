import FinitePlumbingRoomsConsumer
import OriginalBoundaryCleanPlumbingTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualFinitePlumbingRooms
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualWhitneyCircle ActualFiniteTripleExclusion
open OriginalRawGenericWhitneyFilling OriginalBoundaryCleanWhitneyFilling CollarFillingInsertion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Original A/D-only producer: P is DERIVED internally and the same actual
boundary-clean disk retains every prior boundary/collar/comparison/homotopy law. -/
theorem originalBoundaryCleanPlumbingTarget_holds : originalBoundaryCleanPlumbingTarget := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,hboundary,hsource,P,hrepint,
    K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩ :=
    originalBoundaryCleanWhitneyFinal X r s O T Q S a b A D hD
  have hrooms := finitePlumbingRooms_of_packet hβ P
  exact ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,hboundary,hsource,P,hrepint,hrooms,
    K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩

/-- The complete expanded ORIGINAL A/D raw consumer, without a supplied β, P,
chart, no-hidden-sheet success certificate or room as a new premise. -/
theorem exact_original_boundary_clean_consumer :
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
            (∀ z∈planeCoordinates⁻¹'frontier lens, ∀ y∈planeCoordinates⁻¹'lens,
              β z=β y → z=y) ∧
            (selfPairs β (planeCoordinates⁻¹'lens)⊆
              (planeCoordinates⁻¹'interior lens) ×ˢ (planeCoordinates⁻¹'interior lens)) ∧
            ∃ P : IsolatedDoublePointPacket β (planeCoordinates⁻¹'lens),
              (∀ i : P.representatives,
                i.val.val.1∈interior (planeCoordinates⁻¹'lens) ∧
                i.val.val.2∈interior (planeCoordinates⁻¹'lens)) ∧
            Nonempty (FinitePlumbingRooms P) ∧
            ∃ K : Set Plane, IsCompact K ∧ frontier lens⊆interior K ∧
              K⊆N∩C.neighborhood ∧ IsClosedEmbedding (fun z : K=>C.map z.val) ∧
              (∀ z∈K, β (planeCoordinates.symm z)=C.map z) ∧
              (∀ t : unitInterval,
                β (planeCoordinates.symm (WholeWhitneyCollar.diam t))=A.arcs.leftExtension t) ∧
              (∀ t : unitInterval,
                β (planeCoordinates.symm (upper t))=A.arcs.rightExtension t) ∧
              ∃ H : C(unitInterval×Lens,X),
                (∀ z : Lens, H (0,z)=F z ∧ H (1,z)=β (planeCoordinates.symm z.val)) ∧
                ∀ t (z : Lens), z.val∈interior K → H (t,z)=F z :=
  originalBoundaryCleanPlumbingTarget_holds

end Poincare4D.ActualFinitePlumbingRooms
