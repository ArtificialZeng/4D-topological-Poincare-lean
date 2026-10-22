import RawOriginalNoTripleConsumer
import ImmersionFrameConsumers

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualImmersionNormalFrame
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualWhitneyCircle ActualFiniteTripleExclusion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open OriginalRawGenericWhitneyFilling ActualDoublePointNormalForm

/-- Full original tube-arc/filling consumer: the existing no-triple Whitney producer's
SAME disk, collar, protected boundary and homotopy, with an actual finite local normal
atlas and actual normal-form double points. No framing success is a raw input. -/
theorem original_whitney_filling_with_local_normal_atlas :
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
            Nonempty (CompactImmersionNormalAtlas β (planeCoordinates⁻¹'lens)) ∧
            (∀ p∈selfPairs β (planeCoordinates⁻¹'lens),
              Nonempty (DoublePointNormalForm β β p.1 p.2 (β p.1))) ∧
            ∃ K : Set Plane, IsCompact K ∧ frontier lens⊆interior K ∧
              K⊆N∩C.neighborhood ∧ IsClosedEmbedding (fun z : K=>C.map z.val) ∧
              (∀ z∈K, β (planeCoordinates.symm z)=C.map z) ∧
              (∀ t : unitInterval,
                β (planeCoordinates.symm (WholeWhitneyCollar.diam t))=A.arcs.leftExtension t) ∧
              (∀ t : unitInterval,
                β (planeCoordinates.symm (upper t))=A.arcs.rightExtension t) ∧
              ∃ H : C(unitInterval×Lens,X),
                (∀ z : Lens, H (0,z)=F z ∧ H (1,z)=β (planeCoordinates.symm z.val)) ∧
                ∀ t (z : Lens), z.val∈interior K → H (t,z)=F z  := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨C,E,hE,F,hFl,hFr,N,hNo,hfront,hNC,hFN,β,hβ,hi,hint,ht,htrip,hno3,hfin,hiv,himg,hrest⟩ :=
    originalRawNoTripleConsumer X r s O T Q S a b A D hD
  have hcompact : IsCompact (planeCoordinates⁻¹'lens) :=
    planeCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_lens
  exact ⟨C,E,hE,F,hFl,hFr,N,hNo,hfront,hNC,hFN,β,hβ,hi,hint,ht,htrip,hno3,hfin,hiv,himg,
    compact_immersion_normal_atlas β hβ _ hcompact hi hint,
    normal_form_of_actual_self_pair β hβ _ hint ht,hrest⟩

#print axioms original_whitney_filling_with_local_normal_atlas

end Poincare4D.ActualImmersionNormalFrame
