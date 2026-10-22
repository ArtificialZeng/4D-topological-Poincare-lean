import OriginalPrescribedFramedCore
import BoundaryCleanWhitneyConsumers
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualPrescribedFramedNeighborhood
open ManifoldRelativeImmersion ActualImmersionNormalFrame
open WholeWhitneyCollar ActualCollarImmersionBridge ActualImmersionSelfPairs
open ActualWhitneyCircle ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open OriginalBoundaryCleanWhitneyFilling DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualImmersedNormalThickening

/-- Same original disk; BOTH actual smooth prescribed framing and core injection remain explicit conditions. -/
theorem rawOriginalPrescribedFramedConditionalConsumer :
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
            (∀ (V : Set ℂ) (hV : IsOpen V) (hSV : (planeCoordinates⁻¹'lens) ⊆ V)
              (v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (β z))
              (hv : ∀ i, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
                (fun z => (⟨β z,v i z⟩ : TangentBundle JFour X)) V)
              (hind : ∀ z ∈ planeCoordinates⁻¹'lens, LinearIndependent ℝ
                (fun i : Fin 2 => (Submodule.Quotient.mk (v i z) : DiskNormalQuotient β z)))
              (hinj : InjOn β (planeCoordinates⁻¹'lens)),
              (∃ Ω : Set ℂ,IsOpen Ω ∧ (planeCoordinates⁻¹'lens) ⊆ Ω ∧ Ω ⊆ V ∧
      (∀ z ∈ Ω, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z ∈ Ω, JFour.IsInteriorPoint (β z)) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ H : ℂ × ℂ → X,
        ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0 : ℂ) ρ) ∧
        (∀ z ∈ Ω, H (z,0) = β z) ∧
        (∀ z ∈ Ω, ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (β z),
          mfderiv (IPlane.prod IPlane) JFour H (z,0) = L.toContinuousLinearMap ∧
          (∀ a : ℂ, L (a,0) = mfderiv IPlane JFour β z a) ∧
          (∀ w : ℂ, L (0,w) = w.re • v 0 z + w.im • v 1 z)) ∧
        (∀ p ∈ Ω ×ˢ ball (0 : ℂ) ρ,
          Injective (mfderiv (IPlane.prod IPlane) JFour H p)) ∧
        IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0 : ℂ) ρ) ∧
        IsOpenEmbedding (fun p : Ω ×ˢ ball (0 : ℂ) ρ => H p.val))) ∧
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
  originalPrescribedFramedConditionalTarget_holds

end Poincare4D.ActualPrescribedFramedNeighborhood
#print axioms Poincare4D.ActualPrescribedFramedNeighborhood.rawOriginalPrescribedFramedConditionalConsumer
