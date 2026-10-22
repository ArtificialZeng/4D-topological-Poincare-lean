import IsolatedOriginalConsumers

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.OriginalBoundaryCleanWhitneyFilling
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualWhitneyCircle ActualFiniteTripleExclusion
open OriginalRawGenericWhitneyFilling CollarFillingInsertion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The actual two globally polynomial source edges, transported by the real CLE. -/
def boundaryCurves (i : Fin 2) (t : ℝ) : ℂ :=
  planeCoordinates.symm (if i=0 then WholeWhitneyCollar.diam t else upper t)

/-- CP1: actual original raw filling with all avoidance-input geometry derived. -/
def originalBoundaryPreparedTarget : Prop :=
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
            ∃ K : Set Plane, IsCompact K ∧ frontier lens⊆interior K ∧
              K⊆N∩C.neighborhood ∧ IsClosedEmbedding (fun z : K=>C.map z.val) ∧
              (IsCompact (planeCoordinates⁻¹'lens) ∧
                IsOpen ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K)) ∧
                ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K))⊆planeCoordinates⁻¹'lens ∧
                InjOn β ((planeCoordinates⁻¹'lens) \ ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K))) ∧
                (∀ i, ContDiff ℝ ∞ (boundaryCurves i)) ∧
                (∀ i, MapsTo (boundaryCurves i) (Icc (0:ℝ) 1)
                  ((planeCoordinates⁻¹'lens) \ ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K)))) ∧
                (∀ z∈planeCoordinates⁻¹'frontier lens, ∃ i : Fin 2, ∃ t∈Icc (0:ℝ) 1,
                  z=boundaryCurves i t)) ∧
              (∀ z∈K, β (planeCoordinates.symm z)=C.map z) ∧
              (∀ t : unitInterval,
                β (planeCoordinates.symm (WholeWhitneyCollar.diam t))=A.arcs.leftExtension t) ∧
              (∀ t : unitInterval,
                β (planeCoordinates.symm (upper t))=A.arcs.rightExtension t) ∧
              ∃ H : C(unitInterval×Lens,X),
                (∀ z : Lens, H (0,z)=F z ∧ H (1,z)=β (planeCoordinates.symm z.val)) ∧
                ∀ t (z : Lens), z.val∈interior K → H (t,z)=F z


/-- CP2: actual original raw boundary-clean filling, before rebuilding isolated data. -/
def originalBoundaryCleanNoPacketTarget : Prop :=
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


/-- CP3: full original raw boundary-clean filling with actual interior pair sources. -/
def originalBoundaryCleanWhitneyFillingTarget : Prop :=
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


end Poincare4D.OriginalBoundaryCleanWhitneyFilling
