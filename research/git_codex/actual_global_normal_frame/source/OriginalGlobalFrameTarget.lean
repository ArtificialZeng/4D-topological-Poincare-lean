import GlobalNormalFrameTarget
import BoundaryCleanWhitneyConsumers
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualGlobalNormalFrame
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualQuotientSectionLifting
open WholeWhitneyCollar ActualCollarImmersionBridge ActualImmersionSelfPairs
open ActualWhitneyCircle ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open OriginalBoundaryCleanWhitneyFilling DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Original A/D-only boundary-clean immersed filling with an actual global
free normal frame. No contractibility, bundle or prescribed frame input. -/
def originalGlobalNormalFrameTarget : Prop :=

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

            ContractibleSpace (planeCoordinates⁻¹'lens) ∧
            ∃ B : ActualNormalBundle β (planeCoordinates⁻¹'lens),
              ∃ e : Trivialization ℂ (π ℂ (NormalFiber β (planeCoordinates⁻¹'lens))),
                e.baseSet=univ ∧ e.IsLinear ℝ ∧
                ∃ b : ∀ z : (planeCoordinates⁻¹'lens), Module.Basis (Fin 2) ℝ (DiskNormalQuotient β z),
                  (∀ z i, e ⟨z,b z i⟩=(z,Complex.basisOneI i)) ∧
                  (∀ i, Continuous (fun z : (planeCoordinates⁻¹'lens)=>
                    (⟨z,b z i⟩ : NormalTotal β (planeCoordinates⁻¹'lens)))) ∧
                  (∀ hβ : ContMDiff IPlane JFour ∞ β, ∀ i,
                    QuotientSectionContinuousInCharts β hβ (planeCoordinates⁻¹'lens) (fun z=>b z i)) ∧
                  ∃ v : Fin 2→∀ z : (planeCoordinates⁻¹'lens), TangentSpace JFour (β z),
                    (∀ i, Continuous (fun z : (planeCoordinates⁻¹'lens)=>
                      (⟨z,v i z⟩ : ActualQuotientSectionLifting.NativePullback β (planeCoordinates⁻¹'lens)))) ∧
                    (∀ (z : (planeCoordinates⁻¹'lens)) (i : Fin 2),
                      (Submodule.Quotient.mk (v i z) : DiskNormalQuotient β z)=b z i) ∧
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


end Poincare4D.ActualGlobalNormalFrame
