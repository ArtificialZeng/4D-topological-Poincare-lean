import OriginalLowerAdjunction
import PointwiseCrossing

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology Poincare4D.ActualTubeCorrection
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualMeridianLocalNormalForm
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualSupportedMeridianStraightening
open Poincare4D.ActualMarkedTubeRadiusTransport Poincare4D.ActualRegularCollarIsotopyExtension
open Poincare4D.RelativeMarkedTrace Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.ActualMarkedAnnularComparison Poincare4D.ActualAttachingHandleReparam
open Poincare4D.ActualMarkedAttachingHandleReparam DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSignedBeltDisk Poincare4D.ActualSignedReferencePairNextSpec
open Poincare4D.ActualSignedReferencePairRaw Poincare4D.ActualSignedReferenceCapProof
open Poincare4D.Geometric23Cancellation
open Poincare4D.ActualMarkedTubeGerm (normalBlock)
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


namespace Poincare4D.ActualLowerAdjunctionNext
open ActualReferenceRelativeAdjunction ActualSameFlowLowerAdjunctionSpec
open ActualPointwiseMarkedCrossing

/-- The actual source marking of the chosen index-two producer. This must be
retained from its construction; an arbitrary exported homeomorphism need not
have this formula or admit the required relative extension. -/
def ActualTwoFaceParameter
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ}
    {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (F : JointFamily U g f₀ f₁ u v N) (c₂ : ℝ)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (κ : ℝ)
    (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) κ × CellBoundary (5-2))) : Prop :=
  ∀ q : cutFreeFace F c₂ p₂,
    ((Θ₂ q).1 : E2) = κ • negTransport hk2 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val))) ∧
    ((Θ₂ q).2 : E3) = posTransport hk2 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₂.val)))

/-- Whole selected ORIGINAL two-handle, with its entire original lower
attaching face and the original outgoing marking. No lower ambient extension,
vertical/support square or actual cancellation is asserted by this package. -/
structure OriginalTwoHandleLowerData
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ}
    {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} {c₂ η₂ s : ℝ}
    (C₂ : CommonCrossing F c₂ η₂)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
    (Kb : CellBoundary 3 ≃ₜ CellBoundary 3)
    (Eb Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) where
  sourceEquiv : cellSpace F c₂ (.inl p₂) ≃ₜ StandardHandle 2 3
  first_coordinate : ∀ q,
    ((sourceEquiv q).1 : E2) =
      negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val)))
  source_formula : ∀ q,
    ∃ q₀ : StandardHandle 2 3,
      (q₀.1 : E2) = negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val))) ∧
      (q₀.2 : E3) = posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₂.val))) ∧
      sourceEquiv q = Eb q₀
  outgoing_formula : ∀ q : cutFreeFace F c₂ p₂,
    ((sourceEquiv q.val).1 : E2) =
      (Real.sqrt (3*C₂.scales.b/4))⁻¹ • ((Θ₂ q).1 : E2) ∧
    (sourceEquiv q.val).2 = cellBoundaryInclusion 3 (Kb (Θ₂ q).2)
  incoming_iff : ∀ q,
    onFace F c₂ (.inl p₂) q ↔ sourceEquiv q ∈ attachingRegion 2 3
  outgoing_iff : ∀ q,
    q ∈ cutFreeFace F c₂ p₂ ↔ ‖((sourceEquiv q).2 : E3)‖ = 1
  actualCellEquiv :
    (range (fun q : cellSpace F c₂ (.inl p₂) =>
      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) : Set (CappedCylinder (U:Set P))) ≃ₜ StandardPair.H2
  every_original_cell_point : ∀ q,
    (actualCellEquiv ⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val,⟨q,rfl⟩⟩).val =
      (ReferencePair.φ2 (Ec₂ (sourceEquiv q)) : StandardPair.Pt)
  whole_incoming_model_iff : ∀ q,
    onFace F c₂ (.inl p₂) q ↔
      (ReferencePair.φ2 (Ec₂ (sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base
  whole_incoming_model_image :
    (fun q : cellSpace F c₂ (.inl p₂) =>
      (ReferencePair.φ2 (Ec₂ (sourceEquiv q)) : StandardPair.Pt)) ''
      {q | onFace F c₂ (.inl p₂) q} = StandardPair.H2 ∩ slab StandardPair.Base
  whole_original_lower_square : ∀ (q : cellSpace F c₂ (.inl p₂))
      (hq : onFace F c₂ (.inl p₂) q),
    let aq : C₂.scales.cut.face := ⟨⟨.inl p₂,q⟩,hq⟩
    (H₂ (C₂.scales.cut.lowerCopy (C₂.scales.cut.attaching aq))).val =
      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val ∧
    (∃ hx : (H₂ (C₂.scales.cut.lowerCopy (C₂.scales.cut.attaching aq))).val ∈
        range (fun r : cellSpace F c₂ (.inl p₂) =>
          (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,r⟩)).val),
      (actualCellEquiv ⟨(H₂ (C₂.scales.cut.lowerCopy (C₂.scales.cut.attaching aq))).val,hx⟩).val =
        (ReferencePair.φ2 (Ec₂ (sourceEquiv q)) : StandardPair.Pt)) ∧
    (ReferencePair.φ2 (Ec₂ (sourceEquiv q)) : StandardPair.Pt).2 = 0

/-- UNPROVED helper. The source marking and existing whole source maps are
explicit intermediate data. The complete original target below must PRODUCE
this marking and derive these laws, never assume them as original inputs. -/
def sameOriginalTwoHandleLowerTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ}
    {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} {c₂ η₂ s : ℝ}
    (C₂ : CommonCrossing F c₂ η₂)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
    (Kb : CellBoundary 3 ≃ₜ CellBoundary 3)
    (Eb Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3),
    ActualTwoFaceParameter F c₂ p₂ hk2 (Real.sqrt (3*C₂.scales.b/4)) Θ₂ →
    (∀ p, (Eb p).1 = p.1) →
    (∀ p, ‖((Eb p).2 : E3)‖ = ‖(p.2 : E3)‖) →
    (∀ (n : ClosedCell 2) (y : CellBoundary 3),
      Eb (n,cellBoundaryInclusion 3 y) = (n,cellBoundaryInclusion 3 (Kb y))) →
    (∀ p, (Ec₂ p).1 = p.1) →
    Nonempty (OriginalTwoHandleLowerData C₂ H₂ p₂ hk2 Θ₂ Kb Eb Ec₂)

end Poincare4D.ActualLowerAdjunctionNext
