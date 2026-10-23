import OriginalFiveDPullback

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


namespace Poincare4D.ActualSameFlowLowerAdjunctionSpec
open ActualReferenceRelativeAdjunction ActualSameFlowFiveDPullback ActualRelativeFaceFootprint

/-- Output on the literal original lower adjunction and all original C3 cells.
This is not a global equivalence from an arbitrary lower sublevel to a model slab. -/
structure SameLowerAdjunctionFootprint
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ}
    {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} {c₂ c₃ η₂ η₃ s lo hi : ℝ}
    {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {R3 : RegularBand U g lo hi}
    {B3 : SmoothTransportFamily U g hg lo hi R3}
    (C₂ : CommonCrossing F c₂ η₂) (C₃ : CommonCrossing F c₃ η₃)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃)
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2))
    (Hc : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P))
    (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) (negative : Bool)
    {a₂ : C(ReferenceOutgoingFace, CappedCylinder (U:Set P))}
    {a₃ : C(ReferenceIncomingFace, CappedCylinder (U:Set P))}
    {Q : (range a₂ ∪ range a₃ : Set (CappedCylinder (U:Set P))) ≃ₜ referenceMarkedFaces}
    {Nb : LevelFaceNeighborhood g s a₂ a₃ Q}
    (pb : SameFlowFootprintPullback B3 s Nb) where
  base : C₂.scales.cut.adjunction ≃ₜ C₂.scales.cut.adjunction
  base_formula : ∀ z, (H₂ (base z)).val = Hc (H₂ z).val
  base_inverse_formula : ∀ z, (H₂ (base.symm z)).val = Hc.symm (H₂ z).val
  base_fixed : ∀ z, Hc (H₂ z).val = (H₂ z).val → base z = z
  realization : AdjunctionSpace C₃.scales.cut.inclusion
    (fun a => base (L.symm (C₃.scales.cut.attaching a))) ≃ₜ
    ({x | g x ≤ C₃.upperCut} : Set (CappedCylinder (U:Set P)))
  every_original_cell : ∀ b : C₃.scales.cut.cells,
    realization (adjunctionCell C₃.scales.cut.inclusion
      (fun a => base (L.symm (C₃.scales.cut.attaching a))) b) =
        C₃.homeo (C₃.scales.cut.cellCopy b)
  every_original_lower : ∀ z : C₂.scales.cut.adjunction,
    realization (adjunctionLower (i:=C₃.scales.cut.inclusion)
      (fun a => base (L.symm (C₃.scales.cut.attaching a))) z) =
        C₃.homeo (C₃.scales.cut.lowerCopy (L (base.symm z)))
  lower_equiv : {z : C₂.scales.cut.adjunction // (H₂ z).val ∈ pb.actualOpen} ≃ₜ
    {y : pb.modelOpen // y.val ∈ ActualModelFiveDCollar.modelLowerRegion}
  lower_formula : ∀ z, (lower_equiv z).val.val =
    (pb.equiv ⟨(H₂ z.val).val,z.property⟩).val
  faceCoordinates : incomingFace F c₃ p₃ ≃ₜ ReferenceIncomingFace
  faceCoordinates_radius : ∀ q,
    ((Θ₃ q).2 : E2) =
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
        ((faceCoordinates q).2 : E2)
  faceCoordinates_fiber : ∀ q,
    (Θ₃ q).1 =
      (Fh ((faceCoordinates q).1,
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
          ((faceCoordinates q).2 : E2))).1
  whole_original_attaching_square : ∀ q : incomingFace F c₃ p₃,
    let aq : C₃.scales.cut.face := ⟨⟨.inl p₃,q.val⟩,q.property⟩
    let z := base (L.symm (C₃.scales.cut.attaching aq))
    ∃ hz : (H₂ z).val ∈ pb.actualOpen,
      (lower_equiv ⟨z,hz⟩).val.val =
        (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 (faceCoordinates q).1,
          signedClosedParameter negative (faceCoordinates q).2)) : StandardPair.Pt)

/-- Unproved helper: original maps and literal full-face formulas supply the
actual lower adjunction footprint and all original attaching parameters. -/
def sameLowerAdjunctionTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ}
    {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} {c₂ c₃ η₂ η₃ s lo hi : ℝ}
    {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {R3 : RegularBand U g lo hi}
    {B3 : SmoothTransportFamily U g hg lo hi R3}
    (C₂ : CommonCrossing F c₂ η₂) (C₃ : CommonCrossing F c₃ η₃)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃)
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2))
    (Hc : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P))
    (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) (negative : Bool)
    {a₂ : C(ReferenceOutgoingFace, CappedCylinder (U:Set P))}
    {a₃ : C(ReferenceIncomingFace, CappedCylinder (U:Set P))}
    {Q : (range a₂ ∪ range a₃ : Set (CappedCylinder (U:Set P))) ≃ₜ referenceMarkedFaces}
    {Nb : LevelFaceNeighborhood g s a₂ a₃ Q}
    (pb : SameFlowFootprintPullback B3 s Nb),
    (∀ x, g (Hc x) = g x) →
    (∀ x, (Fh x).2 = x.2) →
    (∀ q, a₃ q = ActualReferenceFaceUnionProof.inFace C₂ C₃ H₂ L p₃ Θ₃ Fh Hc q) →
    (∀ q : ReferenceIncomingFace,
      (Q ⟨a₃ q,Or.inr ⟨q,rfl⟩⟩).val =
        (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 q.1,
          signedClosedParameter negative q.2)) : StandardPair.Pt)) →
    Nonempty (SameLowerAdjunctionFootprint C₂ C₃ H₂ L p₃ Θ₃ Fh Hc Ec₃ negative pb)

end Poincare4D.ActualSameFlowLowerAdjunctionSpec
