import ReferenceCaps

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


namespace Poincare4D.ActualReferenceRelativeAdjunction

/-- Restrict the already supplied actual ambient map; no ambient extension is assumed or built. -/
def preservedSublevel {X : Type*} [TopologicalSpace X] (g : X → ℝ) (s : ℝ)
    (C : X ≃ₜ X) (hC : ∀ x, g (C x) = g x) :
    ({x | g x ≤ s} : Set X) ≃ₜ ({x | g x ≤ s} : Set X) where
  toFun x := ⟨C x.val, by change g (C x.val) ≤ s; rw [hC]; exact x.property⟩
  invFun x := ⟨C.symm x.val, by
    change g (C.symm x.val) ≤ s
    have h := hC (C.symm x.val)
    rw [C.apply_symm_apply] at h
    rw [← h]
    exact x.property⟩
  left_inv x := Subtype.ext (C.symm_apply_apply x.val)
  right_inv x := Subtype.ext (C.apply_symm_apply x.val)
  continuous_toFun := (C.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (C.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Actual C₂/C₃ base transport. The selected cell set and all cells stay literal;
this changes the attaching map by the already proved original-W homeomorphism.
It is not the missing fixed-reference relative base extension. -/
theorem sameActualBaseAdjunction
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ}
    {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} {c₂ c₃ η₂ η₃ s : ℝ}
    (C₂ : CommonCrossing F c₂ η₂) (C₃ : CommonCrossing F c₃ η₃)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
    (C : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P))
    (hC : ∀ x, g (C x) = g x) :
    ∃ B : C₂.scales.cut.adjunction ≃ₜ C₂.scales.cut.adjunction,
      (∀ z, (H₂ (B z)).val = C (H₂ z).val) ∧
      (∀ z, (H₂ (B.symm z)).val = C.symm (H₂ z).val) ∧
      (∀ z, C (H₂ z).val = (H₂ z).val → B z = z) ∧
      ∃ Φ : AdjunctionSpace C₃.scales.cut.inclusion
          (fun a => B (L.symm (C₃.scales.cut.attaching a))) ≃ₜ
        ({x | g x ≤ C₃.upperCut} : Set (CappedCylinder (U:Set P))),
        (∀ b : C₃.scales.cut.cells,
          Φ (adjunctionCell C₃.scales.cut.inclusion
            (fun a => B (L.symm (C₃.scales.cut.attaching a))) b) =
              C₃.homeo (C₃.scales.cut.cellCopy b)) ∧
        (∀ z : C₂.scales.cut.adjunction,
          Φ (adjunctionLower (i := C₃.scales.cut.inclusion)
            (fun a => B (L.symm (C₃.scales.cut.attaching a))) z) =
              C₃.homeo (C₃.scales.cut.lowerCopy (L (B.symm z)))) := by
  let B := (H₂.trans (preservedSublevel g s C hC)).trans H₂.symm
  have hB (z) : (H₂ (B z)).val = C (H₂ z).val := by
    simp [B, preservedSublevel]
  have hBi (z) : (H₂ (B.symm z)).val = C.symm (H₂ z).val := by
    simp [B, preservedSublevel]
  refine ⟨B, hB, hBi, ?_,
    (adjunctionHomeoOfLowerEquiv C₃.scales.cut.inclusion C₃.scales.cut.attaching
      (L.symm.trans B)).trans C₃.homeo, ?_, ?_⟩
  · intro z hz
    apply H₂.injective
    apply Subtype.ext
    exact (hB z).trans hz
  · intro b
    rfl
  · intro z
    rfl

end Poincare4D.ActualReferenceRelativeAdjunction
#print axioms Poincare4D.ActualReferenceRelativeAdjunction.sameActualBaseAdjunction
