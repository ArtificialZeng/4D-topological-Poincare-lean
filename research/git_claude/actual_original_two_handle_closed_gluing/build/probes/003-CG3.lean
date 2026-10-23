import OriginalTwoHandleClosedGluingTarget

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

namespace Poincare4D.ActualTwoHandleClosedGluingProof
open Poincare4D.ActualReferenceRelativeAdjunction Poincare4D.ActualLowerAdjunctionNext
open Poincare4D.ActualTwoHandleClosedGluingNext
open Poincare4D.ActualReferenceFaceUnionProof (exists_union_homeomorph toUnion kappa₂_pos)

/-- **The compact closed gluing leaf, PROVED.** `exists_union_homeomorph` on the compact sources `range actualCell`
and `range a₂ ∪ range a₃`, glued over the seam `{(x, y) | x = y}`. The actual maps are the inclusions; the model maps
are the values of the SAME `D` and `Q`. -/
theorem compactClosedGluingLeaf_holds : compactClosedGluingLeafTarget := by
  intro X K _ _ _ _ actualCell hcont D a₂ a₃ Q hsub hcompat
  have hKc : IsCompact (range actualCell) := isCompact_range hcont
  have hRc : IsCompact (range a₂ ∪ range a₃ : Set X) :=
    (isCompact_range a₂.continuous).union (isCompact_range a₃.continuous)
  have : CompactSpace (range actualCell) := isCompact_iff_compactSpace.mp hKc
  have : CompactSpace (range a₂ ∪ range a₃ : Set X) := isCompact_iff_compactSpace.mp hRc
  let A := {p : ↥(range actualCell : Set X) × ↥(range ⇑a₂ ∪ range ⇑a₃ : Set X) // p.1.val = p.2.val}
  let l : A → (range actualCell : Set X) := fun p => p.val.1
  let r : A → (range a₂ ∪ range a₃ : Set X) := fun p => p.val.2
  have ca : ∀ (x : (range actualCell : Set X)) (y : (range a₂ ∪ range a₃ : Set X)),
      x.val = y.val ↔ ∃ z, l z = x ∧ r z = y := by
    intro x y
    constructor
    · intro h
      exact ⟨⟨(x, y), h⟩, rfl, rfl⟩
    · rintro ⟨z, rfl, rfl⟩
      exact z.property
  obtain ⟨G0, hG0⟩ := exists_union_homeomorph l r
    (a₂ := fun x : (range actualCell : Set X) => x.val) (a₃ := fun y : (range a₂ ∪ range a₃ : Set X) => y.val)
    (b₂ := fun x : (range actualCell : Set X) => (D x).val)
    (b₃ := fun y : (range a₂ ∪ range a₃ : Set X) => (Q y).val)
    continuous_subtype_val continuous_subtype_val
    (continuous_subtype_val.comp D.continuous) (continuous_subtype_val.comp Q.continuous)
    Subtype.val_injective Subtype.val_injective
    (fun x x' h => D.injective (Subtype.ext h)) (fun y y' h => Q.injective (Subtype.ext h))
    ca (fun x y => (hcompat x y).symm.trans (ca x y))
  have hsrc : (range actualCell ∪ range a₃ : Set X) =
      range (fun x : (range actualCell : Set X) => x.val) ∪
        range (fun y : (range a₂ ∪ range a₃ : Set X) => y.val) := by
    rw [Subtype.range_coe, Subtype.range_coe, ← union_assoc, union_eq_left.mpr hsub]
  have htgt : range (fun x : (range actualCell : Set X) => (D x).val) ∪
        range (fun y : (range a₂ ∪ range a₃ : Set X) => (Q y).val) =
      (StandardPair.H2 ∪ referenceMarkedFaces : Set StandardPair.Pt) := by
    have h1 : range (fun x : (range actualCell : Set X) => (D x).val) = StandardPair.H2 := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact (D x).property
      · intro hy
        exact ⟨D.symm ⟨y, hy⟩, by simp only [Homeomorph.apply_symm_apply]⟩
    have h2 : range (fun y : (range a₂ ∪ range a₃ : Set X) => (Q y).val) = referenceMarkedFaces := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact (Q x).property
      · intro hy
        exact ⟨Q.symm ⟨y, hy⟩, by simp only [Homeomorph.apply_symm_apply]⟩
    rw [h1, h2]
  let G : (range actualCell ∪ range a₃ : Set X) ≃ₜ (StandardPair.H2 ∪ referenceMarkedFaces : Set StandardPair.Pt) :=
    ((Homeomorph.setCongr hsrc).trans G0).trans (Homeomorph.setCongr htgt)
  have hG : ∀ (s : (range actualCell : Set X) ⊕ (range a₂ ∪ range a₃ : Set X)) (z : X)
      (hz : z ∈ (range actualCell ∪ range a₃ : Set X)),
      z = (toUnion (fun x : (range actualCell : Set X) => x.val)
        (fun y : (range a₂ ∪ range a₃ : Set X) => y.val) s).val →
      (G ⟨z, hz⟩).val = (toUnion (fun x : (range actualCell : Set X) => (D x).val)
        (fun y : (range a₂ ∪ range a₃ : Set X) => (Q y).val) s).val := by
    intro s z hz hzs
    have he : (Homeomorph.setCongr hsrc ⟨z, hz⟩) =
        toUnion (fun x : (range actualCell : Set X) => x.val)
          (fun y : (range a₂ ∪ range a₃ : Set X) => y.val) s := Subtype.ext hzs
    show ((Homeomorph.setCongr htgt) (G0 (Homeomorph.setCongr hsrc ⟨z, hz⟩))).val = _
    rw [he, hG0 s]
    rfl
  refine ⟨hKc.union (isCompact_range a₃.continuous), G, fun q => ?_, fun w => ?_, fun x => ?_⟩
  · exact hG (Sum.inl ⟨actualCell q, ⟨q, rfl⟩⟩) _ _ rfl
  · exact hG (Sum.inr ⟨a₃ w, Or.inr ⟨w, rfl⟩⟩) _ _ rfl
  · have hx : x.val ∈ (range actualCell ∪ range a₃ : Set X) := by
      rcases x.property with h | h
      · exact Or.inl (hsub h)
      · exact Or.inr h
    exact ⟨hx, hG (Sum.inr x) _ _ rfl⟩

end Poincare4D.ActualTwoHandleClosedGluingProof

#print axioms Poincare4D.ActualTwoHandleClosedGluingProof.compactClosedGluingLeaf_holds
