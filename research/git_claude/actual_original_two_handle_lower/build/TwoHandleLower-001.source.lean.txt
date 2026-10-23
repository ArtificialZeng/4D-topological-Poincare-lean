import OriginalTwoHandleLowerTarget

/-!
# CL-ACTUAL-ORIGINAL-TWO-HANDLE-LOWER: the whole original two-handle and its whole lower face

Proves the frozen `Poincare4D.ActualLowerAdjunctionNext.sameOriginalTwoHandleLowerTarget` (target `9a08bb95`).

1. **Source equivalence on the WHOLE cell.** `sourceEquiv = handleTransport ≫ Eb` on the whole original
   `cellSpace F c₂ (.inl p₂) = StandardHandle k (5-k)`. `handleTransport` is the canonical index transport on both
   factors, and `Eb` is the SAME supplied map. The first coordinate is unchanged because `Eb` keeps it.
2. **Outgoing face.** The supplied Θ₂ coordinate law gives the first coordinate (`κ₂⁻¹ κ₂ = 1`). The second
   coordinate is `cellBoundaryInclusion ((Θ₂ q).2)`, so the `Kb` boundary law of `Eb` gives `Kb (Θ₂ q).2`.
3. **Both face iffs.** The literal `onFace` is `‖q.1‖ = 1` and `cutFreeFace` is `‖q.2‖ = 1`. The transports are
   isometries, `Eb` keeps the first coordinate and the second norm, and `Ec₂` keeps the first coordinate.
4. **The actual cell.** The literal `q ↦ H₂ (cellCopy ⟨.inl p₂, q⟩)` is injective, by `adjunctionCell_injective`
   (the attaching map is injective because `allCellMap` is), and continuous. On the compact whole cell it is a
   closed embedding, so its range is homeomorphic to the cell, and then by `Ec₂ ∘ sourceEquiv` and `φ2` to
   `H2`. No `Continuous g` is used.
5. **Whole lower face.** `φ2 p ∈ slab Base ↔ p ∈ attachingRegion` follows from `φ2_attach` and the injectivity of
   `φ2`. This gives the iff, the image equality and height `0`. Actual coherence identifies the `lowerCopy` of
   every original attaching point with its `cellCopy` under the SAME `H₂`.

No relative extension, compatibility with `pb` on an open overlap, product, cancellation or N5 is used or claimed.
-/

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

namespace Poincare4D.ActualTwoHandleLowerProof
open Poincare4D.ActualReferenceRelativeAdjunction Poincare4D.ActualSameFlowLowerAdjunctionSpec
open Poincare4D.ActualPointwiseMarkedCrossing Poincare4D.ActualLowerAdjunctionNext
open Poincare4D.ActualReferenceFaceUnionProof (kappa₂_pos)

/-- The canonical index transports on the WHOLE standard handle. -/
def handleTransport {k : ℕ} (hk2 : k = 2) : StandardHandle k (5-k) ≃ₜ StandardHandle 2 3 where
  toFun q := (⟨negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin k)), by
      rw [LinearIsometryEquiv.norm_map]
      exact q.1.2⟩,
    ⟨posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-k))), by
      rw [LinearIsometryEquiv.norm_map]
      exact q.2.2⟩)
  invFun p := (⟨(negTransport hk2).symm (p.1 : E2), by
      rw [LinearIsometryEquiv.norm_map]
      exact p.1.2⟩,
    ⟨(posTransport hk2).symm (p.2 : EuclideanSpace ℝ (Fin (5-2))), by
      rw [LinearIsometryEquiv.norm_map]
      exact p.2.2⟩)
  left_inv q := Prod.ext (Subtype.ext ((negTransport hk2).symm_apply_apply _))
    (Subtype.ext ((posTransport hk2).symm_apply_apply _))
  right_inv p := Prod.ext (Subtype.ext ((negTransport hk2).apply_symm_apply _))
    (Subtype.ext ((posTransport hk2).apply_symm_apply _))
  continuous_toFun :=
    (((negTransport hk2).continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((posTransport hk2).continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  continuous_invFun :=
    (((negTransport hk2).symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((posTransport hk2).symm.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

/-- `φ2` sends a point to the base slab exactly when it lies on the attaching region. -/
theorem phi2_slab_iff (p : StandardHandle 2 3) :
    (ReferencePair.φ2 p : StandardPair.Pt) ∈ slab StandardPair.Base ↔ p ∈ attachingRegion 2 3 := by
  constructor
  · intro h
    have hm : (ReferencePair.φ2 p : StandardPair.Pt) ∈ StandardPair.H2 ∩ slab StandardPair.Base :=
      ⟨(ReferencePair.φ2 p).property, h⟩
    rw [← ReferencePair.φ2_attach] at hm
    obtain ⟨p', hp', he⟩ := hm
    have hpp : p' = p := ReferencePair.φ2.injective (Subtype.ext he)
    rw [← hpp]
    exact hp'
  · intro h
    have hm : (ReferencePair.φ2 p : StandardPair.Pt) ∈ StandardPair.H2 ∩ slab StandardPair.Base := by
      rw [← ReferencePair.φ2_attach]
      exact ⟨p, h, rfl⟩
    exact hm.2

/-- **`sameOriginalTwoHandleLowerTarget`, PROVED.** -/
theorem sameOriginalTwoHandleLowerTarget_holds : sameOriginalTwoHandleLowerTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c₂ η₂ s C₂ H₂ p₂ hk2 Θ₂ Kb Eb Ec₂ hΘ hEb1 hEbn hEbK hEc1
  have hκ := kappa₂_pos C₂
  let τ : cellSpace F c₂ (.inl p₂) ≃ₜ StandardHandle 2 3 := handleTransport hk2
  let se : cellSpace F c₂ (.inl p₂) ≃ₜ StandardHandle 2 3 := τ.trans Eb
  -- the literal original cell map, injective and continuous on the compact whole cell
  let f : cellSpace F c₂ (.inl p₂) → CappedCylinder (U:Set P) :=
    fun q => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩)).val
  have hatt : Function.Injective C₂.scales.cut.attaching := fun a b h =>
    Subtype.val_injective (C₂.scales.cut.allCellMap_injective (congrArg Subtype.val h))
  have hfi : Function.Injective f := fun q q' h =>
    sigma_mk_injective (DifferentialGeometry.Topology.Manifold.Attachment.adjunctionCell_injective _ _ hatt
      (H₂.injective (Subtype.val_injective h)))
  have hfc : Continuous f :=
    continuous_subtype_val.comp (H₂.continuous.comp ((continuous_adjunctionCell _ _).comp continuous_sigmaMk))
  have hemb := (hfc.isClosedEmbedding hfi).isEmbedding
  let e₁ : cellSpace F c₂ (.inl p₂) ≃ₜ range f := hemb.toHomeomorph
  have he₁ : ∀ q, e₁.symm ⟨f q, ⟨q, rfl⟩⟩ = q := by
    intro q
    have h : e₁ q = ⟨f q, ⟨q, rfl⟩⟩ := Subtype.ext (hemb.toHomeomorph_apply_coe q)
    rw [← h, e₁.symm_apply_apply]
  let A : range f ≃ₜ StandardPair.H2 := e₁.symm.trans (se.trans (Ec₂.trans ReferencePair.φ2))
  have hevery : ∀ q, (A ⟨f q, ⟨q, rfl⟩⟩).val = (ReferencePair.φ2 (Ec₂ (se q)) : StandardPair.Pt) := by
    intro q
    show (ReferencePair.φ2 (Ec₂ (se (e₁.symm ⟨f q, ⟨q, rfl⟩⟩))) : StandardPair.Pt) = _
    rw [he₁]
  -- the literal lower face is the attaching region of the SAME `Eb`-marked handle
  have hin : ∀ q, onFace F c₂ (.inl p₂) q ↔ se q ∈ attachingRegion 2 3 := by
    intro q
    show ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val)))‖ = 1 ↔ ‖((Eb (τ q)).1 : E2)‖ = 1
    rw [hEb1]
    show _ ↔ ‖negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val)))‖ = 1
    rw [LinearIsometryEquiv.norm_map]
  have hEc : ∀ p, Ec₂ p ∈ attachingRegion 2 3 ↔ p ∈ attachingRegion 2 3 := by
    intro p
    show ‖((Ec₂ p).1 : E2)‖ = 1 ↔ ‖(p.1 : E2)‖ = 1
    rw [hEc1]
  have hmodel : ∀ q, onFace F c₂ (.inl p₂) q ↔
      (ReferencePair.φ2 (Ec₂ (se q)) : StandardPair.Pt) ∈ slab StandardPair.Base := by
    intro q
    rw [phi2_slab_iff, hEc, hin]
  refine ⟨⟨se, fun q => congrArg Subtype.val (hEb1 (τ q)), fun q => ⟨τ q, rfl, rfl, rfl⟩, ?_, hin, ?_, A,
    hevery, hmodel, ?_, ?_⟩⟩
  · intro q
    obtain ⟨h1, h2⟩ := hΘ q
    constructor
    · show ((Eb (τ q.val)).1 : E2) = _
      rw [hEb1, h1, inv_smul_smul₀ hκ.ne']
      rfl
    · have hτ : τ q.val = ((τ q.val).1, cellBoundaryInclusion 3 (Θ₂ q).2) :=
        Prod.ext rfl (Subtype.ext h2.symm)
      show (Eb (τ q.val)).2 = _
      rw [hτ, (hEbK _ _)]
  · intro q
    show ‖(q.2 : EuclideanSpace ℝ (Fin (5 - F.interior.k p₂.val)))‖ = 1 ↔ ‖((Eb (τ q)).2 : E3)‖ = 1
    rw [hEbn]
    show _ ↔ ‖posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5 - F.interior.k p₂.val)))‖ = 1
    rw [LinearIsometryEquiv.norm_map]
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(ReferencePair.φ2 (Ec₂ (se q))).property, (hmodel q).1 hq⟩
    · intro hy
      rw [← ReferencePair.φ2_attach] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      refine ⟨se.symm (Ec₂.symm p), ?_, ?_⟩
      · show onFace F c₂ (.inl p₂) (se.symm (Ec₂.symm p))
        rw [hin, se.apply_symm_apply, ← hEc, Ec₂.apply_symm_apply]
        exact hp
      · show (ReferencePair.φ2 (Ec₂ (se (se.symm (Ec₂.symm p)))) : StandardPair.Pt) = _
        rw [se.apply_symm_apply, Ec₂.apply_symm_apply]
  · intro q hq aq
    have hco : C₂.scales.cut.lowerCopy (C₂.scales.cut.attaching aq) = C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩ :=
      (adjunction_coherence C₂.scales.cut.inclusion C₂.scales.cut.attaching aq).symm
    have hH : (H₂ (C₂.scales.cut.lowerCopy (C₂.scales.cut.attaching aq))).val = f q :=
      congrArg (fun z => (H₂ z).val) hco
    have hval : ∀ (x : CappedCylinder (U:Set P)) (hx : x ∈ range f), x = f q →
        (A ⟨x, hx⟩).val = (ReferencePair.φ2 (Ec₂ (se q)) : StandardPair.Pt) := by
      rintro x hx rfl
      exact hevery q
    have hslab := (hmodel q).1 hq
    have hH2 := (ReferencePair.φ2 (Ec₂ (se q))).property
    exact ⟨hH, ⟨⟨q, hH.symm⟩, hval _ _ hH⟩, le_antisymm hslab.2 hH2.1⟩

end Poincare4D.ActualTwoHandleLowerProof

#print axioms Poincare4D.ActualTwoHandleLowerProof.sameOriginalTwoHandleLowerTarget_holds
