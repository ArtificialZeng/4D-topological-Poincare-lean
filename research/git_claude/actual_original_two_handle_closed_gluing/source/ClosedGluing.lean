import OriginalTwoHandleClosedGluingTarget

/-!
# CL-ACTUAL-ORIGINAL-TWO-HANDLE-CLOSED-GLUING: the compact closed gluing leaf and its original-data compatibility

1. **`compactClosedGluingLeaf_holds`** proves the frozen `compactClosedGluingLeafTarget` (target `0e8370cb`).
   - It applies `ActualReferenceFaceUnionProof.exists_union_homeomorph` (the existing DG quotient gluing) to the
     compact sources `range actualCell` and `range a₂ ∪ range a₃`, glued over the seam `{(x, y) | x = y}`.
   - The actual maps are the subtype inclusions; the model maps are the values of the SAME `D` and `Q`. The
     supplied closed equality iff is exactly the model fibre relation.
   - `Homeomorph.setCongr` simplifies the source union by `range a₂ ⊆ range actualCell`, and the target union by the
     surjectivity of `D` and `Q`.
   - Compactness: continuity on the compact cell and on the compact standard faces.
2. **`closedWholeCellFace_of_incidence`** DERIVES both leaf hypotheses from the existing original outputs. No new
   premise is introduced.
   - On `a₃`: `hInc`, `Dtwo.every_original_cell_point` and `hQ₃`.
   - On `a₂`: the original `a₂` formula, `Dtwo.outgoing_formula`, `Dtwo.every_original_cell_point` and `hQ₂`, with
     the injectivity of `Dtwo.actualCellEquiv`. The same formula gives `range a₂ ⊆ range actualCell`.

No open-overlap equality, extension, support or cancellation is used or claimed.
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

/-- **Closed compatibility from the existing original outputs.** On the SAME `Dtwo`, `a₂`/`a₃`/`Q`, the closed
equality iff and `range a₂ ⊆ range actualCell` are DERIVED, not assumed:
- on `a₃`: the proved whole-cell incidence `hInc`, `Dtwo.every_original_cell_point` and the `Q` law `hQ₃`;
- on `a₂`: the original `a₂` formula, `Dtwo.outgoing_formula`, `Dtwo.every_original_cell_point`, the `Q` law `hQ₂`,
  and the injectivity of `Dtwo.actualCellEquiv`.
The leaf then gives the closed gluing of the SAME charts. -/
theorem closedWholeCellFace_of_incidence
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N} {c₂ η₂ s : ℝ}
    {C₂ : CommonCrossing F c₂ η₂}
    {H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))}
    {p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂} {hk2 : F.interior.k p₂.val = 2}
    {Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2))}
    {Kb : CellBoundary 3 ≃ₜ CellBoundary 3} {Eb Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3}
    {Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2} {negative : Bool}
    (Dtwo : OriginalTwoHandleLowerData C₂ H₂ p₂ hk2 Θ₂ Kb Eb Ec₂)
    (a₂ : C(ReferenceOutgoingFace, CappedCylinder (U:Set P)))
    (a₃ : C(ReferenceIncomingFace, CappedCylinder (U:Set P)))
    (Q : (range a₂ ∪ range a₃ : Set (CappedCylinder (U:Set P))) ≃ₜ referenceMarkedFaces)
    (ha₂ : ∀ (Nn : ClosedCell 2) (y : CellBoundary 3),
      ∃ hκ : Real.sqrt (3*C₂.scales.b/4) • (Nn : E2) ∈ Metric.closedBall (0:E2) (Real.sqrt (3*C₂.scales.b/4)),
        a₂ (Nn,y) = (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
          (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn:E2),hκ⟩,Kb.symm y)).val⟩)).val)
    (hQ₂ : ∀ p : ReferenceOutgoingFace,
      (Q ⟨a₂ p,Or.inl ⟨p,rfl⟩⟩).val =
        (ReferencePair.φ2 (Ec₂ (p.1,cellBoundaryInclusion 3 p.2)) : StandardPair.Pt))
    (hQ₃ : ∀ p : ReferenceIncomingFace,
      (Q ⟨a₃ p,Or.inr ⟨p,rfl⟩⟩).val =
        (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1,signedClosedParameter negative p.2)) : StandardPair.Pt))
    (hInc : ∀ (q : cellSpace F c₂ (.inl p₂)) (m : CellBoundary 3) (w : ClosedCell 2),
      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val = a₃ (m,w) ↔
        (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q)) : StandardPair.Pt) =
          (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 m,
            signedClosedParameter negative w)) : StandardPair.Pt)) :
    closedWholeCellFaceConclusion
      (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val)
      Dtwo.actualCellEquiv a₂ a₃ Q := by
  have hκ := kappa₂_pos C₂
  have hcont : Continuous (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) :=
    continuous_subtype_val.comp (H₂.continuous.comp ((continuous_adjunctionCell _ _).comp continuous_sigmaMk))
  -- the SAME whole-cell chart equals the SAME `Q` on the whole outgoing face
  have hDa₂ : ∀ p : ReferenceOutgoingFace, ∃ hx : a₂ p ∈
      range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val),
      (Dtwo.actualCellEquiv ⟨a₂ p, hx⟩).val = (Q ⟨a₂ p, Or.inl ⟨p, rfl⟩⟩).val := by
    rintro ⟨Nn, y⟩
    obtain ⟨hκN, ha⟩ := ha₂ Nn y
    have hΘq : Θ₂ (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκN⟩, Kb.symm y)) =
        (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκN⟩, Kb.symm y) := Θ₂.apply_symm_apply _
    obtain ⟨h1, h2⟩ := Dtwo.outgoing_formula (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκN⟩, Kb.symm y))
    have hse : Dtwo.sourceEquiv (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκN⟩, Kb.symm y)).val =
        (Nn, cellBoundaryInclusion 3 y) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [h1, hΘq]
        exact inv_smul_smul₀ hκ.ne' _
      · rw [h2, hΘq, Kb.apply_symm_apply]
    refine ⟨⟨_, ha.symm⟩, ?_⟩
    have hsub : (⟨a₂ (Nn, y), ⟨_, ha.symm⟩⟩ : (range (fun q : cellSpace F c₂ (.inl p₂) =>
        (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) : Set (CappedCylinder (U:Set P)))) =
        ⟨_, ⟨(Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκN⟩, Kb.symm y)).val, rfl⟩⟩ := Subtype.ext ha
    rw [hsub, Dtwo.every_original_cell_point, hse]
    exact (hQ₂ (Nn, y)).symm
  refine compactClosedGluingLeaf_holds _ hcont Dtwo.actualCellEquiv a₂ a₃ Q ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact (hDa₂ p).1
  · rintro ⟨_, ⟨q, rfl⟩⟩ ⟨_, (⟨p, rfl⟩ | ⟨⟨m, w⟩, rfl⟩)⟩
    · obtain ⟨hx, hv⟩ := hDa₂ p
      constructor
      · intro h
        exact (congrArg (fun z => (Dtwo.actualCellEquiv z).val)
          (Subtype.ext h : (⟨_, ⟨q, rfl⟩⟩ : (range (fun q : cellSpace F c₂ (.inl p₂) =>
            (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) : Set (CappedCylinder (U:Set P)))) =
              ⟨a₂ p, hx⟩)).trans hv
      · intro h
        exact congrArg Subtype.val (Dtwo.actualCellEquiv.injective (Subtype.ext (h.trans hv.symm)))
    · constructor
      · intro h
        exact (Dtwo.every_original_cell_point q).trans (((hInc q m w).1 h).trans (hQ₃ (m, w)).symm)
      · intro h
        exact (hInc q m w).2 ((Dtwo.every_original_cell_point q).symm.trans (h.trans (hQ₃ (m, w))))

end Poincare4D.ActualTwoHandleClosedGluingProof

#print axioms Poincare4D.ActualTwoHandleClosedGluingProof.compactClosedGluingLeaf_holds
#print axioms Poincare4D.ActualTwoHandleClosedGluingProof.closedWholeCellFace_of_incidence
