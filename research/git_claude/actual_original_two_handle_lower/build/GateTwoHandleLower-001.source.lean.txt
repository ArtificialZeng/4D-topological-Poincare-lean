import OriginalTwoHandleLower
import OriginalTwoHandleLowerRawConsumer
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-ORIGINAL-TWO-HANDLE-LOWER (contract integration `3eb9b1dce`, spec
codex-desk `a35ea5e53`).

It audits ALL declarations, including private and generated ones, of the owned modules:
- the byte-identical frozen copies `OriginalTwoHandleLowerTarget`, `OriginalTwoHandleLowerFullTarget` and
  `OriginalTwoHandleLowerRawConsumer`;
- the proofs `TwoHandleLower` and `OriginalTwoHandleLower`;
- this gate.

No old bank is rebuilt and no old gate is repeated. Axiom collection is TRANSITIVE, so every supplier declaration
used is covered. The audit runs at the END of this file. It THROWS on a nonstandard axiom dependency, an owned axiom,
or an unsafe/partial/implementedBy declaration.

**The REAL producer is compiled against the FROZEN raw consumer.** `exactRaw originalTwoHandleLowerTarget_holds` and
`retainsOriginalLowerAdjunction originalTwoHandleLowerTarget_holds` are elaborated here.

`expandTwo` turns ANY `OriginalTwoHandleLowerData` (with the SAME Θ₂ coordinate law) into literal content:
- the SAME-`Eb` source equivalence on the WHOLE original cell;
- the actual whole-cell homeomorphism onto `H2`, with its value at EVERY original point;
- the image of the WHOLE original lower face, equal to `H2 ∩ slab Base`;
- the outgoing-face iff;
- the lower/cell coherence at height `0`;
- **derived**: at EVERY outgoing point `Θ₂⁻¹ (κ₂ N, Kb⁻¹ y)`, the actual cell value is `φ2 (Ec₂ (N, y))`.

Consumers:
- `twoHandle_consumer` (generic): that content for the helper's inputs.
- `originalTwoHandleLower_consumer`: spliced from the FROZEN full target. Its ONLY change is that the bare
  `Nonempty (OriginalTwoHandleLowerData …)` becomes the expanded content, plus one DERIVED agreement: on the WHOLE
  original outgoing face `a₂`, the new whole-cell marking equals the SAME `Q` mark. It holds on the SAME telescope,
  at EVERY transverse meeting, UNDER the explicit N5 premise (stated, never produced).

It gives NO compatibility with `pb` on an open overlap. Geometric cancellation remains conditional on N5. Neither a
global relative extension nor a cancellation is claimed. -/

#print axioms Poincare4D.ActualTwoHandleLowerProof.sameOriginalTwoHandleLowerTarget_holds
#print axioms Poincare4D.ActualOriginalTwoHandleLowerProof.originalTwoHandleLowerTarget_holds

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

namespace Poincare4D.ActualTwoHandleLowerGate
open Poincare4D.ActualReferenceRelativeAdjunction Poincare4D.ActualSameFlowFiveDPullback
open Poincare4D.ActualRelativeFaceFootprint Poincare4D.ActualSameFlowLowerAdjunctionSpec
open Poincare4D.ActualPointwiseMarkedCrossing Poincare4D.ActualLowerAdjunctionNext
open Poincare4D.ActualOriginalTwoHandleLowerNext
open Poincare4D.ActualTwoHandleLowerProof (sameOriginalTwoHandleLowerTarget_holds)
open Poincare4D.ActualOriginalTwoHandleLowerProof (originalTwoHandleLowerTarget_holds)
open Poincare4D.ActualReferenceFaceUnionProof (kappa₂_pos)

example : sameOriginalTwoHandleLowerTarget := sameOriginalTwoHandleLowerTarget_holds
example : originalTwoHandleLowerTarget := originalTwoHandleLowerTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @Poincare4D.ActualOriginalTwoHandleLowerConsumer.exactRaw originalTwoHandleLowerTarget_holds

/-- The REAL producer retains the previous original lower-adjunction theorem. -/
theorem retains_original_lower_adjunction :
    Poincare4D.ActualOriginalLowerAdjunction.originalLowerAdjunctionTarget :=
  Poincare4D.ActualOriginalTwoHandleLowerConsumer.retainsOriginalLowerAdjunction originalTwoHandleLowerTarget_holds

/-- Literal content of ANY whole two-handle package (see the module docstring). -/
theorem expandTwo
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ}
    {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} {c₂ η₂ s : ℝ}
    {C₂ : CommonCrossing F c₂ η₂}
    {H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))}
    {p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂} {hk2 : F.interior.k p₂.val = 2}
    {Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2))}
    {Kb : CellBoundary 3 ≃ₜ CellBoundary 3}
    {Eb Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3}
    (D : OriginalTwoHandleLowerData C₂ H₂ p₂ hk2 Θ₂ Kb Eb Ec₂) :
    ∃ (e : cellSpace F c₂ (.inl p₂) ≃ₜ StandardHandle 2 3)
        (A : (range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) : Set (CappedCylinder (U:Set P))) ≃ₜ StandardPair.H2),
      (∀ q, ∃ q₀ : StandardHandle 2 3,
        (q₀.1 : E2) = negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val))) ∧
        (q₀.2 : E3) = posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₂.val))) ∧ e q = Eb q₀) ∧
      (∀ q, (A ⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val, ⟨q, rfl⟩⟩).val =
        (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt)) ∧
      (fun q : cellSpace F c₂ (.inl p₂) => (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt)) ''
        {q | onFace F c₂ (.inl p₂) q} = StandardPair.H2 ∩ slab StandardPair.Base ∧
      (∀ q, q ∈ cutFreeFace F c₂ p₂ ↔ ‖((e q).2 : E3)‖ = 1) ∧
      (∀ (q : cellSpace F c₂ (.inl p₂)) (hq : onFace F c₂ (.inl p₂) q),
        (H₂ (C₂.scales.cut.lowerCopy (C₂.scales.cut.attaching ⟨⟨.inl p₂,q⟩,hq⟩))).val =
          (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val ∧
        (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt).2 = 0) ∧
      (∀ (Nn : ClosedCell 2) (y : CellBoundary 3)
          (hκ : Real.sqrt (3*C₂.scales.b/4) • (Nn : E2) ∈ Metric.closedBall (0:E2) (Real.sqrt (3*C₂.scales.b/4))),
        ∃ hx : (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
            (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκ⟩, Kb.symm y)).val⟩)).val ∈ range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val),
          (A ⟨_, hx⟩).val = (ReferencePair.φ2 (Ec₂ (Nn, cellBoundaryInclusion 3 y)) : StandardPair.Pt)) := by
  have hκ := kappa₂_pos C₂
  refine ⟨D.sourceEquiv, D.actualCellEquiv, D.source_formula, D.every_original_cell_point,
    D.whole_incoming_model_image, D.outgoing_iff, fun q hq => ?_, fun Nn y hκN => ?_⟩
  · have h := D.whole_original_lower_square q hq
    dsimp only at h
    exact ⟨h.1, h.2.2⟩
  · refine ⟨⟨(Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκN⟩, Kb.symm y)).val, rfl⟩, ?_⟩
    have hΘq : Θ₂ (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκN⟩, Kb.symm y)) =
        (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκN⟩, Kb.symm y) := Θ₂.apply_symm_apply _
    obtain ⟨h1, h2⟩ := D.outgoing_formula (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκN⟩, Kb.symm y))
    have hse : D.sourceEquiv (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκN⟩, Kb.symm y)).val =
        (Nn, cellBoundaryInclusion 3 y) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [h1, hΘq]
        exact inv_smul_smul₀ hκ.ne' _
      · rw [h2, hΘq, Kb.apply_symm_apply]
    rw [← hse]
    exact D.every_original_cell_point _

/-- The generic expanded consumer of the helper (see the module docstring). -/
theorem twoHandle_consumer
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
    (Eb Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
    (hΘ : ActualTwoFaceParameter F c₂ p₂ hk2 (Real.sqrt (3*C₂.scales.b/4)) Θ₂)
    (hEb1 : ∀ p, (Eb p).1 = p.1) (hEbn : ∀ p, ‖((Eb p).2 : E3)‖ = ‖(p.2 : E3)‖)
    (hEbK : ∀ (n : ClosedCell 2) (y : CellBoundary 3),
      Eb (n,cellBoundaryInclusion 3 y) = (n,cellBoundaryInclusion 3 (Kb y)))
    (hEc1 : ∀ p, (Ec₂ p).1 = p.1) :
    ∃ (e : cellSpace F c₂ (.inl p₂) ≃ₜ StandardHandle 2 3)
        (A : (range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) : Set (CappedCylinder (U:Set P))) ≃ₜ StandardPair.H2),
      (∀ q, ∃ q₀ : StandardHandle 2 3,
        (q₀.1 : E2) = negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val))) ∧
        (q₀.2 : E3) = posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₂.val))) ∧ e q = Eb q₀) ∧
      (∀ q, (A ⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val, ⟨q, rfl⟩⟩).val =
        (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt)) ∧
      (fun q : cellSpace F c₂ (.inl p₂) => (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt)) ''
        {q | onFace F c₂ (.inl p₂) q} = StandardPair.H2 ∩ slab StandardPair.Base ∧
      (∀ q, q ∈ cutFreeFace F c₂ p₂ ↔ ‖((e q).2 : E3)‖ = 1) ∧
      (∀ (q : cellSpace F c₂ (.inl p₂)) (hq : onFace F c₂ (.inl p₂) q),
        (H₂ (C₂.scales.cut.lowerCopy (C₂.scales.cut.attaching ⟨⟨.inl p₂,q⟩,hq⟩))).val =
          (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val ∧
        (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt).2 = 0) ∧
      (∀ (Nn : ClosedCell 2) (y : CellBoundary 3)
          (hκ : Real.sqrt (3*C₂.scales.b/4) • (Nn : E2) ∈ Metric.closedBall (0:E2) (Real.sqrt (3*C₂.scales.b/4))),
        ∃ hx : (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
            (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκ⟩, Kb.symm y)).val⟩)).val ∈ range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val),
          (A ⟨_, hx⟩).val = (ReferencePair.φ2 (Ec₂ (Nn, cellBoundaryInclusion 3 y)) : StandardPair.Pt)) := by
  obtain ⟨D⟩ := sameOriginalTwoHandleLowerTarget_holds C₂ H₂ p₂ hk2 Θ₂ Kb Eb Ec₂ hΘ hEb1 hEbn hEbK hEc1
  exact expandTwo D

set_option maxHeartbeats 4000000 in
/-- The original-data expanded consumer (see the module docstring). -/
theorem originalTwoHandleLower_consumer :
  ∀ {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c₂ : ℝ) (_hc₂ : c₂ ∈ allCriticalValues F) (c₃ : ℝ) (_hc₃ : c₃ ∈ allCriticalValues F)
    (_G : AdjacentGap U g f₀ f₁ c₂ c₃)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (_hdome : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (η₂ : ℝ) (_hη₂ : 0 < η₂) (η₃ : ℝ) (_hη₃ : 0 < η₃),
    ∃ (C₂ : CommonCrossing F c₂ η₂)
      (C₃ : CommonCrossing F c₃ (min η₃ (c₃ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))))
      (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)} : Set (CappedCylinder (U:Set P))))
      (lo₃ hi₃ : ℝ) (R₃ : RegularBand U g lo₃ hi₃)
      (B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃)
      (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
      (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
      (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
      (hs : (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ∈ Icc lo₃ hi₃),
      letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
      letI : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
        ActualRegularMiddleLevelSmooth.actualFullLevel_isManifold U g A₀.smooth _
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
      ∃ (Os : Opens (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
        (Ts : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
        (h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
        (h02 : ‖(0 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2)),
        ∀ (y₀ m₀ : CellBoundary 3)
          (h₀ : normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2)) (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y₀ = (Ts (⟨0, h0⟩, m₀)).val),
          MeetTransverseAt (normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2)) (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩)
            (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) y₀ m₀ h₀ →
          -- N5, the EXPLICIT premise: the global zero-section singleton (Whitney/DET, owned elsewhere)
          (∀ y m : CellBoundary 3, normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2)) (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y =
            (Ts (⟨0, h0⟩, m)).val → y = y₀ ∧ m = m₀) →
          ∃ (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
            (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞)
            (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
              (normalDomain (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val)
                ((contMDiff_subtype_val (I := 𝓡∂ 4) (U := Os)).comp
                  (Ts.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)))) E2 ∞)
            (e₂ e₃ : ℝ) (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2))
            (Ehκ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2)
            (negative : Bool) (ell : ℝ) (Kb : CellBoundary 3 ≃ₜ CellBoundary 3)
            (Eb : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
            (Hc : ℝ → (CappedCylinder (U:Set P) ≃ₘ⟮nativeModel, nativeModel⟯ CappedCylinder (U:Set P)))
            (Kc₂ Kc₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
            (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2),
            -- the measured sign, and the WHOLE original disk normalization with its handle extension
            signedBeltDiskLaws ξ (normalBlock Γ 0) e₃ negative ell Kb Eb ∧
            -- SAME Fh, and the WHOLE handle extension evaluated at ORIGINAL kappa-three.
            (∀ q, (Fh q).2 = q.2) ∧
            (∀ q, (Ehκ q).2 = q.2) ∧
            (∀ (m : CellBoundary 3) (w : ClosedCell 2),
              Ehκ (cellBoundaryInclusion 3 m, w) =
                (cellBoundaryInclusion 3
                  (Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, w)) ∧
            -- the whole `R.target` disk, and the fixed-cap maps with BOTH whole source-handle extensions
            Metric.closedBall (0:E2) e₂ ⊆ R.target ∧
            referenceCapLaws _ ξ R ell e₂ Kc₂ Kc₃ ∧ wholeHandleCapLaws Kc₂ Kc₃ Ec₂ Ec₃ ∧
            -- the SAME-`W` isotopy: from the identity, `g` preserved, both ends fixed
            Hc 0 = Diffeomorph.refl nativeModel _ ∞ ∧
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)), g (Hc t y) = g y) ∧
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)),
              (y ∈ range (bottom (U:Set P)) ∨ y ∈ range (top (U:Set P))) → Hc t y = y) ∧
            (∃ (a₂ : C(ReferenceOutgoingFace, CappedCylinder (U:Set P)))
                (a₃ : C(ReferenceIncomingFace, CappedCylinder (U:Set P))),
              (∀ (Nn : ClosedCell 2) (y : CellBoundary 3),
                ∃ hκ : Real.sqrt (3*C₂.scales.b/4) • (Nn : E2) ∈ Metric.closedBall (0:E2) (Real.sqrt (3*C₂.scales.b/4)),
                  a₂ (Nn,y) = (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
                    (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn:E2),hκ⟩,Kb.symm y)).val⟩)).val) ∧
              (∀ (m : CellBoundary 3) (w : ClosedCell 2),
                ∃ (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w:E2) ∈
                    Metric.closedBall (0:E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                  (h : C₃.scales.cut.allCellMap ⟨.inl p₃,
                    (Θ₃.symm ((Fh (m,(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w:E2))).1,
                      ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w:E2),hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
                  a₃ (m,w) = Hc 1 (H₂ (L.symm ⟨_,h⟩)).val) ∧
              -- The original attaching square, for EVERY original closed source parameter.
              -- The mE witness is tied pointwise to Ehκ; it is not a fresh favourable parametrization.
              (∀ (m : CellBoundary 3) (w : ClosedCell 2),
                ∃ mE : CellBoundary 3,
                  Ehκ (cellBoundaryInclusion 3 m, w) = (cellBoundaryInclusion 3 mE, w) ∧
                  ∃ (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈
                      Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                    (h : C₃.scales.cut.allCellMap ⟨.inl p₃,
                      (Θ₃.symm (mE, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val⟩ ∈
                        C₃.scales.cut.lowerSet),
                    a₃ (m,w) = Hc 1 (H₂ (L.symm ⟨_,h⟩)).val) ∧
              ∃ Q : (Set.range a₂ ∪ Set.range a₃ : Set (CappedCylinder (U:Set P))) ≃ₜ referenceMarkedFaces,
                (∀ p : ReferenceOutgoingFace,
                  (Q ⟨a₂ p,Or.inl ⟨p,rfl⟩⟩).val =
                    (ReferencePair.φ2 (Ec₂ (p.1,cellBoundaryInclusion 3 p.2)) : StandardPair.Pt)) ∧
                (∀ p : ReferenceIncomingFace,
                  (Q ⟨a₃ p,Or.inr ⟨p,rfl⟩⟩).val =
                    (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1,signedClosedParameter negative p.2)) : StandardPair.Pt)) ∧
                (∃ Nb : Poincare4D.ActualRelativeFaceFootprint.LevelFaceNeighborhood g
                    (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) a₂ a₃ Q,
                  (∃ pb : SameFlowFootprintPullback B₃
                    (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) Nb,
                    (∃ _S : SameLowerAdjunctionFootprint C₂ C₃ H₂ L p₃ Θ₃ Fh
                      (Hc 1).toHomeomorph Ec₃ negative pb,
                      ActualTwoFaceParameter F c₂ p₂ hk2 (Real.sqrt (3*C₂.scales.b/4)) Θ₂ ∧
                      ∃ (e : cellSpace F c₂ (.inl p₂) ≃ₜ StandardHandle 2 3)
                          (A : (range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) : Set (CappedCylinder (U:Set P))) ≃ₜ StandardPair.H2),
                        (∀ q, ∃ q₀ : StandardHandle 2 3,
                          (q₀.1 : E2) = negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val))) ∧
                          (q₀.2 : E3) = posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₂.val))) ∧ e q = Eb q₀) ∧
                        (∀ q, (A ⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val, ⟨q, rfl⟩⟩).val =
                          (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt)) ∧
                        (fun q : cellSpace F c₂ (.inl p₂) => (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt)) ''
                          {q | onFace F c₂ (.inl p₂) q} = StandardPair.H2 ∩ slab StandardPair.Base ∧
                        (∀ q, q ∈ cutFreeFace F c₂ p₂ ↔ ‖((e q).2 : E3)‖ = 1) ∧
                        (∀ (q : cellSpace F c₂ (.inl p₂)) (hq : onFace F c₂ (.inl p₂) q),
                          (H₂ (C₂.scales.cut.lowerCopy (C₂.scales.cut.attaching ⟨⟨.inl p₂,q⟩,hq⟩))).val =
                            (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val ∧
                          (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt).2 = 0) ∧
                        (∀ (Nn : ClosedCell 2) (y : CellBoundary 3)
                            (hκ : Real.sqrt (3*C₂.scales.b/4) • (Nn : E2) ∈ Metric.closedBall (0:E2) (Real.sqrt (3*C₂.scales.b/4))),
                          ∃ hx : (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
                              (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκ⟩, Kb.symm y)).val⟩)).val ∈ range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val),
                            (A ⟨_, hx⟩).val = (ReferencePair.φ2 (Ec₂ (Nn, cellBoundaryInclusion 3 y)) : StandardPair.Pt)) ∧
                        (∀ p : ReferenceOutgoingFace, ∃ hx : a₂ p ∈ range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val),
                          (A ⟨a₂ p, hx⟩).val = (Q ⟨a₂ p, Or.inl ⟨p, rfl⟩⟩).val))))) ∧
            -- EVERY standard attaching point of the ORIGINAL index-three handle, against EVERY closed ORIGINAL
            -- `Θ₂` point `(κ₂ N, Kb⁻¹ y)`: the original incidence IS the fixed reference-face incidence
            ∀ (m : CellBoundary 3) (w : ClosedCell 2),
              ∃ (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                (h : C₃.scales.cut.allCellMap ⟨.inl p₃,
                  (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
                ∀ (Nn : ClosedCell 2) (y : CellBoundary 3),
                  ∃ hκ : Real.sqrt (3*C₂.scales.b/4) • (Nn : E2) ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4)),
                  ((Hc 1 (H₂ (L.symm ⟨_, h⟩)).val =
                      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
                        (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκ⟩, Kb.symm y)).val⟩)).val) ↔
                    ((ReferencePair.φ2 (Ec₂ (Nn, cellBoundaryInclusion 3 y)) : StandardPair.Pt) =
                      (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 m, signedClosedParameter negative w)) :
                        StandardPair.Pt))) := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hmeet⟩ :=
    originalTwoHandleLowerTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, Nb, pb, S, hΘ, ⟨D⟩⟩, hinc⟩ := hmeet y₀ m₀ h₀ ht hU
  obtain ⟨e, A, x1, x2, x3, x4, x5, x6⟩ := expandTwo D
  have key : ∀ (x : CappedCylinder (U:Set P))
      (hx : x ∈ range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val))
      (x' : CappedCylinder (U:Set P))
      (hx' : x' ∈ range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val)),
      x = x' → (A ⟨x, hx⟩).val = (A ⟨x', hx'⟩).val := by
    rintro x hx _ _ rfl
    rfl
  have hout : ∀ p : ReferenceOutgoingFace,
      ∃ hx : a₂ p ∈ range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val),
        (A ⟨a₂ p, hx⟩).val = (Q ⟨a₂ p, Or.inl ⟨p, rfl⟩⟩).val := by
    rintro ⟨Nn, y⟩
    obtain ⟨hκ, ha⟩ := law2 Nn y
    obtain ⟨hx, hv⟩ := x6 Nn y hκ
    have hx2 : a₂ (Nn, y) ∈
        range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) := by
      rw [ha]
      exact hx
    exact ⟨hx2, (key _ hx2 _ hx ha).trans (hv.trans (hQ2 (Nn, y)).symm)⟩
  exact ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, Nb, pb, S, hΘ,
      e, A, x1, x2, x3, x4, x5, x6, hout⟩, hinc⟩

end Poincare4D.ActualTwoHandleLowerGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalTwoHandleLowerTarget, `OriginalTwoHandleLowerFullTarget,
    `OriginalTwoHandleLowerRawConsumer, `TwoHandleLower, `OriginalTwoHandleLower, `GateTwoHandleLower]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateTwoHandleLower
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  unless env.contains `Poincare4D.ActualOriginalTwoHandleLowerProof.originalTwoHandleLowerTarget_holds do
    throwError "Missing original producer"
  unless env.contains `Poincare4D.ActualTwoHandleLowerProof.sameOriginalTwoHandleLowerTarget_holds do
    throwError "Missing helper producer"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
