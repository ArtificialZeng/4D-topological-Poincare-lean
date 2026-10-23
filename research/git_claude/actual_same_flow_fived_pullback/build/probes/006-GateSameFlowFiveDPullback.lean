import OriginalFiveDPullback
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-SAME-FLOW-FIVED-PULLBACK (contract integration `5c24db8e6`, spec
codex-desk `f9d6208ca`).

It audits ALL declarations, including private and generated ones, of the owned modules:
- the byte-identical target copies `SameFlowFiveDPullbackTarget` and `OriginalFiveDPullbackTarget`;
- the proofs `SameFlowPullback` and `OriginalFiveDPullback`;
- this gate.

No old bank is rebuilt and no old gate is repeated. Axiom collection is TRANSITIVE, so every supplier declaration
used is covered. The audit runs at the END of this file. It THROWS on a nonstandard axiom dependency, an owned axiom,
or an unsafe/partial/implementedBy declaration.

Two expanded raw consumers USE the proved targets.
- `sameFlow_consumer` (generic). For the SAME supplied `B3`/`Nb`:
  - the open actual collar image is a FIVE-dimensional neighbourhood in `W` of EVERY point of the whole actual
    union;
  - the actual collar is two-sided: `g ≤ s ↔ τ ≤ 0`;
  - its level slice `g = s` is exactly time `0`;
  - the ambient conjugation carries the actual side `g ≤ s` to the model lower region.
- `originalFiveDPullback_consumer`. On the whole original telescope, at EVERY transverse meeting, UNDER the explicit
  N5 premise (stated, never produced), it gives everything in the frozen original target, and for the SAME internal
  `B₃` and SAME `Nb`:
  - the WHOLE actual union lies in the open actual collar image;
  - EVERY `a₂ (N, y)` goes to the literal mark `φ2 (Ec₂ (N, y))` and EVERY `a₃ (m, w)` to `φ3 (Ec₃ (m, ±w))`
    under the ambient homeomorphism;
  - every point of the actual collar image lies in the original band `(lo₃, hi₃)`, with `g ≤ s ↔` the model lower
    region.

Geometric cancellation remains conditional on N5. Neither a global adjunction nor a cancellation is claimed. -/

#print axioms Poincare4D.ActualSameFlowFiveDPullbackProof.sameFlowFiveDPullbackTarget_holds
#print axioms Poincare4D.ActualOriginalFiveDPullbackProof.originalFiveDPullbackTarget_holds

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

namespace Poincare4D.ActualSameFlowFiveDPullbackGate
open Poincare4D.ActualReferenceRelativeAdjunction Poincare4D.ActualSameFlowFiveDPullback
open Poincare4D.ActualOriginalFiveDPullback
open Poincare4D.ActualSameFlowFiveDPullbackProof (sameFlowFiveDPullbackTarget_holds)
open Poincare4D.ActualOriginalFiveDPullbackProof (originalFiveDPullbackTarget_holds)

example : sameFlowFiveDPullbackTarget := sameFlowFiveDPullbackTarget_holds
example : originalFiveDPullbackTarget := originalFiveDPullbackTarget_holds

set_option maxHeartbeats 1600000 in
/-- The generic expanded consumer (see the module docstring). -/
theorem sameFlow_consumer
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ} {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ}
    {R3 : RegularBand U g lo hi} (B3 : RegularLevelSmoothTransport.SmoothTransportFamily U g hg lo hi R3) (s : ℝ)
    (hlo : lo < s) (hhi : s < hi)
    (a₂ : C(ReferenceOutgoingFace, CappedCylinder (U : Set P)))
    (a₃ : C(ReferenceIncomingFace, CappedCylinder (U : Set P)))
    (Q : (Set.range a₂ ∪ Set.range a₃ : Set (CappedCylinder (U : Set P))) ≃ₜ referenceMarkedFaces)
    (Nb : Poincare4D.ActualRelativeFaceFootprint.LevelFaceNeighborhood g s a₂ a₃ Q) :
    ∃ pb : SameFlowFootprintPullback B3 s Nb,
      (∀ x : (Set.range a₂ ∪ Set.range a₃ : Set (CappedCylinder (U : Set P))),
        (pb.actualOpen : Set (CappedCylinder (U : Set P))) ∈ 𝓝 x.val) ∧
      (∀ p : (Ioo (-pb.epsilon) pb.epsilon : Set ℝ) × pb.omega, g (pb.actualCollar p).val ≤ s ↔ p.1.val ≤ 0) ∧
      (∀ p : (Ioo (-pb.epsilon) pb.epsilon : Set ℝ) × pb.omega, g (pb.actualCollar p).val = s ↔ p.1.val = 0) ∧
      (∀ p : (Ioo (-pb.epsilon) pb.epsilon : Set ℝ) × pb.omega,
        (pb.equiv (pb.actualCollar p)).val ∈ Poincare4D.ActualModelFiveDCollar.modelLowerRegion ↔
          g (pb.actualCollar p).val ≤ s) := by
  obtain ⟨pb⟩ := sameFlowFiveDPullbackTarget_holds B3 s hlo hhi a₂ a₃ Q Nb
  refine ⟨pb, fun x => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · obtain ⟨hx, _⟩ := pb.whole_original_marks x
    exact pb.actualOpen.isOpen.mem_nhds hx
  · rw [pb.actual_height]; constructor <;> intro h <;> linarith
  · rw [pb.actual_height]; constructor <;> intro h <;> linarith
  · rw [pb.same_parameter_square, pb.model_side, pb.actual_height]
    constructor <;> intro h <;> linarith

set_option maxHeartbeats 4000000 in
/-- The original-data expanded consumer (see the module docstring). -/
theorem originalFiveDPullback_consumer :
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
                  ∃ pb : SameFlowFootprintPullback B₃
                    (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) Nb,
                    (Set.range a₂ ∪ Set.range a₃) ⊆ (pb.actualOpen : Set (CappedCylinder (U:Set P))) ∧
                    (∀ p : ReferenceOutgoingFace, ∃ h : a₂ p ∈ (pb.actualOpen : Set (CappedCylinder (U:Set P))),
                      (pb.equiv ⟨a₂ p, h⟩).val =
                        (ReferencePair.φ2 (Ec₂ (p.1, cellBoundaryInclusion 3 p.2)) : StandardPair.Pt)) ∧
                    (∀ p : ReferenceIncomingFace, ∃ h : a₃ p ∈ (pb.actualOpen : Set (CappedCylinder (U:Set P))),
                      (pb.equiv ⟨a₃ p, h⟩).val =
                        (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1, signedClosedParameter negative p.2)) :
                          StandardPair.Pt)) ∧
                    (∀ y : pb.actualOpen, g y.val ∈ Ioo lo₃ hi₃ ∧
                      (g y.val ≤ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ↔
                        (pb.equiv y).val ∈ Poincare4D.ActualModelFiveDCollar.modelLowerRegion)))) ∧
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
    originalFiveDPullbackTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', hfaces, hinc⟩ := hmeet y₀ m₀ h₀ ht hU
  obtain ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, Nb, ⟨pb⟩⟩ := hfaces
  have hmark2 : ∀ p : ReferenceOutgoingFace, ∃ h : a₂ p ∈ (pb.actualOpen : Set (CappedCylinder (U:Set P))),
      (pb.equiv ⟨a₂ p, h⟩).val =
        (ReferencePair.φ2 (Ec₂ (p.1, cellBoundaryInclusion 3 p.2)) : StandardPair.Pt) := by
    intro p
    obtain ⟨hx, hv⟩ := pb.whole_original_marks ⟨a₂ p, Or.inl ⟨p, rfl⟩⟩
    exact ⟨hx, hv.trans (hQ2 p)⟩
  have hmark3 : ∀ p : ReferenceIncomingFace, ∃ h : a₃ p ∈ (pb.actualOpen : Set (CappedCylinder (U:Set P))),
      (pb.equiv ⟨a₃ p, h⟩).val =
        (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1, signedClosedParameter negative p.2)) :
          StandardPair.Pt) := by
    intro p
    obtain ⟨hx, hv⟩ := pb.whole_original_marks ⟨a₃ p, Or.inr ⟨p, rfl⟩⟩
    exact ⟨hx, hv.trans (hQ3 p)⟩
  have hunion : (Set.range a₂ ∪ Set.range a₃) ⊆ (pb.actualOpen : Set (CappedCylinder (U:Set P))) := by
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact (hmark2 p).1
    · exact (hmark3 p).1
  exact ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, Nb, pb, hunion, hmark2, hmark3,
      fun y => ⟨pb.actual_in_band y, pb.lower_iff y⟩⟩, hinc⟩

end Poincare4D.ActualSameFlowFiveDPullbackGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SameFlowFiveDPullbackTarget, `OriginalFiveDPullbackTarget, `SameFlowPullback,
    `OriginalFiveDPullback, `GateSameFlowFiveDPullback]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateSameFlowFiveDPullback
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
  unless env.contains `Poincare4D.ActualOriginalFiveDPullbackProof.originalFiveDPullbackTarget_holds do
    throwError "Missing original producer"
  unless env.contains `Poincare4D.ActualSameFlowFiveDPullbackProof.sameFlowFiveDPullbackTarget_holds do
    throwError "Missing helper producer"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
