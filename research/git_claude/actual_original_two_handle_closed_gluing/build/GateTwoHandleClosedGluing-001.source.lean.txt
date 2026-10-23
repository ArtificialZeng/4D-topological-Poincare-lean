import OriginalTwoHandleClosedGluing
import OriginalTwoHandleClosedGluingRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-ORIGINAL-TWO-HANDLE-CLOSED-GLUING (contract integration `8176e4fd8`,
spec codex-desk `06fc2753c`).

It audits ALL declarations, including private and generated ones, of the owned modules:
- the byte-identical frozen copies `OriginalTwoHandleClosedGluingTarget` and `OriginalTwoHandleClosedGluingRaw`;
- the proofs `ClosedGluing` and `OriginalTwoHandleClosedGluing`;
- this gate.

No old bank is rebuilt and no old gate is repeated. Axiom collection is TRANSITIVE, so every supplier declaration
used is covered. The audit runs at the END of this file. It THROWS on a nonstandard axiom dependency, an owned axiom,
or an unsafe/partial/implementedBy declaration.

**The leaf and the full target are proved; the REAL producer is compiled against the FROZEN raw consumer**
(`@exactOriginalTwoHandleClosedGluingRaw originalTwoHandleClosedGluingTarget_holds`).

Consumers:
- `retains_original_two_handle_overlap`: the new target projects back to `originalTwoHandleOverlapTarget`.
- `originalTwoHandleClosedGluing_consumer`: spliced from the FROZEN full target. Its ONLY change is that the bare
  `closedWholeCellFaceConclusion …` becomes its LITERAL content, plus two DERIVED conjuncts:
  - the glued chart sends the WHOLE original cell ONTO the WHOLE fixed reference `H2`;
  - it sends every original incoming point to its fixed `φ3 (Ec₃ (m, ±w))` mark.
  It holds on the SAME telescope, at EVERY transverse meeting, UNDER the explicit N5 premise (stated, never
  produced).

It does NOT claim any OPEN-overlap equality, whole three-handle or global lower comparison, vertical/corner/support
extension, or cancellation. Geometric cancellation remains conditional on N5. -/

#print axioms Poincare4D.ActualTwoHandleClosedGluingProof.compactClosedGluingLeaf_holds
#print axioms Poincare4D.ActualOriginalTwoHandleClosedGluingProof.originalTwoHandleClosedGluingTarget_holds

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

namespace Poincare4D.ActualTwoHandleClosedGluingGate
open Poincare4D.ActualReferenceRelativeAdjunction Poincare4D.ActualSameFlowFiveDPullback
open Poincare4D.ActualRelativeFaceFootprint Poincare4D.ActualSameFlowLowerAdjunctionSpec
open Poincare4D.ActualLowerAdjunctionNext Poincare4D.ActualTwoHandleClosedGluingNext
open Poincare4D.ActualTwoHandleClosedGluingProof (compactClosedGluingLeaf_holds)
open Poincare4D.ActualOriginalTwoHandleClosedGluingProof (originalTwoHandleClosedGluingTarget_holds)

example : compactClosedGluingLeafTarget := compactClosedGluingLeaf_holds
example : originalTwoHandleClosedGluingTarget := originalTwoHandleClosedGluingTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @Poincare4D.ActualTwoHandleClosedGluingNext.exactOriginalTwoHandleClosedGluingRaw
  originalTwoHandleClosedGluingTarget_holds

/-- The new original target projects back to the previous one: only the closed gluing is dropped. -/
theorem retains_original_two_handle_overlap :
    Poincare4D.ActualOriginalTwoHandleOverlapNext.originalTwoHandleOverlapTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hmeet⟩ :=
    originalTwoHandleClosedGluingTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, Nb, pb, S, hΘ, Dtwo, hTop, hInc, -⟩, hinc⟩ :=
    hmeet y₀ m₀ h₀ ht hU
  exact ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, Nb, pb, S, hΘ, Dtwo, hTop, hInc⟩, hinc⟩

set_option maxHeartbeats 4000000 in
/-- The original-data expanded consumer (see the module docstring). -/
theorem originalTwoHandleClosedGluing_consumer :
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
                      (∃ Dtwo : OriginalTwoHandleLowerData C₂ H₂ p₂ hk2 Θ₂ Kb Eb Ec₂,
                        (∀ q : cellSpace F c₂ (.inl p₂),
                          g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val =
                              c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ↔
                            q ∈ cutFreeFace F c₂ p₂) ∧
                        (∀ (q : cellSpace F c₂ (.inl p₂)) (m : CellBoundary 3) (w : ClosedCell 2),
                          (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val = a₃ (m,w) ↔
                            (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q)) : StandardPair.Pt) =
                              (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 m,
                                signedClosedParameter negative w)) : StandardPair.Pt)) ∧
                        IsCompact (range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) ∪ range a₃) ∧
                        ∃ Gl : (range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) ∪ range a₃ : Set (CappedCylinder (U:Set P))) ≃ₜ
                            (StandardPair.H2 ∪ referenceMarkedFaces : Set StandardPair.Pt),
                          (∀ q : cellSpace F c₂ (.inl p₂), (Gl ⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val, Or.inl ⟨q, rfl⟩⟩).val =
                            (Dtwo.actualCellEquiv ⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val, ⟨q, rfl⟩⟩).val) ∧
                          (∀ w : ReferenceIncomingFace,
                            (Gl ⟨a₃ w, Or.inr ⟨w, rfl⟩⟩).val = (Q ⟨a₃ w, Or.inr ⟨w, rfl⟩⟩).val) ∧
                          (∀ x : (range a₂ ∪ range a₃ : Set (CappedCylinder (U:Set P))),
                            ∃ hx : x.val ∈ range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) ∪ range a₃, (Gl ⟨x.val, hx⟩).val = (Q x).val) ∧
                          -- DERIVED: the WHOLE original cell fills the WHOLE fixed reference `H2`
                          (∀ y : StandardPair.H2, ∃ q : cellSpace F c₂ (.inl p₂), (Gl ⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val, Or.inl ⟨q, rfl⟩⟩).val = y.val) ∧
                          -- DERIVED: every original incoming point goes to its fixed `φ3` mark
                          (∀ w : ReferenceIncomingFace, (Gl ⟨a₃ w, Or.inr ⟨w, rfl⟩⟩).val =
                            (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 w.1, signedClosedParameter negative w.2)) :
                              StandardPair.Pt))))))) ∧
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
    originalTwoHandleClosedGluingTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, Nb, pb, S, hΘ, Dtwo, hTop, hInc, hglue⟩, hinc⟩ :=
    hmeet y₀ m₀ h₀ ht hU
  obtain ⟨hK, Gl, g1, g2, g3⟩ := hglue
  have d1 : ∀ y : StandardPair.H2, ∃ q : cellSpace F c₂ (.inl p₂),
      (Gl ⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val, Or.inl ⟨q, rfl⟩⟩).val = y.val := by
    intro y
    obtain ⟨q, hq⟩ := (Dtwo.actualCellEquiv.symm y).property
    have he : (⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val, ⟨q, rfl⟩⟩ :
        (range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val) :
          Set (CappedCylinder (U:Set P)))) = Dtwo.actualCellEquiv.symm y := Subtype.ext hq
    exact ⟨q, (g1 q).trans ((congrArg (fun z => (Dtwo.actualCellEquiv z).val) he).trans
      (congrArg Subtype.val (Dtwo.actualCellEquiv.apply_symm_apply y)))⟩
  exact ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, Nb, pb, S, hΘ, Dtwo, hTop, hInc,
      hK, Gl, g1, g2, g3, d1, fun w => (g2 w).trans (hQ3 w)⟩, hinc⟩

end Poincare4D.ActualTwoHandleClosedGluingGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalTwoHandleClosedGluingTarget, `OriginalTwoHandleClosedGluingRaw, `ClosedGluing,
    `OriginalTwoHandleClosedGluing, `GateTwoHandleClosedGluing]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateTwoHandleClosedGluing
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
  unless env.contains `Poincare4D.ActualOriginalTwoHandleClosedGluingProof.originalTwoHandleClosedGluingTarget_holds do
    throwError "Missing original producer"
  unless env.contains `Poincare4D.ActualTwoHandleClosedGluingProof.compactClosedGluingLeaf_holds do
    throwError "Missing leaf producer"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
