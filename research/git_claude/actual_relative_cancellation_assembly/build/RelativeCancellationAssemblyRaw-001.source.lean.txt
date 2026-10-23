import RelativeCancellationAssemblyTarget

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


namespace Poincare4D.ActualRelativeCancellationAssemblyNext
open Poincare4D.ActualMovedWholeThreeHandleNext (OriginalThreeHandleData)
open Poincare4D.ActualReferenceRelativeAdjunction
open Poincare4D.ActualSameFlowFiveDPullback
open Poincare4D.ActualSameFlowLowerAdjunctionSpec
open Poincare4D.ActualLowerAdjunctionNext
open Poincare4D.ActualTwoHandleClosedGluingNext (closedWholeCellFaceConclusion)
open Poincare4D.ActualTwoCriticalComposition Poincare4D.ActualFreeFaceLevelIsotopy

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : relativeCancellationAssemblyTarget) :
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
      -- the SAME band flow `B₃`: the collar transport and the given-isotopy realization below use it
      (B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃)
      (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
      (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
      (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
      (hs : (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ∈ Icc lo₃ hi₃) (ε₃ : ℝ)
      (Φ : AdjunctionSpace C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ≃ₜ DifferentialGeometry.Topology.Morse.SublevelSpace g (c₃ + C₃.scales.b/4)),
      -- RETAINED (exported, never assumed): the ORIGINAL incoming parameter `Θ₃`, forward and inverse
      (∀ q : incomingFace F c₃ p₃,
        ((Θ₃ q).1 : EuclideanSpace ℝ (Fin 3)) =
            negTransport3 hk3 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) ∧
          ((Θ₃ q).2 : EuclideanSpace ℝ (Fin (5-3))) =
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
              posTransport3 hk3 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))) ∧
      (∀ w, ((Θ₃.symm w).val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) =
            (negTransport3 hk3).symm (w.1 : EuclideanSpace ℝ (Fin 3)) ∧
          ((Θ₃.symm w).val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val))) =
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)⁻¹ •
              (posTransport3 hk3).symm (w.2 : EuclideanSpace ℝ (Fin (5-3)))) ∧
      -- RETAINED: the SAME collar placement, and the explicit `H₂ ∘ L⁻¹` collar transport through `B₃`
      0 < ε₃ ∧ lo₃ < c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ ∧ c₃ - C₃.scales.cut.δ < hi₃ ∧
      (∀ y, (H₂ (L.symm y)).val = B₃.dynamics.flow y.val (g y.val -
        collarDrop (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ε₃ (c₃ - C₃.scales.cut.δ) (g y.val))) ∧
      -- RETAINED (LB-2; exported from the SAME strong-N3 call, never assumed): the SAME `H₂` keeps the physical
      -- ends exactly as `C₂.homeo` does, and is the identity on the deep part of the ORIGINAL `C₂` lower set
      (∀ z, ((H₂ z).val ∈ range (bottom (U:Set P)) ↔ (C₂.homeo z).val ∈ range (bottom (U:Set P))) ∧
        ((H₂ z).val ∈ range (top (U:Set P)) ↔ (C₂.homeo z).val ∈ range (top (U:Set P)))) ∧
      (∀ x : C₂.scales.cut.lowerSet, g x.val ≤ c₂ - C₂.scales.b → (H₂ (C₂.scales.cut.lowerCopy x)).val = x.val) ∧
      -- RETAINED: the iterated adjunction `Φ` onto the SAME upper sublevel, through `L` and `C₃.homeo`
      (∀ b : C₃.scales.cut.cells, Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) b) = C₃.homeo (C₃.scales.cut.cellCopy b)) ∧
      (∀ z : C₂.scales.cut.adjunction, Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching) z) = C₃.homeo (C₃.scales.cut.lowerCopy (L z))) ∧
      (letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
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
          -- the end map of a TOPOLOGICAL Whitney move of the 3-handle attaching sphere in the level (supplied by D)
          ∀ ψ : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₜ FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
            -- compact support
            (∃ K : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)), IsCompact K ∧ ∀ x, x ∉ K → ψ x = x) →
            -- the physical ends are fixed
            (∀ x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
              (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → ψ x = x) →
            -- a neighbourhood of the kept meeting point is fixed
            (∃ O : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)), IsOpen O ∧ (Ts (⟨0, h0⟩, m₀)).val ∈ O ∧ ∀ x ∈ O, ψ x = x) →
            -- the geometric singleton for the MOVED sphere against the ORIGINAL belt sphere (replaces N5 on Ts)
            (∀ y m : CellBoundary 3, normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2)) (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y =
              ψ (Ts (⟨0, h0⟩, m)).val → y = y₀ ∧ m = m₀) →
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
            (Hc : ℝ → (CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P)))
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
            -- the SAME-`W` straightening family (homeomorphisms): from the identity, `g` preserved, both ends fixed
            Hc 0 = Homeomorph.refl _ ∧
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
                      ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w:E2),hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet)
                  (hlev : g (H₂ (L.symm ⟨_,h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
                  a₃ (m,w) = Hc 1 ((ψ ⟨(H₂ (L.symm ⟨_,h⟩)).val, hlev⟩).val)) ∧
              -- The attaching square of the MOVED face, for EVERY original closed source parameter.
              -- The mE witness is tied pointwise to Ehκ; it is not a fresh favourable parametrization.
              (∀ (m : CellBoundary 3) (w : ClosedCell 2),
                ∃ mE : CellBoundary 3,
                  Ehκ (cellBoundaryInclusion 3 m, w) = (cellBoundaryInclusion 3 mE, w) ∧
                  ∃ (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈
                      Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                    (h : C₃.scales.cut.allCellMap ⟨.inl p₃,
                      (Θ₃.symm (mE, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val⟩ ∈
                        C₃.scales.cut.lowerSet)
                    (hlev : g (H₂ (L.symm ⟨_,h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
                    a₃ (m,w) = Hc 1 ((ψ ⟨(H₂ (L.symm ⟨_,h⟩)).val, hlev⟩).val)) ∧
              ∃ Q : (Set.range a₂ ∪ Set.range a₃ : Set (CappedCylinder (U:Set P))) ≃ₜ referenceMarkedFaces,
                (∀ p : ReferenceOutgoingFace,
                  (Q ⟨a₂ p,Or.inl ⟨p,rfl⟩⟩).val =
                    (ReferencePair.φ2 (Ec₂ (p.1,cellBoundaryInclusion 3 p.2)) : StandardPair.Pt)) ∧
                (∀ p : ReferenceIncomingFace,
                  (Q ⟨a₃ p,Or.inr ⟨p,rfl⟩⟩).val =
                    (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1,signedClosedParameter negative p.2)) : StandardPair.Pt)) ∧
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
                        closedWholeCellFaceConclusion
                          (fun q : cellSpace F c₂ (.inl p₂) =>
                            (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val)
                          Dtwo.actualCellEquiv a₂ a₃ Q ∧
                        -- NEW: the WHOLE ORIGINAL index-three handle, marked by the SAME `Θ₃`, `Fh`, `Ehκ`, sign, `Ec₃`
                        ∃ Dthree : OriginalThreeHandleData C₃ p₃ hk3 Θ₃ Fh Ehκ negative Ec₃,
                          -- the WHOLE attaching square: the whole-cell chart IS the face chart `Q` at EVERY moved
                          -- original attaching point
                          (∀ (m : CellBoundary 3) (w : ClosedCell 2)
                              (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
                            (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val)) : StandardPair.Pt) =
                              (Q ⟨a₃ (m,w), Or.inr ⟨(m,w), rfl⟩⟩).val) ∧
                          -- the actual adjunction/base square through the SAME `C₃`, `L`, `H₂`, `B₃`, `Φ`
                          (∀ (q : cellSpace F c₃ (.inl p₃)) (hq : onFace F c₃ (.inl p₃) q),
                            (C₃.scales.cut.attaching ⟨⟨.inl p₃, q⟩, hq⟩).val = C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩ ∧
                            (H₂ (L.symm (C₃.scales.cut.attaching ⟨⟨.inl p₃, q⟩, hq⟩))).val =
                              B₃.dynamics.flow (C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩)
                                (g (C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩) -
                                  collarDrop (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ε₃ (c₃ - C₃.scales.cut.δ)
                                    (g (C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩))) ∧
                            Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ⟨.inl p₃, q⟩) =
                              C₃.homeo (C₃.scales.cut.lowerCopy (C₃.scales.cut.attaching ⟨⟨.inl p₃, q⟩, hq⟩))) ∧
                          -- NEW (LB-1): the literal LOWER attaching configuration in the ORIGINAL `C₂` lower set.
                          -- It needs no `Ψ`, and has ONE explicit premise on the ORIGINAL data: `p₂` is the ONLY cell
                          -- attached at `c₂`.
                          ((∀ i : Index F c₂, i = Sum.inl p₂) →
                            ∃ y₃ : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base} → C₂.scales.cut.lowerSet,
                              -- every slab-side moved attaching point IS a `C₂` lower copy of the literal point `y₃ q`
                              (∀ (q : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base}) (m : CellBoundary 3) (w : ClosedCell 2)
                                  (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
                                (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val = q.val →
                                  (H₂ (C₂.scales.cut.lowerCopy (y₃ q))).val = a₃ (m,w)) ∧
                              -- the two literal pieces meet EXACTLY along the model incidence
                              (∀ (q : {q : cellSpace F c₂ (.inl p₂) // onFace F c₂ (.inl p₂) q}) (q₃ : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base}),
                                (C₂.scales.cut.attaching ⟨⟨.inl p₂, q.val⟩, q.property⟩).val = (y₃ q₃).val ↔
                                  (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q.val)) : StandardPair.Pt) =
                                    (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q₃.val)) : StandardPair.Pt)) ∧
                              -- the CLOSED lower attaching configuration of the ORIGINAL `W`, onto `(H2 ∪ H3) ∩ slab`
                              ∃ Gl : (range (fun q : {q : cellSpace F c₂ (.inl p₂) // onFace F c₂ (.inl p₂) q} => (C₂.scales.cut.attaching ⟨⟨.inl p₂, q.val⟩, q.property⟩).val) ∪
                                  range (fun q : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base} => (y₃ q).val) : Set (CappedCylinder (U:Set P))) ≃ₜ
                                  ((StandardPair.H2 ∪ StandardPair.H3) ∩ slab StandardPair.Base : Set StandardPair.Pt),
                                (∀ q : {q : cellSpace F c₂ (.inl p₂) // onFace F c₂ (.inl p₂) q},
                                  (Gl ⟨(C₂.scales.cut.attaching ⟨⟨.inl p₂, q.val⟩, q.property⟩).val, Or.inl ⟨q, rfl⟩⟩).val =
                                    (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q.val)) : StandardPair.Pt)) ∧
                                (∀ q : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base},
                                  (Gl ⟨(y₃ q).val, Or.inr ⟨q, rfl⟩⟩).val =
                                    (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q.val)) : StandardPair.Pt)) ∧
                                -- NEW (LB-2): the LOWER BLOCK. ONE further explicit premise on the ORIGINAL data: the
                                -- window of width `η₂` below `c₂` is regular for `g`, `f₀` and `f₁`.
                                (AdjacentGap U g f₀ f₁ (c₂ - η₂) c₂ →
                                  -- both literal pieces of `Lconf` lie on the TOP level `c₂ − δ₂` of the ORIGINAL lower set
                                  (∀ q : {q : cellSpace F c₂ (.inl p₂) // onFace F c₂ (.inl p₂) q}, g (C₂.scales.cut.attaching ⟨⟨.inl p₂, q.val⟩, q.property⟩).val = c₂ - C₂.scales.cut.δ) ∧
                                  (∀ q : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base}, g (y₃ q).val = c₂ - C₂.scales.cut.δ) ∧
                                  -- the literal downward collar of `Lconf` along ONE produced ORIGINAL band flow `B`
                                  ∃ (lo hi : ℝ) (R : RegularBand U g lo hi) (B : SmoothTransportFamily U g A₀.smooth lo hi R)
                                    (εL : ℝ) (Zlow : Set (CappedCylinder (U:Set P))) (Ψlow : Zlow ≃ₜ ({p : StandardPair.Pt | p ∈ slab StandardPair.Base ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2} : Set StandardPair.Pt)),
                                    c₂ - η₂ < lo ∧ lo = c₂ - C₂.scales.cut.δ - εL ∧ 0 < εL ∧ hi = c₂ - C₂.scales.cut.δ + εL ∧ hi < c₂ ∧
                                    Zlow ⊆ C₂.scales.cut.lowerSet ∧ IsCompact Zlow ∧
                                    (∀ x ∈ Zlow, x ∉ range (bottom (U:Set P)) ∧ x ∉ range (top (U:Set P))) ∧
                                    -- the level law: `Ψlow`'s height is the ORIGINAL Morse level
                                    (∀ x : Zlow, g x.val = c₂ - C₂.scales.cut.δ + εL * (Ψlow x).val.2) ∧
                                    -- explicit: the flow line of `B` from `y ∈ Lconf` goes to (base of `Gl y`, `−τ/εL`)
                                    (∀ (y : CappedCylinder (U:Set P)) (hy : y ∈ (range (fun q : {q : cellSpace F c₂ (.inl p₂) // onFace F c₂ (.inl p₂) q} => (C₂.scales.cut.attaching ⟨⟨.inl p₂, q.val⟩, q.property⟩).val) ∪
                                  range (fun q : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base} => (y₃ q).val) : Set (CappedCylinder (U:Set P)))) (τ : ℝ), τ ∈ Icc 0 εL →
                                      ∃ h : B.dynamics.flow y τ ∈ Zlow, (Ψlow ⟨_, h⟩).val = ((Gl ⟨y, hy⟩).val.1, -τ / εL)) ∧
                                    -- `Ψlow` EXTENDS LB-1's `Gl`
                                    (∀ (y : CappedCylinder (U:Set P)) (hy : y ∈ (range (fun q : {q : cellSpace F c₂ (.inl p₂) // onFace F c₂ (.inl p₂) q} => (C₂.scales.cut.attaching ⟨⟨.inl p₂, q.val⟩, q.property⟩).val) ∪
                                  range (fun q : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base} => (y₃ q).val) : Set (CappedCylinder (U:Set P)))),
                                      ∃ h : y ∈ Zlow, (Ψlow ⟨y, h⟩).val = (Gl ⟨y, hy⟩).val) ∧
                                    -- frontier: the part over the OPEN box is OPEN in the ORIGINAL lower set
                                    ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧ ∀ x : CappedCylinder (U:Set P),
                                      (x ∈ O ∧ g x ≤ c₂ - C₂.scales.cut.δ) ↔
                                        ∃ h : x ∈ Zlow, -1 < (Ψlow ⟨x, h⟩).val.2 ∧ ‖(Ψlow ⟨x, h⟩).val.1.1‖ < 2 ∧
                                          ‖(Ψlow ⟨x, h⟩).val.1.2‖ < 2)) ∧
                          -- the ACTUAL moved-`W` realization, ONLY from a GIVEN level isotopy `Ψ` of `ψ`
                          -- (the later Whitney output; never inferred from `ψ`)
                          ∀ Ψ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₜ FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
                            Ψ 0 = Homeomorph.refl _ → Ψ 1 = ψ →
                            Continuous (fun z : ℝ × FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) => Ψ z.1 z.2) →
                            Continuous (fun z : ℝ × FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) => (Ψ z.1).symm z.2) →
                            (∃ K : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)), IsCompact K ∧
                              (∀ x ∈ K, x.val ∉ range (bottom (U:Set P)) ∧ x.val ∉ range (top (U:Set P))) ∧
                              ∀ (t : ℝ) (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)), x ∉ K → Ψ t x = x) →
                            ∃ (M : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P))
                              (Mres : ({x | g x ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2} : Set (CappedCylinder (U:Set P))) ≃ₜ
                                ({x | g x ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2} : Set (CappedCylinder (U:Set P)))),
                              (∀ y : CappedCylinder (U:Set P), g (M y) = g y) ∧
                              (∀ y : CappedCylinder (U:Set P), (y ∈ range (bottom (U:Set P)) ∨ y ∈ range (top (U:Set P))) → M y = y) ∧
                              (∀ z, (Mres z).val = M z.val) ∧
                              -- `M` realizes `Hc 1 ∘ ψ` on the level (not `Hc 1` alone, not `ψ` alone)
                              (∀ x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), M x.val = Hc 1 (ψ x).val) ∧
                              -- `M` is LOCAL: the identity off ONE compact set strictly inside the `B₃` collar band
                              (∃ Z : Set (CappedCylinder (U:Set P)), IsCompact Z ∧ (∀ y, y ∉ Z → M y = y ∧ M.symm y = y) ∧
                                ∀ y ∈ Z, c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ < g y ∧ g y < c₃ - C₃.scales.cut.δ) ∧
                              ∃ Φψ : AdjunctionSpace C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ≃ₜ DifferentialGeometry.Topology.Morse.SublevelSpace g (c₃ + C₃.scales.b/4),
                                -- the changed lower identification: cells kept, lower points through `H₂⁻¹ ∘ M ∘ H₂`
                                (∀ b : C₃.scales.cut.cells, Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) b) = Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) b)) ∧
                                (∀ z : C₂.scales.cut.adjunction,
                                  Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) z) = Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching) ((H₂.trans (Mres.trans H₂.symm)).symm z))) ∧
                                -- the ORIGINAL three-cell is attached along T1's MOVED face
                                (∀ (m : CellBoundary 3) (w : ClosedCell 2)
                                    (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
                                  (H₂ (((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨⟨.inl p₃, (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val⟩,
                                    (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).property⟩)).val = a₃ (m,w)) ∧
                                -- the CLOSED union in the actual `W` of the WHOLE original 2-cell and 3-cell AS PLACED BY
                                -- `Φψ`: the 3-cell keeps its `Φ` position; the 2-cell is displaced by `M⁻¹` on `M`'s carrier
                                ∃ G : (range (fun q : cellSpace F c₂ (.inl p₂) =>
                                      (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val) ∪
                                    range (fun q : cellSpace F c₃ (.inl p₃) =>
                                      (Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨.inl p₃, q⟩)).val) : Set (CappedCylinder (U:Set P))) ≃ₜ
                                    (StandardPair.H2 ∪ StandardPair.H3 : Set StandardPair.Pt),
                                  (∀ q : cellSpace F c₂ (.inl p₂),
                                    (G ⟨(Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val,
                                      Or.inl ⟨q, rfl⟩⟩).val =
                                      (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q)) : StandardPair.Pt)) ∧
                                  (∀ q : cellSpace F c₃ (.inl p₃),
                                    (G ⟨(Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨.inl p₃, q⟩)).val, Or.inr ⟨q, rfl⟩⟩).val =
                                      (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt)) ∧
                                  -- NEW (BOX CHART). The SAME `Φψ` PLACES the lower block: `jlow x = Φψ (lower₃ (C₂.lowerCopy x))`. For the
                                  -- lower block of the SAME LB-1/LB-2 conjunct — EVERY `y₃`, `Gl`, `Zlow`, `Ψlow` with LB-2's own laws, the produced
                                  -- ones in particular — `Z = jlow (Zlow) ∪ j₂ ∪ j₃` (`j₂`, `j₃` = `G`'s two source maps) is charted onto
                                  -- `BOX ∪ H2 ∪ H3` on EVERY complete original parameter.
                                  ((∀ i : Index F c₂, i = Sum.inl p₂) → AdjacentGap U g f₀ f₁ (c₂ - η₂) c₂ →
                                    ∃ y₃ : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base} → C₂.scales.cut.lowerSet,
                                    (∀ (q : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base}) (m : CellBoundary 3) (w : ClosedCell 2)
                                  (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
                                (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val = q.val →
                                  (H₂ (C₂.scales.cut.lowerCopy (y₃ q))).val = a₃ (m,w)) ∧
                                    ∃ Gl : (range (fun q : {q : cellSpace F c₂ (.inl p₂) // onFace F c₂ (.inl p₂) q} => (C₂.scales.cut.attaching ⟨⟨.inl p₂, q.val⟩, q.property⟩).val) ∪
                                  range (fun q : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base} => (y₃ q).val) : Set (CappedCylinder (U:Set P))) ≃ₜ
                                  ((StandardPair.H2 ∪ StandardPair.H3) ∩ slab StandardPair.Base : Set StandardPair.Pt),
                                    (∀ q : {q : cellSpace F c₂ (.inl p₂) // onFace F c₂ (.inl p₂) q},
                                  (Gl ⟨(C₂.scales.cut.attaching ⟨⟨.inl p₂, q.val⟩, q.property⟩).val, Or.inl ⟨q, rfl⟩⟩).val =
                                    (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q.val)) : StandardPair.Pt)) ∧
                                    (∀ q : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base},
                                  (Gl ⟨(y₃ q).val, Or.inr ⟨q, rfl⟩⟩).val =
                                    (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q.val)) : StandardPair.Pt)) ∧
                                    ∃ (Zlow : Set (CappedCylinder (U:Set P))) (Ψlow : Zlow ≃ₜ ({p : StandardPair.Pt | p ∈ slab StandardPair.Base ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2} : Set StandardPair.Pt))
                                      (hZlow : Zlow ⊆ C₂.scales.cut.lowerSet),
                                    (∀ (y : CappedCylinder (U:Set P)) (hy : y ∈ (range (fun q : {q : cellSpace F c₂ (.inl p₂) // onFace F c₂ (.inl p₂) q} => (C₂.scales.cut.attaching ⟨⟨.inl p₂, q.val⟩, q.property⟩).val) ∪
                                  range (fun q : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧
                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base} => (y₃ q).val) : Set (CappedCylinder (U:Set P)))),
                                      ∃ h : y ∈ Zlow, (Ψlow ⟨y, h⟩).val = (Gl ⟨y, hy⟩).val) ∧
                                      -- RETAINED (projected from the SAME LB-2 conjunct, not re-produced): compactness, physical-end avoidance,
                                      -- the ORIGINAL level law and the frontier witness `O` of the SAME produced lower block
                                      IsCompact Zlow ∧
                                      (∀ x ∈ Zlow, x ∉ range (bottom (U:Set P)) ∧ x ∉ range (top (U:Set P))) ∧
                                      (∃ εL : ℝ, 0 < εL ∧ (∀ x : Zlow, g x.val = c₂ - C₂.scales.cut.δ + εL * (Ψlow x).val.2)) ∧
                                      (∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧ ∀ x : CappedCylinder (U:Set P),
                                      (x ∈ O ∧ g x ≤ c₂ - C₂.scales.cut.δ) ↔
                                        ∃ h : x ∈ Zlow, -1 < (Ψlow ⟨x, h⟩).val.2 ∧ ‖(Ψlow ⟨x, h⟩).val.1.1‖ < 2 ∧
                                          ‖(Ψlow ⟨x, h⟩).val.1.2‖ < 2) ∧
                                      -- the EXACT intersections of the three placed pieces
                                      (∀ (x : Zlow) (q : cellSpace F c₂ (.inl p₂)), (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val = (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val ↔
                                        (Ψlow x).val = (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q)) : StandardPair.Pt)) ∧
                                      (∀ (x : Zlow) (q : cellSpace F c₃ (.inl p₃)), (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val = (Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨.inl p₃, q⟩)).val ↔
                                        (Ψlow x).val = (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt)) ∧
                                      (∀ (q' : cellSpace F c₂ (.inl p₂)) (q : cellSpace F c₃ (.inl p₃)),
                                        (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.cellCopy ⟨.inl p₂, q'⟩))).val = (Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨.inl p₃, q⟩)).val ↔
                                        (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q')) : StandardPair.Pt) = (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt)) ∧
                                      IsCompact (range (fun x : Zlow => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val) ∪
                                      range (fun q : cellSpace F c₂ (.inl p₂) => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val) ∪
                                      range (fun q : cellSpace F c₃ (.inl p₃) => (Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨.inl p₃, q⟩)).val) : Set (CappedCylinder (U:Set P))) ∧
                                      ∃ ΨZ : (range (fun x : Zlow => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val) ∪
                                      range (fun q : cellSpace F c₂ (.inl p₂) => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val) ∪
                                      range (fun q : cellSpace F c₃ (.inl p₃) => (Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨.inl p₃, q⟩)).val) : Set (CappedCylinder (U:Set P))) ≃ₜ
                                          ({p : StandardPair.Pt | p ∈ slab StandardPair.Base ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2} ∪ StandardPair.H2 ∪ StandardPair.H3 : Set StandardPair.Pt),
                                        (∀ x : Zlow, (ΨZ ⟨(Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val, Or.inl (Or.inl ⟨x, rfl⟩)⟩).val = (Ψlow x).val) ∧
                                        (∀ q : cellSpace F c₂ (.inl p₂), (ΨZ ⟨(Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val, Or.inl (Or.inr ⟨q, rfl⟩)⟩).val = (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q)) : StandardPair.Pt)) ∧
                                        (∀ q : cellSpace F c₃ (.inl p₃), (ΨZ ⟨(Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨.inl p₃, q⟩)).val, Or.inr ⟨q, rfl⟩⟩).val = (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt)) ∧
                                        -- NEW: product onto the SAME placed lower block; inherited inputs retained.
                                        ActualBoxCP3Transfer.placedCP3Conclusion ΨZ Ψlow (fun x : Zlow => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val) ∧
                                        -- NEW (EXTERIOR OPEN). `hsingle3` — ONE explicit original-data (normalization) input of THIS conditional
                                        -- result: `p₃` is the ONLY cell attached at `c₃`. Unproved; NOT added to the old cp3 theorem.
                                        ((∀ i : Index F c₃, i = Sum.inl p₃) →
                                          -- the SAME lower placement of ALL original lower points meets `Z` EXACTLY in the placed lower block
                                          (∀ y : C₂.scales.cut.lowerSet, (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy y))).val ∈ (range (fun x : Zlow => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val) ∪ range (fun q : cellSpace F c₂ (.inl p₂) => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val) ∪ range (fun q : cellSpace F c₃ (.inl p₃) => (Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨.inl p₃, q⟩)).val) : Set (CappedCylinder (U:Set P))) ↔ y.val ∈ Zlow) ∧
                                          -- the SAME `X` is covered by `Z` and the placed lower set
                                          (∀ x : DifferentialGeometry.Topology.Morse.SublevelSpace g (c₃ + C₃.scales.b/4), x.val ∈ (range (fun x : Zlow => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val) ∪ range (fun q : cellSpace F c₂ (.inl p₂) => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val) ∪ range (fun q : cellSpace F c₃ (.inl p₃) => (Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨.inl p₃, q⟩)).val) : Set (CappedCylinder (U:Set P))) ∨
                                            ∃ y : C₂.scales.cut.lowerSet, (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy y))).val = x.val) ∧
                                          -- X1: the open part `Zo` of `Z` is OPEN in the SAME `X`
                                          IsOpen {x : DifferentialGeometry.Topology.Morse.SublevelSpace g (c₃ + C₃.scales.b/4) | ∃ hz : x.val ∈ (range (fun x : Zlow => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val) ∪ range (fun q : cellSpace F c₂ (.inl p₂) => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val) ∪ range (fun q : cellSpace F c₃ (.inl p₃) => (Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨.inl p₃, q⟩)).val) : Set (CappedCylinder (U:Set P))),
                                            -1 < (ΨZ ⟨x.val, hz⟩).val.2 ∧ ‖(ΨZ ⟨x.val, hz⟩).val.1.1‖ < 2 ∧ ‖(ΨZ ⟨x.val, hz⟩).val.1.2‖ < 2} ∧
                                          ActualPairReplacementRelative.relativeReplacementConclusion
                                            {x : CappedCylinder (U:Set P) | g x ≤ c₃ + C₃.scales.b/4} g (range (bottom (U:Set P)) ∪ range (top (U:Set P))) ΨZ Ψlow (fun x : Zlow => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val) ∧
                                          -- NEW (ASSEMBLY). The actual finite relative cancellation: the SAME original `X` onto the ORIGINAL lower set.
                                          -- Each physical end is kept as a SET (not pointwise between unequal cuts); ONE common deep threshold `d`.
                                          ∃ C : DifferentialGeometry.Topology.Morse.SublevelSpace g (c₃ + C₃.scales.b/4) ≃ₜ C₂.scales.cut.lowerSet,
                                            (∀ x : DifferentialGeometry.Topology.Morse.SublevelSpace g (c₃ + C₃.scales.b/4),
                                              ((C x).val ∈ range (bottom (U:Set P)) ↔ x.val ∈ range (bottom (U:Set P))) ∧
                                              ((C x).val ∈ range (top (U:Set P)) ↔ x.val ∈ range (top (U:Set P)))) ∧
                                            (∃ d : ℝ, d ≤ c₂ - C₂.scales.cut.δ ∧ d ≤ c₃ + C₃.scales.b/4 ∧
                                              (∀ x : DifferentialGeometry.Topology.Morse.SublevelSpace g (c₃ + C₃.scales.b/4), g x.val ≤ d → (C x).val = x.val) ∧
                                              (∀ y : C₂.scales.cut.lowerSet, g y.val ≤ d → (C.symm y).val = y.val)) ∧
                                            -- off `Z`, `C` inverts the SAME original lower placement `y ↦ Φψ (lower₃ (C₂.lowerCopy y))`
                                            (∀ x : DifferentialGeometry.Topology.Morse.SublevelSpace g (c₃ + C₃.scales.b/4), x.val ∉ (range (fun x : Zlow => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val) ∪ range (fun q : cellSpace F c₂ (.inl p₂) => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val) ∪ range (fun q : cellSpace F c₃ (.inl p₃) => (Φψ (adjunctionCell C₃.scales.cut.inclusion ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) ⟨.inl p₃, q⟩)).val) : Set (CappedCylinder (U:Set P))) →
                                              Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy (C x))) = x))))) ∧
            -- EVERY MOVED attaching point of the index-three handle, against EVERY closed ORIGINAL
            -- `Θ₂` point `(κ₂ N, Kb⁻¹ y)`: the moved incidence IS the fixed reference-face incidence
            ∀ (m : CellBoundary 3) (w : ClosedCell 2),
              ∃ (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                (h : C₃.scales.cut.allCellMap ⟨.inl p₃,
                  (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet)
                (hlev : g (H₂ (L.symm ⟨_, h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
                ∀ (Nn : ClosedCell 2) (y : CellBoundary 3),
                  ∃ hκ : Real.sqrt (3*C₂.scales.b/4) • (Nn : E2) ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4)),
                  ((Hc 1 ((ψ ⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩).val) =
                      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
                        (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκ⟩, Kb.symm y)).val⟩)).val) ↔
                    ((ReferencePair.φ2 (Ec₂ (Nn, cellBoundaryInclusion 3 y)) : StandardPair.Pt) =
                      (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 m, signedClosedParameter negative w)) :
                        StandardPair.Pt))))
 := h

end Poincare4D.ActualRelativeCancellationAssemblyNext

#print axioms Poincare4D.ActualRelativeCancellationAssemblyNext.exactRaw
