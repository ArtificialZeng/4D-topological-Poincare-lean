import TopologicalPairRebaseTarget
import CompositionTarget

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


namespace Poincare4D.ActualMovedWholeThreeHandleNext
open Poincare4D.ActualReferenceRelativeAdjunction
open Poincare4D.ActualSameFlowFiveDPullback
open Poincare4D.ActualSameFlowLowerAdjunctionSpec
open Poincare4D.ActualLowerAdjunctionNext
open Poincare4D.ActualTwoHandleClosedGluingNext (closedWholeCellFaceConclusion)
open Poincare4D.ActualTwoCriticalComposition Poincare4D.ActualFreeFaceLevelIsotopy

/-- **The WHOLE ORIGINAL index-three handle** `cellSpace F c₃ (.inl p₃)`, with its ENTIRE incoming face, marked by the
SAME T1 data: the ORIGINAL `Θ₃`, the attaching reparametrization `Fh`, its whole handle extension `Ehκ`, the measured
sign `negative` and the cap map `Ec₃`. Every law is literal:
- `source_formula` fixes `sourceEquiv` completely: the canonical index transport, then `Ehκ⁻¹`, then the measured
  reflection of the closed normal disk. It is no fresh favourable parametrization.
- the radial core coordinate and the closed normal disk keep their norms, so the centre, the attaching sphere, the
  core and the belt side are literal.
- `incoming_parameter`: EVERY original T1 face parameter `(m, w)` is read as `(m, ±w)`.
- the whole incoming face is exactly the attaching region, in the source and in the model `H3 ∩ (slab Base ∪ H2)`.
- the ACTUAL literal cell `q ↦ allCellMap ⟨.inl p₃, q⟩` of the original `W` is homeomorphic to `H3` by the SAME chart.
  This is the RAW chart cell of the cut, inside the literal union `lowerSet ∪ cells`. The given-isotopy realization
  of the target uses instead the `Φ`-realized cell `C₃.homeo (cellCopy ·)` of the whole upper sublevel. Both carry the
  SAME model value `φ3 (Ec₃ (sourceEquiv q))`.
No relative extension, cancellation or product is asserted by this package. -/
structure OriginalThreeHandleData
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ}
    {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} {c₃ η₃ : ℝ}
    (C₃ : CommonCrossing F c₃ η₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2))
    (Ehκ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) (negative : Bool)
    (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) where
  sourceEquiv : cellSpace F c₃ (.inl p₃) ≃ₜ StandardHandle 3 2
  source_formula : ∀ q,
    ∃ q₀ : StandardHandle 3 2,
      (q₀.1 : EuclideanSpace ℝ (Fin 3)) = negTransport3 hk3 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) ∧
      (q₀.2 : E2) = posTransport3 hk3 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val))) ∧
      sourceEquiv q = ((Ehκ.symm q₀).1, signedClosedParameter negative (Ehκ.symm q₀).2)
  core_norm : ∀ q,
    ‖((sourceEquiv q).1 : EuclideanSpace ℝ (Fin 3))‖ = ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val)))‖
  normal_norm : ∀ q,
    ‖((sourceEquiv q).2 : E2)‖ = ‖(q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))‖
  incoming_parameter : ∀ (m : CellBoundary 3) (w : ClosedCell 2)
      (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
    sourceEquiv (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val =
      (cellBoundaryInclusion 3 m, signedClosedParameter negative w)
  incoming_iff : ∀ q,
    onFace F c₃ (.inl p₃) q ↔ sourceEquiv q ∈ attachingRegion 3 2
  whole_model_iff : ∀ q,
    onFace F c₃ (.inl p₃) q ↔
      (ReferencePair.φ3 (Ec₃ (sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base ∪ StandardPair.H2
  whole_model_image :
    (fun q : cellSpace F c₃ (.inl p₃) => (ReferencePair.φ3 (Ec₃ (sourceEquiv q)) : StandardPair.Pt)) ''
      {q | onFace F c₃ (.inl p₃) q} = StandardPair.H3 ∩ (slab StandardPair.Base ∪ StandardPair.H2)
  actualCellEquiv :
    (range (fun q : cellSpace F c₃ (.inl p₃) => C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩) :
      Set (CappedCylinder (U:Set P))) ≃ₜ StandardPair.H3
  every_original_cell_point : ∀ q,
    (actualCellEquiv ⟨C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩, ⟨q, rfl⟩⟩).val =
      (ReferencePair.φ3 (Ec₃ (sourceEquiv q)) : StandardPair.Pt)

/-- **UNPROVED specification (CL-ACTUAL-MOVED-WHOLE-THREE-HANDLE).** The FROZEN T1 target (`64d7909b5`), literally,
extended by the WHOLE original index-three handle and its attaching square.

1. **Retained telescope laws**, exported from the SAME composition and not new premises:
   - the original `Θ₃` forward and inverse laws;
   - the collar placement `ε₃` and the `H₂ ∘ L⁻¹` transport through `B₃`;
   - the iterated adjunction `Φ` onto the SAME upper sublevel, through `L` and `C₃.homeo`.
2. **Inside T1's conclusion**, for EVERY admissible `ψ`:
   - `OriginalThreeHandleData` on the SAME `Θ₃`, `Fh`, `Ehκ`, sign and `Ec₃`.
   - The WHOLE attaching square: the whole-cell chart `φ3 ∘ Ec₃ ∘ sourceEquiv` equals T1's face chart `Q` at EVERY
     moved original attaching point.
   - The actual adjunction/base square. The original face point of T1 is the `B₃` collar transport of the literal
     attaching point. `Φ` sends every incoming point of the glued cell to `C₃.homeo` of the `C₃` lower copy of that
     SAME literal attaching point.
   - **The actual moved-`W` realization, ONLY from a GIVEN level isotopy `Ψ` of `ψ`** (joint forward/inverse
     continuity; a uniform compact carrier off the physical ends). This is the later Whitney output; it is NEVER
     inferred from `ψ`. From it:
     - an ambient `M` of the SAME `W` that equals `Hc 1 ∘ ψ` on the level (T1's `Hc` extends only its comparison
       isotopy `A`);
     - `M` is LOCAL: the identity off ONE compact set lying strictly inside the `B₃` collar band
       `s - ε₃ < g < c₃ - δ`;
     - the changed lower identification `H₂⁻¹ ∘ M ∘ H₂`, and the adjunction `Φψ` of the ORIGINAL cells along it onto
       the SAME upper sublevel;
     - the CLOSED union in the actual `W`, onto `H2 ∪ H3`, of the WHOLE original 2-cell and 3-cell AS PLACED BY `Φψ`.
       The 3-cell keeps its `Φ` position. The 2-cell sits at `Φ ∘ lower ∘ (H₂⁻¹ ∘ M⁻¹ ∘ H₂)`: it is displaced by `M⁻¹`
       only on the compact carrier of `M`, and it is NOT the literal original 2-handle subset.

NOT claimed: existence of `Ψ`, any Whitney move, the lower regular-neighbourhood block, the `cp3` transfer,
cancellation, the product, or the original theorem. -/
def movedWholeThreeHandleTarget : Prop :=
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
                                      (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt)))) ∧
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


end Poincare4D.ActualMovedWholeThreeHandleNext

#print axioms Poincare4D.ActualMovedWholeThreeHandleNext.movedWholeThreeHandleTarget
