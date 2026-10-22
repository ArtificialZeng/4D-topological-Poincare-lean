import FaceUnion
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-REFERENCE-MARKED-FACE-UNION (contract `1061c8a05`, frozen spec
`06602a056`).

It audits ALL declarations, including private and generated ones, in:
- the owned modules: the byte-identical spec copies `OriginalReferenceAdjunctionTarget` and its imported
  already-proved helper `ActualReferenceBaseAdjunction`, the proof `FaceUnion`, and this gate;
- every directly consumed reference-cap, signed-belt, handle-reparam, annular, N4d.3 and N4d.1 module, re-audited here.

The audit runs at the END of this file. It THROWS on a nonstandard axiom dependency, an owned axiom, or an
unsafe/partial/implementedBy declaration. Axiom collection is transitive.

The expanded original-data consumer `originalFaceUnion_consumer` USES the proved frozen target. At EVERY actual
transverse meeting, UNDER the explicit N5 premise (stated, never produced), it gives:
- the actual whole-face maps `a₂`/`a₃` with their literal original formulas;
- the compactness of their actual union in `W`;
- the marked homeomorphism `Q` onto the fixed reference union, pointwise on both faces;
- `Q⁻¹` on the LITERAL fixed faces `φ2 (N, y)` and `φ3 (m, w)`, read back into the ORIGINAL `W` as
  `a₂ (N, Kc₂⁻¹ y)` and `a₃ (Kc₃⁻¹ m, ±w)`;
- the actual seam law `a₂ (N, y) = a₃ (m, w) ↔ y = ξ⁻¹(ell • ±w) ∧ m = R⁻¹(e₂ N)`, in ORIGINAL coordinates.

It is NOT a relative adjunction, an ambient extension, a product or a cancellation. -/

#print axioms Poincare4D.ActualReferenceFaceUnionProof.originalReferenceFaceUnionTarget_holds
#print axioms Poincare4D.ActualReferenceFaceUnionProof.exists_union_homeomorph
#print axioms DifferentialGeometry.Topology.adjunctionHomeomorphOfFibers
#print axioms Poincare4D.ActualSignedReferenceCapProof.signedReferencePairRawTarget_holds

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
open Poincare4D.ActualReferenceRelativeAdjunction Poincare4D.ActualReferenceFaceUnionProof

example : originalReferenceFaceUnionTarget := originalReferenceFaceUnionTarget_holds

set_option maxHeartbeats 4000000 in
/-- Expanded original-data consumer (see the module docstring). -/
theorem originalFaceUnion_consumer :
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
            (negative : Bool) (ell : ℝ) (Kb : CellBoundary 3 ≃ₜ CellBoundary 3)
            (Eb : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
            (Hc : ℝ → (CappedCylinder (U:Set P) ≃ₘ⟮nativeModel, nativeModel⟯ CappedCylinder (U:Set P)))
            (Kc₂ Kc₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
            (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2),
            signedBeltDiskLaws ξ (normalBlock Γ 0) e₃ negative ell Kb Eb ∧
            Metric.closedBall (0:E2) e₂ ⊆ R.target ∧
            referenceCapLaws _ ξ R ell e₂ Kc₂ Kc₃ ∧ wholeHandleCapLaws Kc₂ Kc₃ Ec₂ Ec₃ ∧
            Hc 0 = Diffeomorph.refl nativeModel _ ∞ ∧
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)), g (Hc t y) = g y) ∧
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)),
              (y ∈ range (bottom (U:Set P)) ∨ y ∈ range (top (U:Set P))) → Hc t y = y) ∧
            ∃ (a₂ : C(ReferenceOutgoingFace, CappedCylinder (U:Set P)))
              (a₃ : C(ReferenceIncomingFace, CappedCylinder (U:Set P)))
              (Q : (Set.range a₂ ∪ Set.range a₃ : Set (CappedCylinder (U:Set P))) ≃ₜ referenceMarkedFaces),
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
              IsCompact (Set.range a₂ ∪ Set.range a₃ : Set (CappedCylinder (U:Set P))) ∧
              (∀ p : ReferenceOutgoingFace,
                (Q ⟨a₂ p,Or.inl ⟨p,rfl⟩⟩).val =
                  (ReferencePair.φ2 (Ec₂ (p.1,cellBoundaryInclusion 3 p.2)) : StandardPair.Pt)) ∧
              (∀ p : ReferenceIncomingFace,
                (Q ⟨a₃ p,Or.inr ⟨p,rfl⟩⟩).val =
                  (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1,signedClosedParameter negative p.2)) :
                    StandardPair.Pt)) ∧
              -- `Q⁻¹` on the LITERAL fixed reference faces, read back into the ORIGINAL `W`
              (∀ (Nn : ClosedCell 2) (y : CellBoundary 3),
                (Q.symm ⟨(ReferencePair.φ2 (Nn, cellBoundaryInclusion 3 y) : StandardPair.Pt),
                  Or.inl ⟨(Nn, y), rfl⟩⟩).val = a₂ (Nn, Kc₂.symm y)) ∧
              (∀ (m : CellBoundary 3) (w : ClosedCell 2),
                (Q.symm ⟨(ReferencePair.φ3 (cellBoundaryInclusion 3 m, w) : StandardPair.Pt),
                  Or.inr ⟨(m, w), rfl⟩⟩).val = a₃ (Kc₃.symm m, signedClosedParameter negative w)) ∧
              -- the actual seam, in ORIGINAL coordinates
              (∀ (Nn : ClosedCell 2) (y m : CellBoundary 3) (w : ClosedCell 2),
                a₂ (Nn, y) = a₃ (m, w) ↔
                  y = ξ.symm (ell • signedParameter negative (w : E2)) ∧ m = (R.symm (e₂ • (Nn : E2))).val) := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hmeet⟩ :=
    originalReferenceFaceUnionTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hRt, hcap, hwh, hH0, hg, hends',
    hfaces, hinc⟩ := hmeet y₀ m₀ h₀ ht hU
  obtain ⟨a₂, a₃, law2, law3, Q, hQ2, hQ3⟩ := hfaces
  obtain ⟨_, _, h2s, h3s, _, _, _, _⟩ := id hwh
  refine ⟨ξ, Γ, R, e₂, e₃, Fh, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hRt, hcap, hwh, hH0, hg, hends',
    a₂, a₃, Q, law2, law3, (isCompact_range a₂.continuous).union (isCompact_range a₃.continuous), hQ2, hQ3,
    fun Nn y => ?_, fun m w => ?_, fun Nn y m w => ?_⟩
  · have hq : Q ⟨a₂ (Nn, Kc₂.symm y), Or.inl ⟨(Nn, Kc₂.symm y), rfl⟩⟩ =
        ⟨(ReferencePair.φ2 (Nn, cellBoundaryInclusion 3 y) : StandardPair.Pt), Or.inl ⟨(Nn, y), rfl⟩⟩ := by
      apply Subtype.ext
      rw [hQ2 (Nn, Kc₂.symm y)]
      show (ReferencePair.φ2 (Ec₂ (Nn, cellBoundaryInclusion 3 (Kc₂.symm y))) : StandardPair.Pt) = _
      rw [(h2s Nn (Kc₂.symm y)).1, Kc₂.apply_symm_apply]
    rw [← hq, Q.symm_apply_apply]
  · have hq : Q ⟨a₃ (Kc₃.symm m, signedClosedParameter negative w),
        Or.inr ⟨(Kc₃.symm m, signedClosedParameter negative w), rfl⟩⟩ =
        ⟨(ReferencePair.φ3 (cellBoundaryInclusion 3 m, w) : StandardPair.Pt), Or.inr ⟨(m, w), rfl⟩⟩ := by
      apply Subtype.ext
      rw [hQ3 (Kc₃.symm m, signedClosedParameter negative w)]
      show (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 (Kc₃.symm m),
        signedClosedParameter negative (signedClosedParameter negative w))) : StandardPair.Pt) = _
      rw [(h3s (Kc₃.symm m) _).1, Kc₃.apply_symm_apply, signedClosedParameter_invol]
    rw [← hq, Q.symm_apply_apply]
  · obtain ⟨_, e2⟩ := law2 Nn y
    obtain ⟨_, _, e3⟩ := law3 m w
    obtain ⟨_, _, hI⟩ := hinc m w
    obtain ⟨_, hI'⟩ := hI Nn y
    rw [e2, e3]
    exact (eq_comm.trans hI').trans
      (signed_whole_reference_incidence _ ξ R ell e₂ Kc₂ Kc₃ Ec₂ Ec₃ hcap hwh negative Nn w y m)

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalReferenceAdjunctionTarget, `ActualReferenceBaseAdjunction, `FaceUnion,
    `GateFaceUnion,
    `ReferenceCaps, `OriginalReferenceCapsTarget, `OriginalReferenceRawTarget, `ReferenceWholeFace,
    `ReferenceCapConsumer, `SignedBeltDiskTarget, `SignedBeltRawTarget, `SignedBelt,
    `AttachingHandleReparamTarget, `HandleReparamRawTarget, `HandleReparam, `AnnularTarget, `Annular,
    `CorrectionTarget, `Correction, `GermTarget, `Germ]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateFaceUnion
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
  unless env.contains `Poincare4D.ActualReferenceFaceUnionProof.originalReferenceFaceUnionTarget_holds do
    throwError "Missing producer"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
