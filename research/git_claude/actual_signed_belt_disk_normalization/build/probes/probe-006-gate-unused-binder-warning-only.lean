import SignedBelt
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-SIGNED-BELT-DISK-NORMALIZATION (contract `681635215`, frozen spec
`9c915541a`).

It audits ALL declarations, including private and generated ones, in:
- the three new owned modules: the byte-identical spec copies `SignedBeltDiskTarget`/`SignedBeltRawTarget`, and the
  proof `SignedBelt`;
- the directly consumed owned handle-reparam, annular, N4d.3 and N4d.1 modules, re-audited in this environment.

It THROWS on a nonstandard axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration. Axiom
collection is transitive, so the DG compact local isotopy with fixed set and every earlier supplier are covered.

The final example is the expanded original-data consumer, with the whole level as the room. At EVERY actual
transverse meeting, UNDER the explicit N5 premise (stated, never produced), it gives:
- the MEASURED sign, `negative ↔ det B₀ < 0`;
- the WHOLE original `e₃`-ellipsoid normalization `Kb`, with exact forward and inverse disk laws, and its extension
  `Eb` over the WHOLE original `StandardHandle 2 3`;
- ONE ambient `Hc` of the SAME `W`, from the identity, preserving `g` and fixing both ends;
- at EVERY standard attaching point `(m, w)` of the ORIGINAL index-three handle, the incidence with EVERY closed
  ORIGINAL `Θ₂` point read at `Kb⁻¹ y`, which is the SIGNED ROUND product law `y = ξ⁻¹(ℓ • S w) ∧ m = m((e₂/κ₂) N)`. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SignedBeltDiskTarget, `SignedBeltRawTarget, `SignedBelt,
    `AttachingHandleReparamTarget, `HandleReparamRawTarget, `HandleReparam, `AnnularTarget, `Annular,
    `CorrectionTarget, `Correction, `GermTarget, `Germ]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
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
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#print axioms Poincare4D.ActualSignedBeltDiskProof.signedBeltDiskTarget_holds
#print axioms Poincare4D.ActualSignedBeltDiskProof.actualSignedBeltDiskTarget_holds
#print axioms Poincare4D.ActualSignedBeltDiskProof.signedBeltRawTarget_holds
#print axioms Poincare4D.ActualSignedBeltDiskProof.pm_det_pos
#print axioms Poincare4D.ActualSignedBeltDiskProof.famPD
#print axioms PartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_fibers_of_fixed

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
open Poincare4D.ActualSignedBeltDisk Poincare4D.ActualSignedBeltDiskRaw Poincare4D.ActualSignedBeltDiskProof
open Poincare4D.ActualMarkedTubeGerm (normalBlock)
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

example : signedBeltDiskTarget := signedBeltDiskTarget_holds

example : actualSignedBeltDiskTarget := actualSignedBeltDiskTarget_holds

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    signedBeltRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  signedBeltRawTarget_holds

/-- Expanded original-data consumer (see the module docstring). -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c₂ : ℝ) (hc₂ : c₂ ∈ allCriticalValues F) (c₃ : ℝ) (hc₃ : c₃ ∈ allCriticalValues F)
    (G : AdjacentGap U g f₀ f₁ c₂ c₃)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (hdome : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (η₂ : ℝ) (hη₂ : 0 < η₂) (η₃ : ℝ) (hη₃ : 0 < η₃) :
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
            (Γ H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞)
            (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
              (normalDomain (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val)
                ((contMDiff_subtype_val (I := 𝓡∂ 4) (U := Os)).comp
                  (Ts.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)))) E2 ∞)
            (e₂ e₃ : ℝ) (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2))
            (negative : Bool) (ell : ℝ) (Kb : CellBoundary 3 ≃ₜ CellBoundary 3)
            (Eb : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
            (Hc : ℝ → (CappedCylinder (U:Set P) ≃ₘ⟮nativeModel, nativeModel⟯ CappedCylinder (U:Set P))),
            -- the measured sign, and the WHOLE original disk normalization with its handle extension
            signedBeltDiskLaws ξ (normalBlock Γ 0) e₃ negative ell Kb Eb ∧
            -- the SAME-`W` isotopy: from the identity, `g` preserved, both ends fixed
            Hc 0 = Diffeomorph.refl nativeModel _ ∞ ∧
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)), g (Hc t y) = g y) ∧
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)),
              (y ∈ range (bottom (U:Set P)) ∨ y ∈ range (top (U:Set P))) → Hc t y = y) ∧
            -- EVERY standard attaching point of the ORIGINAL index-three handle, against EVERY closed ORIGINAL
            -- `Θ₂` point read through `Kb`: the SIGNED ROUND product law
            ∀ (m : CellBoundary 3) (w : ClosedCell 2),
              ∃ (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                (h : C₃.scales.cut.allCellMap ⟨.inl p₃,
                  (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
                ∀ (N' : E2) (y : CellBoundary 3) (hκ : N' ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4))),
                  (Hc 1 (H₂ (L.symm ⟨_, h⟩)).val =
                      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨N', hκ⟩, Kb.symm y)).val⟩)).val ↔
                    y = ξ.symm (ell • signedParameter negative (w : E2)) ∧
                    m = (R.symm ((e₂ / (Real.sqrt (3*C₂.scales.b/4))) • N')).val) := by
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, _, _, _, _, _, _, _, hmeet⟩ :=
    signedBeltRawTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, _, _, _, _, hW⟩ := hmeet y₀ m₀ h₀ ht
  obtain ⟨J, P', V, r₁, ρ, η, H, _, _, _, _, hN5⟩ := hW univ isOpen_univ (mem_univ _)
  obtain ⟨e₂, e₃, _, _, Rr₂, Φ₂, B₂, K₂, Rr₃, Φ₃, B₃', K₃, A, S, _, _, _, hcol⟩ := hN5 hU
  obtain ⟨α, β, Ocol, Fc, _, _, _, _, _, _, sM, sP, χ, Hc, hcl, hg, hends', _, _, Fh, Eh, _, _, hnew, _⟩ := hcol
  obtain ⟨negative, ell, Kb, Eb, hsb, hinc⟩ := hnew
  obtain ⟨_, _, _, _, _, _, _, _, hH0, _⟩ := hcl
  exact ⟨ξ, Γ, H, R, e₂, e₃, Fh, negative, ell, Kb, Eb, Hc, hsb, hH0, hg, fun t y hy => (hends' t y hy).1, hinc⟩
