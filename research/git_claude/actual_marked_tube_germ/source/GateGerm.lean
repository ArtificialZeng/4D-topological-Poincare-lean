import Germ
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-MARKED-TUBE-GERM (N4d.1, contract `b699d15fe`).

It audits ALL declarations, including private and generated ones, in:
- the two new owned modules;
- the owned N4c, N4b and N4a modules, re-audited in this environment.

It THROWS on a nonstandard axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration. Axiom
collection is transitive, so the in-scope compiled DG isotopy suppliers are covered.

Audit 1: `straighteningLaws` is LITERALLY the body of the frozen N4c target, checked by `Iff.rfl`.

Audit 2 is the expanded consumer of the frozen raw target `markedTubeGermRawTarget` (`98363ff76`). From ORIGINAL data,
at EVERY actual transverse meeting (explicit LOCAL premise; the global N5 singleton is NOT assumed):
- the actual transition `Γ` fixes the core;
- `DΓ(n, 0) = [[I, A₁(n)], [0, B(n)]]`, with `B(n)` invertible and `det B(n) · det B(0) > 0`; no sign is asserted;
- `Γ⁻¹ ∘ Γ = id` on the closed output product;
- ONE isotopy `Ψ` (from the identity, fixing both ends) moves the ORIGINAL incoming point
  `H₂(L⁻¹ ⟨allCellMap(Θ₃⁻¹(m(n), z))⟩)` (NONZERO normal `z`) onto the ORIGINAL outgoing point
  `H₂(cellCopy(Θ₂⁻¹(Γ(n, z).1, ξ⁻¹ Γ(n, z).2)))`. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`GermTarget, `Germ, `StraighteningTarget, `Straightening, `MeridianTarget, `Meridian,
    `CutTubeTarget, `CutTube]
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

#print axioms Poincare4D.ActualMarkedTubeGerm.markedTubeGermTarget_holds
#print axioms Poincare4D.ActualMarkedTubeGerm.markedTubeGermRawTarget_holds
#print axioms Poincare4D.ActualMarkedTubeGerm.measuredFrame
#print axioms Poincare4D.ActualSupportedMeridianStraightening.supportedStraighteningTarget_holds

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology Poincare4D.ActualTubeCorrection
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualMeridianLocalNormalForm
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualSupportedMeridianStraightening Poincare4D.ActualMarkedTubeGerm
open Poincare4D.RelativeMarkedTrace
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Audit 1: the retained N4c laws are LITERALLY the frozen N4c body. -/
example : supportedStraighteningTarget ↔
    ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
    {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O)
    (σ : CellBoundary 3 → X) (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ σ) (Os : Opens X)
    (h0 : ‖(0 : E2)‖ < r) (y₀ m₀ : CellBoundary 3) (h₀ : normalSlice O T ⟨0, h0⟩ y₀ = σ m₀),
    σ m₀ ∈ Os → ∀ κ : ℝ, 0 < κ →
    MeetTransverseAt (normalSlice O T ⟨0, h0⟩) σ y₀ m₀ h₀ →
    ∃ (hv₀ : σ m₀ ∈ O) (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalDomain O σ hσ) E2 ∞)
      (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (a b : ℝ)
      (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (Q : Set X),
      straighteningLaws O T σ hσ Os h0 y₀ m₀ κ hv₀ R ξ a b Ψ Q := Iff.rfl

example : markedTubeGermTarget := markedTubeGermTarget_holds

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    markedTubeGermRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  markedTubeGermRawTarget_holds

/-- Audit 2, the expanded original-data consumer (see the module docstring). -/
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
      (H₂ : C₂.scales.cut.adjunction ≃ₜ
        ({x | g x ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2} : Set (CappedCylinder (U:Set P))))
      (lo₃ hi₃ : ℝ) (R₃ : RegularBand U g lo₃ hi₃)
      (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
      (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
      (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
      (hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃),
      letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
      letI : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
        ActualRegularMiddleLevelSmooth.actualFullLevel_isManifold U g A₀.smooth _
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
      ∃ (Os : Opens (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
        (Ts : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
        (h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
        (h02 : ‖(0 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2))
        (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val)),
        ∀ (y₀ m₀ : CellBoundary 3)
          (h₀ : normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
            (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y₀ =
            (Ts (⟨0, h0⟩, m₀)).val),
          MeetTransverseAt (normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
            (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩)
            (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) y₀ m₀ h₀ →
          ∃ (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
              (normalDomain (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ) E2 ∞)
            (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
            (Ψ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
              FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
            (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (a₁ δ : ℝ),
            0 < a₁ ∧ 0 < δ ∧ Ψ 0 = Diffeomorph.refl (𝓡∂ 4) _ ∞ ∧
            (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
              (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → Ψ t x = x) ∧
            -- the measured normal frame: block triangular, `B` invertible, sign retained but not asserted
            (∀ n : E2, ‖n‖ < a₁ → Γ (n, 0) = (n, 0) ∧
              (∀ u v : E2, fderiv ℝ Γ (n, 0) (u, v) = (u + couplingBlock Γ n v, normalBlock Γ n v)) ∧
              (normalBlock Γ n).comp (normalBlock Γ.symm n) = ContinuousLinearMap.id ℝ E2 ∧
              (normalBlock Γ n).IsInvertible ∧
              0 < LinearMap.det (normalBlock Γ n : E2 →ₗ[ℝ] E2) *
                LinearMap.det (normalBlock Γ 0 : E2 →ₗ[ℝ] E2)) ∧
            -- BOTH original markings through `Γ`, with the exact inverse on the output product
            ∀ n z : E2, ‖n‖ ≤ a₁ → ‖z‖ ≤ δ → (n, z) ∈ Γ.source ∧ Γ.symm (Γ (n, z)) = (n, z) ∧
              ∃ (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
                  (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm ((R.symm n).val, ⟨z, hz⟩)).val⟩ ∈
                  C₃.scales.cut.lowerSet)
                (hκ : (Γ (n, z)).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
                (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
                x.val = (H₂ (L.symm ⟨_, h⟩)).val ∧
                (Ψ 1 x).val = (H₂ (C₂.scales.cut.cellCopy
                  ⟨.inl p₂, (Θ₂.symm (⟨(Γ (n, z)).1, hκ⟩, ξ.symm (Γ (n, z)).2)).val⟩)).val := by
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, -, -, -, -, -, -, hmeet⟩ :=
    markedTubeGermRawTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, ?_⟩
  intro y₀ m₀ h₀ ht
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, hfixends, hmarks⟩ := hmeet y₀ m₀ h₀ ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hΨ0, _⟩ := hlaws
  obtain ⟨ha₁0, _, _, hδ0, _, _, _, hprod, _, _, _, _, _, _, _, _, _, _, hinv, _, _, _, _, hcore, hframe, _⟩ :=
    hgerm
  refine ⟨R, ξ, Ψ, Γ, a₁, δ, ha₁0, hδ0, hΨ0, fun t x hx => (hfixends t x hx).1, ?_, ?_⟩
  · intro n hn
    obtain ⟨-, -, -, -, -, hblk, -, hBB', -, hBinv, -, hsign⟩ := hframe n hn
    exact ⟨hcore n hn.le, hblk, hBB', hBinv, hsign⟩
  · intro n z hn hz
    have hp : (n, z) ∈ Γ.source := hprod ⟨mem_closedBall_zero_iff.mpr hn, mem_closedBall_zero_iff.mpr hz⟩
    obtain ⟨hz3, hzr, hlow, hκN, _, hread, -, -, hmove⟩ := hmarks n z hn hz
    exact ⟨hp, (hinv _ hp).2, hz3, hlow, hκN, (Ts (⟨z, hzr⟩, (R.symm n).val)).val, hread.symm, hmove⟩
