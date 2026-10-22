import Correction
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-RELATIVE-MARKED-NORMAL-CORRECTION (N4d.3, contract `ad24908a4`).

It audits ALL declarations, including private and generated ones, in:
- the two new owned modules;
- the owned N4d.1, N4c, N4b and N4a modules, re-audited in this environment.

It THROWS on a nonstandard axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration. Axiom
collection is transitive, so the consumed suppliers are covered through every owned declaration that uses them:
- Codex compact isolation;
- the 3 lens-supplier DG objects;
- the N4c DG isotopy modules.

The final example is the expanded original-data consumer of the frozen raw target `normalCorrectionRawTarget`
(`f67c85a4c`). At EVERY transverse meeting, for EVERY prescribed open room `W₀ ∋ x₀`:
- the measured `B₀` is invertible, and its sign is not asserted;
- ONE native isotopy `J`, from the identity, supported in `W₀`, fixes both ends and the whole straightened core;
- only UNDER the explicit N5 premise, at every output-small `(N, z)`:
  `J₁ Ψ₁ [H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m, z))⟩)] = H₂(cellCopy(Θ₂⁻¹(N, ξ⁻¹(B₀ z))))`,
  with `m = m((H⁻¹(N, z)).1)` and `(H⁻¹(N, z)).2 = z`. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CorrectionTarget, `Correction, `GermTarget, `Germ, `StraighteningTarget,
    `Straightening, `MeridianTarget, `Meridian, `CutTubeTarget, `CutTube]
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

#print axioms Poincare4D.ActualRelativeMarkedNormalCorrection.normalCorrectionTarget_holds
#print axioms Poincare4D.ActualRelativeMarkedNormalCorrection.normalCorrectionRawTarget_holds
#print axioms Poincare4D.ActualRelativeMarkedNormalCorrection.exists_small_cutoff_smul
#print axioms Poincare4D.ActualRelativeMarkedNormalCorrection.exists_correction_family
#print axioms Poincare4D.ActualCompactTubeIsolation.nativeTubeIsolationTarget_holds
#print axioms DifferentialGeometry.Analysis.exists_diffeomorphs_of_small_lipschitz_displacement
#print axioms DifferentialGeometry.Analysis.lipschitzWith_cutoff_smul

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
open Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.RelativeMarkedTrace
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

example : normalCorrectionTarget := normalCorrectionTarget_holds

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    normalCorrectionRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  normalCorrectionRawTarget_holds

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
            (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞),
            LinearMap.det (normalBlock Γ 0 : E2 →ₗ[ℝ] E2) ≠ 0 ∧
            ∀ W₀ : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)), IsOpen W₀ →
              (Ts (⟨0, h0⟩, m₀)).val ∈ W₀ →
            ∃ (J : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
                FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
              (V : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
              (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞),
              V ⊆ W₀ ∧ J 0 = Diffeomorph.refl (𝓡∂ 4) _ ∞ ∧
              (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)), x ∉ V → J t x = x) ∧
              (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
                (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → J t x = x) ∧
              (∀ t (m : CellBoundary 3), J t (Ψ 1 (Ts (⟨0, h0⟩, m)).val) = Ψ 1 (Ts (⟨0, h0⟩, m)).val) ∧
              ((∀ y m : CellBoundary 3, normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                  (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                    (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
                  ⟨0, h02⟩ y = (Ts (⟨0, h0⟩, m)).val → y = y₀ ∧ m = m₀) →
                ∃ e₂ e₃ : ℝ, 0 < e₂ ∧ 0 < e₃ ∧ ∀ N' z : E2, ‖N'‖ ≤ e₂ → ‖z‖ ≤ e₃ → (H.symm (N', z)).2 = z ∧
                  ∃ (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
                      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                    (h : C₃.scales.cut.allCellMap
                      ⟨.inl p₃, (Θ₃.symm ((R.symm (H.symm (N', z)).1).val, ⟨z, hz⟩)).val⟩ ∈
                      C₃.scales.cut.lowerSet)
                    (hκ : N' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
                    (hlev : g (H₂ (L.symm ⟨_, h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
                    (J 1 (Ψ 1 (⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩ :
                        FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))).val =
                      (H₂ (C₂.scales.cut.cellCopy
                        ⟨.inl p₂, (Θ₂.symm (⟨N', hκ⟩, ξ.symm (normalBlock Γ 0 z))).val⟩)).val) := by
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, -, -, -, -, -, -, hmeet⟩ :=
    normalCorrectionRawTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, ?_⟩
  intro y₀ m₀ h₀ ht
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, -, -, hcorr⟩ := hmeet y₀ m₀ h₀ ht
  obtain ⟨ha₁0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hframe, _⟩ := hgerm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdet0, _⟩ := hframe 0 (by rw [norm_zero]; exact ha₁0)
  refine ⟨R, ξ, Ψ, Γ, hdet0, ?_⟩
  intro W₀ hW₀ hx
  obtain ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, hJends, -, hN5⟩ := hcorr W₀ hW₀ hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hPV, hJ0, _, _, hPfix, _, hαfix, _⟩ := hcl
  refine ⟨J, V, H, hVW, hJ0, fun t x hx => (hPfix t x (fun h => hx (hPV h))).1,
    fun t x hx => (hJends t x hx).1, fun t m => (hαfix t m).1, ?_⟩
  intro hU
  obtain ⟨e₂, e₃, hov, hcons⟩ := hN5 hU
  obtain ⟨he₂, _, _, _, he₃, _, _, _, hall⟩ := hov
  refine ⟨e₂, e₃, he₂, he₃, fun N' z hN' hz => ⟨?_, hcons N' z hN' hz⟩⟩
  obtain ⟨_, _, _, _, hp2, _⟩ := hall N' z hN' hz
  exact hp2
