import TubeCorrection
import Lean

/-! Strict all-owned gate for CL-ACTUAL-FREE-FACE-TUBE-CORRECTION (contract `26c7fa755`, frozen target `c6fe32ba7`).
It audits ALL declarations, including private and generated ones, in the owned modules. It THROWS on a nonstandard
axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration. The final examples are expanded raw
consumers.
- The ORIGINAL-data consumer takes the ACTUAL index-two point (`k(p) = 2`, `D₂ = indexTwoChart F p hk2`). It
  exhibits the explicit free-face formula of the actual trace in the chart `χ` of `F.interior.D p` itself, and the
  closed embedding of the free face in the level.
- It discharges `FreeFaceTubeCorrection` for EVERY level isotopy onto a dome sub-tube.
- It states the exact leaf equivalence for the unconditional raw L2c-ii. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TubeCorrection, `TubeCorrectionTarget]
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

#check @Poincare4D.ActualTubeCorrection.tubeCorrectionTarget_holds
#print axioms Poincare4D.ActualTubeCorrection.tubeCorrectionTarget_holds
#print axioms Poincare4D.ActualTubeCorrection.pasting_free_face_point
#print axioms Poincare4D.ActualTubeCorrection.comparisonCell_free_point
#print axioms Poincare4D.ActualTubeCorrection.collarCorrection
#print axioms Poincare4D.ActualTubeCorrection.correctionLaws_holds
#print axioms Poincare4D.ActualTubeCorrection.conditionalCorrection_holds
#print axioms Poincare4D.ActualTubeCorrection.unconditional_iff_leaf

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ProperMorseHandleCharts Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.RegularLevelSmoothTransport Poincare4D.ActualRegularMiddleLevelBoundary Poincare4D.ActualCommonLevelPair
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualMorseLevelSpheres
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment Poincare4D.RelativeMarkedTrace
open Poincare4D.ActualTubeCorrection

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! Expanded raw consumers. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    tubeCorrectionTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  tubeCorrectionTarget_holds

/-- The generic relative collar correction: for ANY band transport `B`, `lo < L < s ≤ hi` and ANY level isotopy `K`
of the level `s`, the glued `collarCorrection` satisfies all collar laws. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ}
    {R : RegularBand U g lo hi} (B : SmoothTransportFamily U g hg lo hi R) {L s : ℝ} (hlo : lo < L) (hLs : L < s)
    (hshi : s ≤ hi) (K : unitInterval → (FullLevel U g s ≃ₜ FullLevel U g s)) (hK : IsLevelIsotopy K) :
    ∃ J : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))),
      CorrectionLaws B L K J :=
  ⟨collarCorrection B hlo hLs hshi K hK, correctionLaws_holds B hlo hLs hshi K hK⟩

/-- From ORIGINAL data at the ACTUAL index-two point `p`:
- the actual trace `H` on the whole cut free face is the SAME `B` flow of `E ∘ χ ∘ freeFaceModel`, with `χ`
  literally the chart of `F.interior.D p`, and it fixes the deep lower copies;
- the free face is a closed embedded `D² × S²` in the outgoing level;
- EVERY level isotopy carrying it onto a closed dome sub-tube of `D₂ = indexTwoChart F p hk2` yields
  `FreeFaceTubeCorrection`;
- the unconditional raw L2c-ii conclusion is EQUIVALENT to the existence of such a level isotopy (the exact leaf). -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) {c₃ : ℝ} (G : AdjacentGap U g f₀ f₁ c c₃)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk2 : F.interior.k p.val = 2)
    (hdome : c+(handleRadius (indexTwoChart F p hk2))^2/2 < c₃) :
    ∃ (ρ : ℝ) (A : JointRoundings F c ρ) (E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P)) (lo hi : ℝ)
      (R : RegularBand U g lo hi) (B : SmoothTransportFamily U g A₀.smooth lo hi R) (ε : ℝ)
      (H : A.cut.adjunction ≃ₜ
        ({x | g x ≤ c+(handleRadius (indexTwoChart F p hk2))^2/2} : Set (CappedCylinder (U:Set P)))),
      (∀ q ∈ cutFreeFace F c p, (H (A.cut.cellCopy ⟨.inl p, q⟩)).val =
        B.dynamics.flow (E ((F.interior.D p.val).χ (freeFaceModel A p q)))
          (c + A.b/4 - (c+(handleRadius (indexTwoChart F p hk2))^2/2))) ∧
      (∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (H (A.cut.lowerCopy x)).val = x.val) ∧
      (∃ hlev : ∀ q ∈ cutFreeFace F c p,
          g (H (A.cut.cellCopy ⟨.inl p, q⟩)).val = c+(handleRadius (indexTwoChart F p hk2))^2/2,
        IsClosedEmbedding (freeFaceLevelMap A H p hlev)) ∧
      (∀ (κ : ℝ) (K : unitInterval → (FullLevel U g (c+(handleRadius (indexTwoChart F p hk2))^2/2) ≃ₜ
          FullLevel U g (c+(handleRadius (indexTwoChart F p hk2))^2/2))),
        0 < κ → κ < handleRadius (indexTwoChart F p hk2) → IsLevelIsotopy K →
        K 1 '' freeFaceLevelImage A H p = domeSubtube (indexTwoChart F p hk2) κ →
        FreeFaceTubeCorrection F c ρ A (indexTwoChart F p hk2) ε H p) ∧
      (UnconditionalCorrection F c ρ A B (indexTwoChart F p hk2) ε H p ↔
        ∃ κ : ℝ, 0 < κ ∧ κ < handleRadius (indexTwoChart F p hk2) ∧
          LevelTubeIsotopy (freeFaceLevelImage A H p) (domeSubtube (indexTwoChart F p hk2) κ)) := by
  obtain ⟨ρ, A, S, E, e, a, -, -, -, -, -, -, -, -, -, -, -, -, lo, hi, R, B, ε, -, -, -, -, -, -, -, -, -, -,
    ψ, H, -, -, hHdeep, -, -, -, -, hχ, -, -, hHf, ⟨hlev, hemb, -⟩, -, -, hcond⟩ :=
    tubeCorrectionTarget_holds A₀ F hends c hc G p hk2 hdome
  refine ⟨ρ, A, E, lo, hi, R, B, ε, H, fun q hq => ?_, hHdeep, ⟨hlev, hemb⟩,
    fun κ K hκ hκr hK hK1 => by
      obtain ⟨J, -, -, -, hJ⟩ := hcond κ K hκ hκr hK hK1
      exact hJ, unconditional_iff_leaf hcond⟩
  rw [hHf q hq, hχ, show (indexTwoChart F p hk2).χ (freeFaceModel A p q) =
    (F.interior.D p.val).χ (freeFaceModel A p q) from toIndexTwo_χ _ hk2 p.property _]
