import FreeFaceLevelIsotopy
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY (contract `7028a9838`).

It audits ALL declarations, including private and generated ones, in the five owned modules: L4, L2/L3 and L5. It
THROWS on a nonstandard axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration.

The final examples are expanded raw consumers of the UNCHANGED `fullTubeCorrectionTarget` (frozen `c6fe32ba7`).
From ORIGINAL data at an ACTUAL index-two point they give:
- the actual trace `H`, deep-fixed;
- the literal equality of its free-face image with the closed `D₂` dome sub-tube of radius `κ = √(3b/4)`;
- the identity level isotopy;
- the deep-fixed correction `J`, and `FreeFaceTubeCorrection` for `D₂ = indexTwoChart F p hk2`. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RadialBandTarget, `RadialBand, `RadialSuspensionTarget, `RadialSuspension,
    `FreeFaceLevelIsotopy]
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

#check @Poincare4D.ActualFreeFaceLevelIsotopy.fullTubeCorrectionTarget_holds
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.fullTubeCorrectionTarget_holds
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.radialSuspensionTarget_holds
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.radialBandTarget_holds
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.free_image_iff

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ProperMorseHandleCharts
open Poincare4D.ActualSmoothMorseNormalProducts Poincare4D.RegularLevelSmoothTransport
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualMorseLevelSpheres Poincare4D.ActualCommonLevelPair
open Poincare4D.ActualRegularMiddleLevelBoundary
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment Poincare4D.RelativeMarkedTrace
open Poincare4D.ActualTubeCorrection Poincare4D.ActualFreeFaceLevelIsotopy

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! Expanded raw consumers. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    fullTubeCorrectionTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  fullTubeCorrectionTarget_holds

/-- From ORIGINAL data at the ACTUAL index-two point:
- an actual trace `H` that fixes the deep lower copies;
- a radius `0 < κ < r(D₂)` and a level isotopy `K` carrying the actual free-face image EXACTLY onto the closed dome
  sub-tube of radius `κ`;
- `FreeFaceTubeCorrection` for the actual chart `indexTwoChart F p hk2`.
No isotopy, matching or correction is an input. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) {c₃ : ℝ} (G : AdjacentGap U g f₀ f₁ c c₃)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk2 : F.interior.k p.val = 2)
    (hdome : c+(handleRadius (indexTwoChart F p hk2))^2/2 < c₃) :
    ∃ (ρ : ℝ) (A : JointRoundings F c ρ) (ε κ : ℝ)
      (H : A.cut.adjunction ≃ₜ
        ({x | g x ≤ c+(handleRadius (indexTwoChart F p hk2))^2/2} : Set (CappedCylinder (U:Set P)))),
      (∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (H (A.cut.lowerCopy x)).val = x.val) ∧
      0 < κ ∧ κ < handleRadius (indexTwoChart F p hk2) ∧
      LevelTubeIsotopy (freeFaceLevelImage A H p) (domeSubtube (indexTwoChart F p hk2) κ) ∧
      FreeFaceTubeCorrection F c ρ A (indexTwoChart F p hk2) ε H p := by
  obtain ⟨ρ, A, S, E, e, a, -, -, -, -, -, -, -, -, -, -, -, -, lo, hi, R, B, ε, -, -, -, -, -, -, -, -, -, -,
    ψ, H, -, -, hHdeep, -, -, -, -, -, -, -, -, -, -, -, κ, K, J, hκ, hκr, hK, hK1, -, -, -, hFFTC⟩ :=
    fullTubeCorrectionTarget_holds A₀ F hends c hc G p hk2 hdome
  exact ⟨ρ, A, ε, κ, H, hHdeep, hκ, hκr, ⟨K, hK, hK1⟩, hFFTC⟩
