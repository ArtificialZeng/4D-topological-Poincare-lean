import ActualCommonLevelComponent
import Lean

/-! Strict all-owned gate for CL-W11-ACTUAL-COMMON-LEVEL (contract `0158acbfb`, frozen targets `d2484107c` and `4cd75e9f9`). It audits
ALL declarations, including private and generated ones, in the owned modules listed below. It THROWS on a nonstandard
axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration, and prints the exact terminal types
and axioms. The final examples are expanded raw consumers. From ORIGINAL data alone (Morse data, two adjacent charts,
raw gap) they extract both actual closed-embedded `S²` maps into the SAME level `FullLevel U g ((c₂+c₃)/2)` from ONE
transport `B`, and expose them in the original level component. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name :=
    #[`ActualCommonLevelPair, `ActualCommonLevelPairTarget, `ActualCommonLevelComponent,
      `ActualCommonLevelComponentTarget]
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

#check @Poincare4D.ActualCommonLevelPair.cp1Target_holds
#check @Poincare4D.ActualCommonLevelPair.cp2Target_holds
#print axioms Poincare4D.ActualCommonLevelPair.cp1Target_holds
#print axioms Poincare4D.ActualCommonLevelPair.cp2Target_holds
#check @Poincare4D.ActualCommonLevelPair.cp3Target_holds
#print axioms Poincare4D.ActualCommonLevelPair.cp3Target_holds
#print Poincare4D.ActualCommonLevelPair.AdjacentGap

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D Poincare4D.ProperMorseHandleAttachment Poincare4D.ProperMorseHandleCharts
open Poincare4D.ActualSmoothMorseNormalProducts Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport
open Poincare4D.RegularLevelSmoothTransport Poincare4D.CountableMorseSupplier Poincare4D.FramedSphereTransport
open Poincare4D.RegularMorseSphereLevels Poincare4D.ActualCommonLevelPair Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualDETLevelComponent Poincare4D.ActualMorseLevelSpheres

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! Expanded raw consumers. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) : cp1Target U g :=
  cp1Target_holds

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    (A : OriginalMorseData U g f₀ f₁) {c₂ c₃ : ℝ}
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g) (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (G : AdjacentGap U g f₀ f₁ c₂ c₃) :
    ∃ (a b : ℝ) (R : RegularBand U g a b) (B : SmoothTransportFamily U g A.smooth a b R)
      (hs₂ : c₂+(handleRadius (gapChart D₂ (sub_pos.2 G.lt)))^2/2 ∈ Icc a b)
      (hs₃ : c₃-handleHeight (gapChart D₃ (sub_pos.2 G.lt)) ∈ Icc a b) (hm : (c₂+c₃)/2 ∈ Icc a b),
      Icc a b ⊆ Ioo c₂ c₃ ∧
      IsClosedEmbedding (bandBeltSphere (gapChart D₂ (sub_pos.2 G.lt)) hs₂ B ((c₂+c₃)/2) hm) ∧
      IsClosedEmbedding (bandAttachingSphere (gapChart D₃ (sub_pos.2 G.lt)) hs₃ B ((c₂+c₃)/2) hm) := by
  obtain ⟨a, b, hs₂, hs₃, hm, -, -, hsub, -, -, -, R, B, h₂, h₃, -⟩ := cp2Target_holds f₀ f₁ A D₂ D₃ G
  obtain ⟨-, e₂, -⟩ := h₂
  obtain ⟨-, e₃, -⟩ := h₃
  exact ⟨a, b, R, B, hs₂, hs₃, hm, hsub, e₂, e₃⟩

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ) : cp2Target U g f₀ f₁ :=
  cp2Target_holds f₀ f₁

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    [SecondCountableTopology P] (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ) :
    cp3Target U g f₀ f₁ :=
  cp3Target_holds f₀ f₁

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    [SecondCountableTopology P] {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    (A : OriginalMorseData U g f₀ f₁) {c₂ c₃ : ℝ}
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g) (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (G : AdjacentGap U g f₀ f₁ c₂ c₃) :
    ∃ (a b : ℝ) (R : RegularBand U g a b) (B : SmoothTransportFamily U g A.smooth a b R)
      (hs₂ : c₂+(handleRadius (gapChart D₂ (sub_pos.2 G.lt)))^2/2 ∈ Icc a b) (hm : (c₂+c₃)/2 ∈ Icc a b),
      ComponentEnvironment U g ((c₂+c₃)/2)
        (bandBeltSphere (gapChart D₂ (sub_pos.2 G.lt)) hs₂ B ((c₂+c₃)/2) hm spherePoint3) ∧
      ∃ β : C(CellBoundary 3, LevelComponent U g ((c₂+c₃)/2)
          (bandBeltSphere (gapChart D₂ (sub_pos.2 G.lt)) hs₂ B ((c₂+c₃)/2) hm spherePoint3)),
        IsClosedEmbedding β ∧ ∀ u, (β u).val = bandBeltSphere (gapChart D₂ (sub_pos.2 G.lt)) hs₂ B ((c₂+c₃)/2) hm u := by
  obtain ⟨a, b, hs₂, -, hm, -, -, -, R, B, -, -, hE, hβ, -⟩ := cp3Target_holds f₀ f₁ A D₂ D₃ G
  exact ⟨a, b, R, B, hs₂, hm, hE, hβ⟩
