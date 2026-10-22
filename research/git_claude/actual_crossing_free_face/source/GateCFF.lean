import CrossingFreeFace
import Lean

/-! Strict all-owned gate for CL-ACTUAL-CROSSING-FREE-FACE (contract `1286bddc9`, frozen target `6a11f7c51`). It
audits ALL declarations, including private and generated ones, in the owned modules. It THROWS on a nonstandard axiom
dependency, an owned axiom, or an unsafe/partial/implementedBy declaration. The final examples are expanded raw
consumers. The last one starts from ORIGINAL data and discharges, for the ACTUAL crossing, the previously frozen
`RelativeMarkedTrace.CrossingFreeFaceLevel` (`8db01e054`) at EVERY interior critical point, together with the cell-copy
level. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CrossingFreeFace, `CrossingFreeFaceTarget]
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

#check @Poincare4D.CrossingFreeFace.crossingFreeFaceTarget_holds
#print axioms Poincare4D.CrossingFreeFace.crossingFreeFaceTarget_holds
#print axioms Poincare4D.CrossingFreeFace.endpoint_level
#print axioms Poincare4D.CrossingFreeFace.pasting_free_face_level
#print axioms Poincare4D.CrossingFreeFace.actualCut_free_level

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ProperMorseHandleCharts Poincare4D.ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment Poincare4D.RelativeMarkedTrace Poincare4D.CrossingFreeFace

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! Expanded raw consumers. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    crossingFreeFaceTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  crossingFreeFaceTarget_holds

/-- From ORIGINAL data: the ACTUAL crossing discharges the frozen L2c-i `CrossingFreeFaceLevel` at EVERY interior
critical point, and its adjunction map sends every cut free-face cell copy into the outgoing level. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) {c' : ℝ} (D₂ : MorseChart 5 2 two_le_five c' fiveModel g) :
    ∃ (ρ : ℝ) (A : JointRoundings F c ρ)
      (e : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
        ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _))
      (a : A.cut.adjunction ≃ₜ ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _)),
      (∀ x, g x.val ≤ c - A.b → (e x).val = x.val) ∧
      (∀ p : InteriorAt (g:=g) (u:=u) (v:=v) c, CrossingFreeFaceLevel F c ρ A e p) ∧
      (∀ (p : InteriorAt (g:=g) (u:=u) (v:=v) c), ∀ q ∈ cutFreeFace F c p,
        g (a (A.cut.cellCopy ⟨.inl p, q⟩)).val = c + A.b/4) := by
  obtain ⟨ρ, A, S, E, e, a, -, -, -, -, hefix, -, -, -, -, -, -, -, -, -, hlevel, hcell⟩ :=
    crossingFreeFaceTarget_holds A₀ F hends c hc D₂
  exact ⟨ρ, A, e, a, hefix, hlevel, hcell⟩
