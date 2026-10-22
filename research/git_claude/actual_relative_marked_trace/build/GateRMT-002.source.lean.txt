import RelativeMarkedTrace
import RelativeMarkedFace
import Lean

/-! Strict all-owned gate for CL-ACTUAL-RELATIVE-MARKED-TRACE (contract `99bf4bc3f`, frozen targets `28d722b44` and
`8db01e054`).
It audits ALL declarations, including private and generated ones, in the owned modules. It THROWS on a nonstandard
axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration. The final examples are expanded raw
consumers. The last one starts from ORIGINAL data and the original crossing data `F`, and extracts the deep-fixed
relative marked trace `H` over the EXISTING whole crossing, together with its forward/inverse dome-face equations
for every normal parameter. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name :=
    #[`RelativeMarkedTrace, `RelativeMarkedTraceTarget, `RelativeMarkedFace, `RelativeMarkedFaceTarget]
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

#check @Poincare4D.RelativeMarkedTrace.relativeCollarTarget_holds
#check @Poincare4D.RelativeMarkedTrace.relativeMarkedTraceTarget_holds
#print axioms Poincare4D.RelativeMarkedTrace.relativeCollarTarget_holds
#print axioms Poincare4D.RelativeMarkedTrace.relativeMarkedTraceTarget_holds
#check @Poincare4D.RelativeMarkedTrace.cutCellDomeTarget_holds
#print axioms Poincare4D.RelativeMarkedTrace.cutCellDomeTarget_holds
#print Poincare4D.RelativeMarkedTrace.CrossingFreeFaceLevel
#print Poincare4D.RelativeMarkedTrace.FreeFaceTubeCorrection

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D Poincare4D.ProperMorseHandleAttachment Poincare4D.ProperMorseHandleCharts
open Poincare4D.ActualSmoothMorseNormalProducts Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport
open Poincare4D.RegularLevelSmoothTransport Poincare4D.CountableMorseSupplier Poincare4D.FramedSphereTransport
open Poincare4D.ActualCommonLevelPair Poincare4D.ActualMorseLevelSpheres Poincare4D.RelativeMarkedTrace
open Poincare4D.ProperJointHandles Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualJointRoundingContract

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! Expanded raw consumers. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ}
    {R : RegularBand U g lo hi} {c₂ : ℝ} :
    relativeCollarTarget (U := U) (g := g) (hg := hg) (R := R) (c₂ := c₂) :=
  relativeCollarTarget_holds

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    relativeMarkedTraceTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  relativeMarkedTraceTarget_holds

/-- From ORIGINAL data: over the EXISTING actual crossing, a deep-fixed relative trace onto the dome-face sublevel,
which carries the crossing's B-collared outgoing face onto the literal dome face for EVERY normal parameter. -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) {c₃ : ℝ}
    (D₂ : MorseChart 5 2 two_le_five c fiveModel g) (G : AdjacentGap U g f₀ f₁ c c₃)
    (hdome : c+(handleRadius D₂)^2/2 < c₃) :
    ∃ (ρ : ℝ) (A : JointRoundings F c ρ)
      (H : A.cut.adjunction ≃ₜ ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P)))),
      (∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (H (A.cut.lowerCopy x)).val = x.val) ∧
      ∀ w : BeltTubeDomain D₂, ∃ z : A.cut.adjunction,
        (H z).val = (beltTubeMap D₂ w).val ∧ H.symm ⟨(beltTubeMap D₂ w).val, le_of_eq (beltTubeMap D₂ w).property⟩ = z := by
  obtain ⟨ρ, A, E, e, a, -, -, -, -, -, -, hℓs, lo, hi, R, B, ε, hs, hℓ, hhi, hε, hlo, hshi, -, -, -, -, ψ, H,
    -, -, hdeep, -, hface, hface', -, -⟩ := relativeMarkedTraceTarget_holds A₀ F hends c hc D₂ G hdome
  refine ⟨ρ, A, H, hdeep, fun w => ⟨_, congrArg Subtype.val (hface w), hface' w⟩⟩

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    cutCellDomeTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  cutCellDomeTarget_holds
