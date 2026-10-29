import OriginalCanonicalBoundaryJetTarget
import Lean

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualOriginalSameCapCanonicalRealization
open ActualOriginalCanonicalBoundaryJet
open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualTruncatedThirdCoreIncidence (betaPt)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Retain the SAME normalization and SAME existing comparison D; append only
its actual OLD-map normal derivative formula from the all-w frontier equality. -/
theorem normalizedRealizedWithBoundaryJet_of_operator
    (hOperator : canonicalBoundaryOperatorTarget)
    (cap : ℂ → X) {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {U : Set X}
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source)
    (hNorm : NormalizedRealizedWithMarkedComparison cap P G U c β) :
    NormalizedRealizedWithBoundaryJet cap P G U c β := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,?_⟩
  intro M
  obtain ⟨D⟩ := hcompare M
  exact ⟨D,hOperator X cap P G G' c β M hsource hfront D⟩

/-- Forget only the old-map derivative formula, returning the SAME D. -/
theorem normalizedRealizedWithBoundaryJet_forget
    (cap : ℂ → X) {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {U : Set X}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} :
    NormalizedRealizedWithBoundaryJet cap P G U c β →
      NormalizedRealizedWithMarkedComparison cap P G U c β := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,?_⟩
  intro M
  obtain ⟨D,_hoperator⟩ := hcompare M
  exact ⟨D⟩

/-- Conditional ready upgrade with unchanged actual original cap, full ledger,
selected normalization, every cut in the same U, and marked-frame nonemptiness. -/
theorem originalCanonicalBoundaryJetFromReady_of_operator
    (hOperator : canonicalBoundaryOperatorTarget) :
    originalCanonicalBoundaryJetFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  unfold OriginalSameCapMarkedComparisonReady at hReady
  unfold OriginalCanonicalBoundaryJetReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hRest⟩
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  have hsource : ∀ u : Circle, ((u:ℂ),(β:ℂ))∈(ieMarkedChart T v hT j).source := by
    intro u
    exact ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
      (ActualCassonMarkedNullityNextSpec.unit_mem_annulus u β)
  refine ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,?_⟩
  revert hRest
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithBoundaryJet_of_operator hOperator cap
    (ieMarkedChart T v hT j) (β:ℂ) hsource h.1,h.2⟩

/-- Conditional original pair, retaining the original F/g and every old field. -/
theorem originalCanonicalBoundaryJetPair_of_operator
    (hOperator : canonicalBoundaryOperatorTarget) :
    originalCanonicalBoundaryJetPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    originalSameCapMarkedComparisonPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalCanonicalBoundaryJetFromReady_of_operator hOperator T hT w g hReady⟩

theorem originalCanonicalBoundaryJetForget : originalCanonicalBoundaryJetForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalCanonicalBoundaryJetReady OriginalSameCapMarkedComparisonReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithBoundaryJet_forget _ h.1,h.2⟩

theorem originalCanonicalBoundaryJetPairForget : originalCanonicalBoundaryJetPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalCanonicalBoundaryJetForget T hT w g hReady⟩

end Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly
#print axioms Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetFromReady_of_operator
#print axioms Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetPair_of_operator
#print axioms Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetForget
#print axioms Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetPairForget

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count := 0
  let mut gen := 0
  let mut priv := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `OriginalCanonicalBoundaryJetAssembly
    if m == `OriginalCanonicalBoundaryJetAssembly then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if n.isInternalDetail then gen := gen+1
      if isPrivateName n then priv := priv+1
      liftIO <| IO.println s!"CBJET_ASSEMBLY_AUDIT {n} {axs}"
  for (producer,target,conditional) in #[
      (`Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetFromReady_of_operator,
        `Poincare4D.ActualOriginalCanonicalBoundaryJet.originalCanonicalBoundaryJetFromReadyTarget,true),
      (`Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetPair_of_operator,
        `Poincare4D.ActualOriginalCanonicalBoundaryJet.originalCanonicalBoundaryJetPairTarget,true),
      (`Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetForget,
        `Poincare4D.ActualOriginalCanonicalBoundaryJet.originalCanonicalBoundaryJetForgetTarget,false),
      (`Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetPairForget,
        `Poincare4D.ActualOriginalCanonicalBoundaryJet.originalCanonicalBoundaryJetPairForgetTarget,false)] do
    let some ci := env.find? producer | throwError "Missing assembly producer {producer}"
    if conditional then
      match ci.type with
      | .forallE _ domain body _ =>
        unless domain == mkConst `Poincare4D.ActualOriginalCanonicalBoundaryJet.canonicalBoundaryOperatorTarget &&
            body == mkConst target do throwError "Conditional raw changed {producer}"
      | _ => throwError "Expected exactly one operator hypothesis {producer}"
    else
      unless ci.type == mkConst target do throwError "Forget raw changed {producer}"
    liftIO <| IO.println s!"CBJET_ASSEMBLY_EXACT_RAW {producer} {target} CONDITIONAL {conditional}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetFromReady_of_operator,
    `Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetPair_of_operator,
    `Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetForget,
    `Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.originalCanonicalBoundaryJetPairForget]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[
    `Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.normalizedRealizedWithBoundaryJet_of_operator,
    `Poincare4D.ActualOriginalCanonicalBoundaryJetAssembly.normalizedRealizedWithBoundaryJet_forget,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonPairTarget_holds,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,
    `Poincare4D.ActualCassonMarkedNullityNextSpec.unit_mem_annulus,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.NormalizedRealizedWithMarkedComparison,
    `Poincare4D.ActualOriginalCanonicalBoundaryJet.NormalizedRealizedWithBoundaryJet,
    `Poincare4D.ActualOriginalCanonicalBoundaryJet.canonicalBoundaryOperatorTarget,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.NormalizedMarkedComparison,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.OriginalSameCapMarkedComparisonReady,
    `Poincare4D.ActualOriginalCanonicalBoundaryJet.OriginalCanonicalBoundaryJetReady,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.H,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.NormalizedMarkedComparison.transition] do
    unless seen.contains n do throwError "Missing actual assembly supplier {n}"
    liftIO <| IO.println s!"CBJET_ASSEMBLY_USES {n}"
  liftIO <| IO.println s!"CBJET_ASSEMBLY_ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
