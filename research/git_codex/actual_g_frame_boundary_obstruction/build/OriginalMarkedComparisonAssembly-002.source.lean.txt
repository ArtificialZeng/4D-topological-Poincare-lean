import OriginalMarkedComparisonTarget
import OriginalMarkedBoundaryMain
import OriginalMarkedBoundaryForget
import Lean

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalMarkedComparisonAssembly
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualOriginalSameCapCanonicalRealization
open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualTruncatedThirdCoreIncidence (betaPt)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The selected old normalization and EVERY old cut stay fixed. The only
addition is the generic comparison callback for each independent marked frame. -/
theorem normalizedRealizedWithMarkedComparison_of_compare
    (hCompare : normalizedMarkedComparisonTarget)
    (cap : ℂ → X) (hd : ContMDiff IPlane JFour ∞ cap)
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source)
    (hNorm : NormalizedRealizedInside cap disk P G U) :
    NormalizedRealizedWithMarkedComparison cap P G U c β := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,?_⟩
  intro M
  exact hCompare X cap hd P G' (hFH.trans hH.symm) c β M hsource

/-- Forget only the callback, retaining the literal selected old normalization. -/
theorem normalizedRealizedWithMarkedComparison_forget
    (cap : ℂ → X) {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {U : Set X}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} :
    NormalizedRealizedWithMarkedComparison cap P G U c β →
      NormalizedRealizedInside cap disk P G U := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,_hcompare⟩
  exact ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts⟩

/-- Conditional original ready upgrade: all original witnesses are transported
unchanged; no normalization/cap/opposing map is selected a second time. -/
theorem originalSameCapMarkedComparisonFromReady_of_compare
    (hCompare : normalizedMarkedComparisonTarget) :
    originalSameCapMarkedComparisonFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  unfold OriginalSameCapMarkedBoundaryReady at hReady
  unfold OriginalSameCapMarkedComparisonReady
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
  exact fun h => ⟨normalizedRealizedWithMarkedComparison_of_compare hCompare cap hcap
    (ieMarkedChart T v hT j) (β:ℂ) hsource h.1,h.2⟩

/-- Conditional full original pair; SAME old F/g and complete marked ledger. -/
theorem originalSameCapMarkedComparisonPair_of_compare
    (hCompare : normalizedMarkedComparisonTarget) :
    originalSameCapMarkedComparisonPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    originalSameCapMarkedBoundaryPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalSameCapMarkedComparisonFromReady_of_compare hCompare T hT w g hReady⟩

theorem originalSameCapMarkedComparisonForget :
    originalSameCapMarkedComparisonForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalSameCapMarkedComparisonReady OriginalSameCapMarkedBoundaryReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithMarkedComparison_forget _ h.1,h.2⟩

theorem originalSameCapMarkedComparisonPairForget :
    originalSameCapMarkedComparisonPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalSameCapMarkedComparisonForget T hT w g hReady⟩

end Poincare4D.ActualOriginalMarkedComparisonAssembly
#print axioms Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonFromReady_of_compare
#print axioms Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonPair_of_compare
#print axioms Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonForget
#print axioms Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonPairForget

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
      | none => `OriginalMarkedComparisonAssembly
    if m == `OriginalMarkedComparisonAssembly then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if n.isInternalDetail then gen := gen+1
      if isPrivateName n then priv := priv+1
      liftIO <| IO.println s!"ASSEMBLY_AUDIT {n} {axs}"
  for (producer,target,conditional) in #[
      (`Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonFromReady_of_compare,
        `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonFromReadyTarget,true),
      (`Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonPair_of_compare,
        `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonPairTarget,true),
      (`Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonForget,
        `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonForgetTarget,false),
      (`Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonPairForget,
        `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedComparisonPairForgetTarget,false)] do
    let some ci := env.find? producer | throwError "Missing assembly producer {producer}"
    if conditional then
      match ci.type with
      | .forallE _ domain body _ =>
        unless domain == mkConst `Poincare4D.ActualOriginalSameCapBoundaryFrame.normalizedMarkedComparisonTarget &&
            body == mkConst target do throwError "Conditional raw changed {producer}"
      | _ => throwError "Expected exactly one comparison hypothesis {producer}"
    else
      unless ci.type == mkConst target do throwError "Forget raw changed {producer}"
    liftIO <| IO.println s!"ASSEMBLY_EXACT_RAW {producer} {target} CONDITIONAL {conditional}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonFromReady_of_compare,
    `Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonPair_of_compare,
    `Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonForget,
    `Poincare4D.ActualOriginalMarkedComparisonAssembly.originalSameCapMarkedComparisonPairForget]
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
    `Poincare4D.ActualOriginalMarkedComparisonAssembly.normalizedRealizedWithMarkedComparison_of_compare,
    `Poincare4D.ActualOriginalMarkedComparisonAssembly.normalizedRealizedWithMarkedComparison_forget,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryPairTarget_holds,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,
    `Poincare4D.ActualCassonMarkedNullityNextSpec.unit_mem_annulus,
    `Poincare4D.ActualOriginalSameCapCanonicalRealization.NormalizedRealizedInside,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.NormalizedRealizedWithMarkedComparison,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.normalizedMarkedComparisonTarget,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.OriginalSameCapMarkedBoundaryReady,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.OriginalSameCapMarkedComparisonReady,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.H,
    `Poincare4D.ActualGlobalPlumbingCompatibility.PlumbingJetData.free,
    `Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion.H] do
    unless seen.contains n do throwError "Missing actual assembly supplier {n}"
    liftIO <| IO.println s!"ASSEMBLY_USES {n}"
  liftIO <| IO.println s!"ASSEMBLY_ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
