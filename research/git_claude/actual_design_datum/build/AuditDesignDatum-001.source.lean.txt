import DesignDatum
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualDesignDatum
  let M := `Poincare4D.ActualMultiChildFramed
  let B := `Poincare4D.ActualSignedRamifiedDesignBridge
  let A := `Poincare4D.CassonDesignRealization.ArbitraryFinite
  let P := `Poincare4D.ActualDepthDesign
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `prototypeTubeTarget, `DesignDatumTarget),
    (N ++ `childChartTarget, `DesignDatumTarget),
    (N ++ `standardStagesTarget, `DesignDatumTarget),
    (M ++ `patternStd, `ActualMultiChildPattern),
    (M ++ `cofaceHomeomorph, `ActualMultiChildPattern),
    (M ++ `multiTarget, `ActualMultiChildContract),
    (B ++ `signedTubeParam₀, `ActualSignedCoface),
    (B ++ `parameterGauge, `ActualSignedCofaceContract),
    (`Poincare4D.ActualBoundaryPsi.target, `ActualBoundaryPsi),
    (`Poincare4D.BingShrinking.Whitehead.tubeChart, `WhiteheadTube),
    (P ++ `stdPattern, `DepthDesignContract),
    (P ++ `stdPath, `DepthDesignContract),
    (P ++ `interiorP, `DepthTubes)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`DesignDatumTarget, `DesignDatum]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0 + 1)
        count := count + 1
  -- exact frozen target types
  for (p, t) in #[(N ++ `prototypeTube_holds, N ++ `prototypeTubeTarget),
      (N ++ `childChart_holds, N ++ `childChartTarget),
      (N ++ `standardStages_holds, N ++ `standardStagesTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type {t}"
  -- direct consumption, following generated auxiliary proofs
  let usedBy (p : Name) : CommandElabM (Array Name) := do
    let body (n : Name) : Option (Array Name) :=
      match env.find? n with
      | some (.thmInfo v) => some v.value.getUsedConstants
      | some (.defnInfo v) => some v.value.getUsedConstants
      | _ => none
    let some b := body p | throwError "Missing proof body {p}"
    let mut acc := b
    let mut todo := b.filter (fun c => p.isPrefixOf c && c != p)
    let mut done : Array Name := #[p]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => p.isPrefixOf d && !done.contains d)
    pure acc
  for (p, c) in #[
      (N ++ `childPoint_normal, M ++ `phase_norm),
      (N ++ `injective_childPoint, A ++ `injective_targetBlock),
      (N ++ `disjoint_childChart, A ++ `disjoint_targetBlocks),
      (N ++ `childChart_interior, M ++ `block_base_lt),
      (N ++ `isClosedEmbedding_childChart, `Continuous.isClosedEmbedding),
      (N ++ `range_stdPattern_eq, N ++ `surjective_parameterGauge),
      (N ++ `childChart_holds, N ++ `stdPattern_eq_chart),
      (N ++ `childChart_holds, N ++ `disjoint_childChart),
      (N ++ `standardStages_holds, N ++ `disjoint_childChart),
      (N ++ `standardStages_holds, N ++ `isClosedEmbedding_childChart)] do
    unless (← usedBy p).contains c do throwError "{p} does not consume {c}"
  -- direct supplier frontier of the owned proofs: no shrinking, reembedding, nullity or standardness module
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none => `none
  let library := #["Mathlib", "Init", "Lean", "Std", "Batteries", "Aesop", "Qq", "Plausible", "ImportGraph",
    "LeanSearchClient", "ProofWidgets"]
  let bad := #["Shrink", "Bing", "Reembed", "Mitosis", "Nullity", "Standardness"]
  let isBad (m : Name) : Bool := bad.any (fun b => (m.toString.splitOn b).length > 1)
  let isLib (m : Name) : Bool := library.any (fun l => m.toString.startsWith l)
  let mut frontier : Std.HashSet Name := {}
  for (n, ci) in env.constants.toList do
    if owned.contains (modOf n) then
      let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
      for c in used do
        let m := modOf c
        unless owned.contains m || isLib m do
          if isBad m then throwError "Owned proof directly consumes {c} from excluded module {m}"
          frontier := frontier.insert m
  for m in frontier.toList do
    liftIO <| IO.println s!"DIRECT_SUPPLIER_MODULE\t{m}"
  -- full transitive closure, reported: excluded-name modules reached only through the frozen suppliers
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[N ++ `childChart_holds, N ++ `standardStages_holds, N ++ `prototypeTube_holds]
  let mut mods : Std.HashSet Name := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    mods := mods.insert (modOf n)
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do
        unless seen.contains c do stack := stack.push c
      if let some val := ci.value? (allowOpaque := true) then
        for c in val.getUsedConstants do
          unless seen.contains c do stack := stack.push c
  let mut projectMods := 0
  for m in mods.toList do
    unless isLib m do
      projectMods := projectMods + 1
      if isBad m then liftIO <| IO.println s!"CLOSURE_SUPPLIER_INTERNAL_MODULE\t{m}"
  liftIO <| IO.println s!"CLOSURE_PROJECT_MODULES\t{projectMods}"
  liftIO <| IO.println s!"TRANSITIVE_CLOSURE\t{seen.size}"
  for modName in owned do
    let k := counts.getD modName 0
    if k == 0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "DESIGN_DATUM_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "DESIGN_DATUM_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignDatumAudit

open Set Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualDepthDesign
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- **Exact raw consumer.** Along the ORIGINAL tree, each standard stage is the parent's parametrization composed with
a closed-embedded chart into the open solid torus `‖z‖ < 2`, followed by the literal prototype Whitehead tube
`tubeChart (θ, θ² · z)` (mirrored by conjugation for the opposite sign) and the gauge. Sibling charts are disjoint. -/
theorem exact_raw_charted_whitehead_stages (T : LevelTree) :
    ∃ chart : ∀ D, Vertex T (D + 1) → Parameters → Parameters,
      (∀ D w, IsClosedEmbedding (chart D w)) ∧
      (∀ D w b, ‖((chart D w b).2 : ℂ)‖ < 2) ∧
      (∀ D (w w' : Vertex T (D + 1)), (T.children D w).1 = (T.children D w').1 → w ≠ w' →
        Disjoint (range (chart D w)) (range (chart D w'))) ∧
      (∀ D (w : Vertex T (D + 1)), stdPath T (D + 1) w =
        stdPath T D (T.children D w).1 ∘ chart D w ∘
          signedTubeParam₀ (T.sign D (T.children D w).1 (T.children D w).2 ^^ true) ∘
          parameterGauge true (T.sign D (T.children D w).1 (T.children D w).2)) ∧
      (∀ b : Parameters, ((signedTubeParam₀ false b).1, ((signedTubeParam₀ false b).2 : ℂ)) =
        Poincare4D.BingShrinking.Whitehead.tubeChart (b.1, ((b.1.toCircle : Circle) : ℂ) ^ 2 * (b.2 : ℂ))) := by
  obtain ⟨chart, hemb, hint, hdisj, hrec⟩ := Poincare4D.ActualDesignDatum.standardStages_holds T
  exact ⟨chart, hemb, fun D w b => hint D w ⟨b, rfl⟩, hdisj, hrec,
    (Poincare4D.ActualDesignDatum.prototypeTube_holds).1⟩

end Poincare4D.ActualDesignDatumAudit

#print axioms Poincare4D.ActualDesignDatum.prototypeTube_holds
#print axioms Poincare4D.ActualDesignDatum.childChart_holds
#print axioms Poincare4D.ActualDesignDatum.standardStages_holds
#print axioms Poincare4D.ActualDesignDatumAudit.exact_raw_charted_whitehead_stages
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ActualDesignDatumAudit.exact_raw_charted_whitehead_stages
  let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw consumer {n}"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Poincare4D.ActualDesignDatum.standardStages_holds do
      throwError "Consumer does not consume standardStages_holds"
  | _ => throwError "Consumer is not a theorem"
  liftIO <| IO.println "DESIGN_DATUM_EXACT_RAW_CONSUMER_PASS"
