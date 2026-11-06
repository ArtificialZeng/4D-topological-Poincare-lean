import DesignOpenCharts
import WhiteheadStages
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualDesignOpenCharts
  let S4b := `Poincare4D.ActualDesignDatum
  let B := `Poincare4D.ActualSignedRamifiedDesignBridge
  let P := `Poincare4D.ActualDepthDesign
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `childOpenChartTarget, `DesignOpenChartsTarget),
    (N ++ `openStageChartTarget, `DesignOpenChartsTarget),
    (N ++ `toPair, `DesignOpenChartsTarget),
    (S4b ++ `childChart, `DesignDatum),
    (S4b ++ `stdPattern_eq_chart, `DesignDatum),
    (`Poincare4D.BingShrinking.Whitehead.tubeChart, `WhiteheadTube),
    (`Poincare4D.BingShrinking.Whitehead.mem_tubeChart_source, `WhiteheadTube),
    (`Poincare4D.BingShrinking.Whitehead.levelProd, `WhiteheadStages),
    (`AddCircle.homeomorphCircle', `Mathlib.Analysis.SpecialFunctions.Complex.Circle),
    (B ++ `signedTubeParam₀, `ActualSignedCoface),
    (P ++ `stdPattern, `DepthDesignContract),
    (P ++ `stdPath, `DepthDesignContract),
    (P ++ `stdPattern_interior, `DepthTubes)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`DesignOpenChartsTarget, `DesignOpenCharts]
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
  for (p, t) in #[(N ++ `childOpenChart_holds, N ++ `childOpenChartTarget),
      (N ++ `openStageChart_holds, N ++ `openStageChartTarget)] do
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
      (N ++ `childHomeo_toPair, `Complex.arg_real_mul),
      (N ++ `childHomeo_toPair, `Poincare4D.ActualMultiChildFramed.cofaceHomeomorph_symm_apply),
      (N ++ `stepChart_toPair, S4b ++ `stdPattern_eq_chart),
      (N ++ `stepChart_toPair, N ++ `childHomeo_toPair),
      (N ++ `stepChart_source, `Poincare4D.BingShrinking.Whitehead.mem_tubeChart_source),
      (N ++ `stepChart_maps, P ++ `stdPattern_interior),
      (N ++ `openStage_props, N ++ `stepChart_toPair),
      (N ++ `openStageChart_holds, N ++ `openStage_props)] do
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
  let mut stack : Array Name := #[N ++ `childOpenChart_holds, N ++ `openStageChart_holds]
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
  liftIO <| IO.println "DESIGN_OPEN_CHARTS_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "DESIGN_OPEN_CHARTS_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignOpenChartsAudit

open Set Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualDepthDesign
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- **Exact raw consumer, the `levelProd` input.** Along the ORIGINAL tree, every standard stage parametrization is,
on the closed model torus `{‖z‖ ≤ 2}`, the restriction of a 3D chart `e`. For every level homeomorphism `h`, the 4D
chart `Whitehead.levelProd e h` then contains the 4D model set `{p | ‖p.2.2‖ ≤ 2}` in its source. -/
theorem exact_raw_levelProd_input (T : LevelTree) (D : ℕ) (w : Vertex T D) (h : ℝ ≃ₜ ℝ) :
    ∃ e : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ),
      (∀ a : Parameters, e (a.1, (a.2 : ℂ)) = ((stdPath T D w a).1, ((stdPath T D w a).2 : ℂ))) ∧
      {p : Poincare4D.BingShrinking.Whitehead.Ambient | ‖p.2.2‖ ≤ 2} ⊆
        (Poincare4D.BingShrinking.Whitehead.levelProd e h).source := by
  obtain ⟨e, hs, ha, -⟩ := Poincare4D.ActualDesignOpenCharts.openStageChart_holds T D w
  exact ⟨e, ha, fun p hp => hs (show (p.1, p.2.2) ∈ {x : Real.Angle × ℂ | ‖x.2‖ ≤ 2} from hp)⟩

end Poincare4D.ActualDesignOpenChartsAudit

#print axioms Poincare4D.ActualDesignOpenCharts.childOpenChart_holds
#print axioms Poincare4D.ActualDesignOpenCharts.openStageChart_holds
#print axioms Poincare4D.ActualDesignOpenChartsAudit.exact_raw_levelProd_input
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ActualDesignOpenChartsAudit.exact_raw_levelProd_input
  let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw consumer {n}"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Poincare4D.ActualDesignOpenCharts.openStageChart_holds do
      throwError "Consumer does not consume openStageChart_holds"
  | _ => throwError "Consumer is not a theorem"
  liftIO <| IO.println "DESIGN_OPEN_CHARTS_EXACT_RAW_CONSUMER_PASS"
