import DesignLevelTube
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualDesignLevelTube
  let S4b := `Poincare4D.ActualDesignDatum
  let B := `Poincare4D.ActualSignedRamifiedDesignBridge
  let P := `Poincare4D.ActualDepthDesign
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `signedChartTarget, `DesignLevelTubeTarget),
    (N ++ `stageLevelTubeTarget, `DesignLevelTubeTarget),
    (N ++ `signedChart, `DesignLevelTubeTarget),
    (N ++ `levelTubeParams, `DesignLevelTubeTarget),
    (N ++ `mirrorP, `DesignLevelTubeTarget),
    (S4b ++ `childChart, `DesignDatum),
    (S4b ++ `range_stdPattern_eq, `DesignDatum),
    (S4b ++ `prototypeTube_holds, `DesignDatum),
    (`Poincare4D.BingShrinking.Whitehead.tubeChart_mem_levelTube, `WhiteheadTube),
    (`Poincare4D.BingShrinking.Whitehead.levelTube, `LevelLoop),
    (`Poincare4D.BingShrinking.Whitehead.nearHomeomorphism_of_standardLevelStages, `LevelUnclasp),
    (B ++ `signedTubeParam₀, `ActualSignedCoface),
    (P ++ `stdPattern, `DepthDesignContract),
    (P ++ `stdPath, `DepthDesignContract)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`DesignLevelTubeTarget, `DesignLevelTube]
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
  for (p, t) in #[(N ++ `signedChart_holds, N ++ `signedChartTarget),
      (N ++ `stageLevelTube_holds, N ++ `stageLevelTubeTarget)] do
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
      (N ++ `tube_false_mem, `Poincare4D.BingShrinking.Whitehead.tubeChart_mem_levelTube),
      (N ++ `tube_false_mem, S4b ++ `prototypeTube_holds),
      (N ++ `stdPattern_subset, S4b ++ `range_stdPattern_eq),
      (N ++ `stdPattern_subset, N ++ `signedTube_true),
      (N ++ `isClosedEmbedding_signedChart, S4b ++ `isClosedEmbedding_childChart),
      (N ++ `signedChart_holds, S4b ++ `disjoint_childChart),
      (N ++ `signedChart_holds, S4b ++ `childChart_interior),
      (N ++ `stageLevelTube_holds, N ++ `stdPattern_subset)] do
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
  let mut stack : Array Name := #[N ++ `signedChart_holds, N ++ `stageLevelTube_holds]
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
  liftIO <| IO.println "DESIGN_LEVEL_TUBE_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "DESIGN_LEVEL_TUBE_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignLevelTubeAudit

open Set Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualDepthDesign
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- **Exact raw consumer.** Along the ORIGINAL tree, every point of a standard stage of depth `D + 1` is
`stdPath T D parent (χ b)`, for a parameter `b` whose literal `(θ, z)` lies in `levelTube (1/64)` around the standard
level-clasped loop. Here `χ` is a closed embedding, and the stage-`D + 1` standard tubes have this form for every
original vertex. -/
theorem exact_raw_level_tube_stage (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (a : Parameters) :
    ∃ χ : Parameters → Parameters, IsClosedEmbedding χ ∧
      ∃ b : Parameters, (b.1, (b.2 : ℂ)) ∈ Poincare4D.BingShrinking.Whitehead.levelTube (1 / 64) ∧
        stdPath T (D + 1) w a = stdPath T D (T.children D w).1 (χ b) := by
  obtain ⟨b, hb, hab⟩ := Poincare4D.ActualDesignLevelTube.stageLevelTube_holds T D w ⟨a, rfl⟩
  exact ⟨_, (Poincare4D.ActualDesignLevelTube.signedChart_holds _).1 _, b, hb, hab.symm⟩

end Poincare4D.ActualDesignLevelTubeAudit

#print axioms Poincare4D.ActualDesignLevelTube.signedChart_holds
#print axioms Poincare4D.ActualDesignLevelTube.stageLevelTube_holds
#print axioms Poincare4D.ActualDesignLevelTubeAudit.exact_raw_level_tube_stage
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.ActualDesignLevelTubeAudit.exact_raw_level_tube_stage
  let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw consumer {n}"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Poincare4D.ActualDesignLevelTube.stageLevelTube_holds do
      throwError "Consumer does not consume stageLevelTube_holds"
  | _ => throwError "Consumer is not a theorem"
  liftIO <| IO.println "DESIGN_LEVEL_TUBE_EXACT_RAW_CONSUMER_PASS"
