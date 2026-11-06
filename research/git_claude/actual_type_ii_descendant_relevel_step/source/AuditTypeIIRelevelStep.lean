import TypeIIRelevelStep
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRelevelStep
  let DT := `Poincare4D.ActualTypeIIDescendantTrace
  let CE := `Poincare4D.BingShrinking.Whitehead.CantorExit
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  let W := `Poincare4D.BingShrinking.Whitehead
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `StageInv, `TypeIIRelevelStepTarget),
    (N ++ `relevelStepTarget, `TypeIIRelevelStepTarget),
    (N ++ `relevelBaseTarget, `TypeIIRelevelStepTarget),
    (N ++ `relevelLiteralConsumerTarget, `TypeIIRelevelStepTarget),
    (N ++ `relevelFullLiteralTarget, `TypeIIRelevelFullLiteralTarget),
    (DT ++ `Desc, `TypeIIDescendantTraceTarget),
    (DT ++ `par, `TypeIIDescendantTraceTarget),
    (DT ++ `descPiece, `TypeIIDescendantTraceTarget),
    (DT ++ `descendantTrace_holds, `TypeIIDescendantTrace),
    (DT ++ `eqDesc0, `TypeIIDescendantTrace),
    (FH ++ `firstHeightMarginTarget, `TypeIIFirstHeightMarginTarget),
    (FH ++ `firstHeightMargin_holds, `TypeIIFirstHeightMargin),
    (FH ++ `common_margin, `TypeIIFirstHeightMargin),
    (CE ++ `cantorExitLevels, `WhiteheadCantorExit),
    (CE ++ `exists_exitLevels_near, `WhiteheadCantorExitDense),
    (`DS045CantorGapIntervals.closedGap, `CantorGapIntervals),
    (W ++ `exists_relevel_finset, `WhiteheadRotatedRelevel)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIRelevelStepTarget, `TypeIIRelevelFullLiteralTarget, `TypeIIRelevelStep]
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
  for (p, t) in #[(N ++ `relevelStep_holds, N ++ `relevelStepTarget),
      (N ++ `relevelBase_holds, N ++ `relevelBaseTarget),
      (N ++ `relevelLiteralConsumer_holds, N ++ `relevelLiteralConsumerTarget),
      (N ++ `relevelFullLiteral_holds, N ++ `relevelFullLiteralTarget)] do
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
      (N ++ `relevelStep_holds, W ++ `exists_relevel_finset),
      (N ++ `relevelStep_holds, CE ++ `exists_exitLevels_near),
      (N ++ `relevelStep_holds, DT ++ `descendantTrace_holds),
      (N ++ `relevelStep_holds, FH ++ `common_margin),
      (N ++ `relevelStep_holds, N ++ `exists_sep),
      (N ++ `relevelBase_holds, FH ++ `firstHeightMargin_holds),
      (N ++ `relevelBase_holds, N ++ `exists_sep),
      (N ++ `relevelLiteralConsumer_holds, N ++ `relevelBase_holds),
      (N ++ `relevelLiteralConsumer_holds, N ++ `relevelStep_holds),
      (N ++ `relevelFullLiteral_holds, N ++ `relevelBase_holds),
      (N ++ `relevelFullLiteral_holds, N ++ `relevelStep_holds)] do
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
  -- full transitive closure, reported
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[N ++ `relevelStep_holds, N ++ `relevelBase_holds, N ++ `relevelLiteralConsumer_holds, N ++ `relevelFullLiteral_holds]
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
  liftIO <| IO.println "TYPE_II_RELEVEL_STEP_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_RELEVEL_STEP_ALL_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.ActualTypeIIRelevelStep.relevelStep_holds
#print axioms Poincare4D.ActualTypeIIRelevelStep.relevelBase_holds
#print axioms Poincare4D.ActualTypeIIRelevelStep.relevelLiteralConsumer_holds
#print axioms Poincare4D.ActualTypeIIRelevelStep.relevelFullLiteral_holds
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualTypeIIRelevelStep.relevelLiteralConsumer_holds,
        `Poincare4D.ActualTypeIIRelevelStep.relevelBase_holds),
      (`Poincare4D.ActualTypeIIRelevelStep.relevelLiteralConsumer_holds,
        `Poincare4D.ActualTypeIIRelevelStep.relevelStep_holds),
      (`Poincare4D.ActualTypeIIRelevelStep.relevelFullLiteral_holds,
        `Poincare4D.ActualTypeIIRelevelStep.relevelBase_holds),
      (`Poincare4D.ActualTypeIIRelevelStep.relevelFullLiteral_holds,
        `Poincare4D.ActualTypeIIRelevelStep.relevelStep_holds)] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
    match ci with
    | .thmInfo v =>
      let used := v.value.getUsedConstants
      let aux := used.filter (fun c => n.isPrefixOf c)
      let mut all := used
      for a in aux do
        if let some (.thmInfo av) := env.find? a then all := all ++ av.value.getUsedConstants
      unless all.contains p do throwError "Consumer {n} does not consume {p}"
    | _ => throwError "Consumer {n} is not a theorem"
  liftIO <| IO.println "TYPE_II_RELEVEL_STEP_EXACT_LITERAL_CONSUMER_PASS"
