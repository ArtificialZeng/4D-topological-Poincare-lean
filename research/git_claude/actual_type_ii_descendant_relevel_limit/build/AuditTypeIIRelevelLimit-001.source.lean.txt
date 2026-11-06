import TypeIIRelevelLimitLiteral
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRelevelStep
  let DT := `Poincare4D.ActualTypeIIDescendantTrace
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  let W := `Poincare4D.BingShrinking.Whitehead
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `relevelLimitTarget, `TypeIIRelevelLimitTarget),
    (N ++ `relevelLimitBaseTarget, `TypeIIRelevelLimitTarget),
    (N ++ `relevelLimitFullLiteralTarget, `TypeIIRelevelLimitFullLiteralTarget),
    (N ++ `StageInv, `TypeIIRelevelStepTarget),
    (N ++ `relevelBaseTarget, `TypeIIRelevelStepTarget),
    (N ++ `relevelStep_holds, `TypeIIRelevelStep),
    (N ++ `relevelBase_holds, `TypeIIRelevelStep),
    (DT ++ `Desc, `TypeIIDescendantTraceTarget),
    (DT ++ `par, `TypeIIDescendantTraceTarget),
    (DT ++ `descPiece, `TypeIIDescendantTraceTarget),
    (DT ++ `eqDesc0, `TypeIIDescendantTrace),
    (FH ++ `hatch, `TypeIIFirstHeightTarget),
    (W ++ `exists_uniform_limit, `WhiteheadSpanningDiskReLevel)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIRelevelLimitTarget, `TypeIIRelevelLimitFullLiteralTarget, `TypeIIRelevelLimitSequence,
    `TypeIIRelevelLimitAnalysis, `TypeIIRelevelLimitBase, `TypeIIRelevelLimitLiteral]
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
  for (p, t) in #[(N ++ `relevelLimit_holds, N ++ `relevelLimitTarget),
      (N ++ `relevelLimitBase_holds, N ++ `relevelLimitBaseTarget),
      (N ++ `relevelLimitFullLiteral_holds, N ++ `relevelLimitFullLiteralTarget)] do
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
      (N ++ `step_exists, N ++ `relevelStep_holds),
      (N ++ `stepQ, N ++ `step_exists),
      (N ++ `next, N ++ `stepQ),
      (N ++ `next, N ++ `stepQ_spec),
      (N ++ `seqR, N ++ `stepQ),
      (N ++ `seqState, N ++ `next),
      (N ++ `seq_step, N ++ `stepQ_spec),
      (N ++ `relevelLimit_holds, N ++ `seqR),
      (N ++ `relevelLimit_holds, N ++ `seqState),
      (N ++ `seq_summable, `summable_geometric_two),
      (N ++ `seq_tail, `tsum_geometric_two),
      (N ++ `seq_tail, N ++ `seq_eps_geom),
      (N ++ `relevelLimit_holds, W ++ `exists_uniform_limit),
      (N ++ `relevelLimit_holds, `tendsto_sum_nat_add),
      (N ++ `relevelLimit_holds, N ++ `seq_summable),
      (N ++ `relevelLimit_holds, N ++ `seq_tail),
      (N ++ `relevelLimit_holds, N ++ `seq_step),
      (N ++ `relevelLimit_holds, N ++ `seq_fixed_off_hatches),
      (N ++ `relevelLimitBase_holds, N ++ `relevelBase_holds),
      (N ++ `relevelLimitBase_holds, N ++ `relevelLimit_holds),
      (N ++ `relevelLimitFullLiteral_holds, N ++ `relevelLimitBase_holds)] do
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
  let mut stack : Array Name := #[N ++ `relevelLimit_holds, N ++ `relevelLimitBase_holds,
    N ++ `relevelLimitFullLiteral_holds]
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
  liftIO <| IO.println "TYPE_II_RELEVEL_LIMIT_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_RELEVEL_LIMIT_ALL_OWNED_STD3_SAFETY_PASS"

#print axioms Poincare4D.ActualTypeIIRelevelStep.relevelLimit_holds
#print axioms Poincare4D.ActualTypeIIRelevelStep.relevelLimitBase_holds
#print axioms Poincare4D.ActualTypeIIRelevelStep.relevelLimitFullLiteral_holds
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for (n, p) in #[(`Poincare4D.ActualTypeIIRelevelStep.relevelLimitFullLiteral_holds,
        `Poincare4D.ActualTypeIIRelevelStep.relevelLimitBase_holds),
      (`Poincare4D.ActualTypeIIRelevelStep.relevelLimitBase_holds,
        `Poincare4D.ActualTypeIIRelevelStep.relevelBase_holds),
      (`Poincare4D.ActualTypeIIRelevelStep.relevelLimitBase_holds,
        `Poincare4D.ActualTypeIIRelevelStep.relevelLimit_holds)] do
    let some ci := env.find? n | throwError "Missing exact literal consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact literal consumer {n}"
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
  liftIO <| IO.println "TYPE_II_RELEVEL_LIMIT_EXACT_LITERAL_CONSUMER_PASS"

namespace Poincare4D.ActualTypeIIRelevelLimitAudit

/-- Occurrences of a constant in an expression (audit helper, not an owned declaration). -/
def countConstIn (c : Lean.Name) : Lean.Expr → Nat
  | .const n _ => if n == c then 1 else 0
  | .app f a => countConstIn c f + countConstIn c a
  | .lam _ t b _ => countConstIn c t + countConstIn c b
  | .forallE _ t b _ => countConstIn c t + countConstIn c b
  | .letE _ t v b _ => countConstIn c t + countConstIn c v + countConstIn c b
  | .mdata _ e => countConstIn c e
  | .proj _ _ e => countConstIn c e
  | _ => 0

/-- **Definitional equivalence of the raw base consumer and the complete literal**, checked in Lean. -/
theorem limitBase_iff_fullLiteral :
    Poincare4D.ActualTypeIIRelevelStep.relevelLimitBaseTarget ↔
      Poincare4D.ActualTypeIIRelevelStep.relevelLimitFullLiteralTarget := Iff.rfl

end Poincare4D.ActualTypeIIRelevelLimitAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRelevelStep
  let owned : Array Name := #[`TypeIIRelevelLimitSequence, `TypeIIRelevelLimitAnalysis, `TypeIIRelevelLimitBase,
    `TypeIIRelevelLimitLiteral]
  let valOf (n : Name) : Option Expr := match env.find? n with
    | some (.thmInfo v) => some v.value
    | some (.defnInfo v) => some v.value
    | _ => none
  -- (1) a single retained choice of Next: `Classical.choose` occurs exactly once, in `stepQ`, and nowhere else
  let some vq := valOf (N ++ `stepQ) | throwError "Missing stepQ"
  unless Poincare4D.ActualTypeIIRelevelLimitAudit.countConstIn `Classical.choose vq == 1 do
    throwError "stepQ is not exactly one Classical.choose"
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if n != N ++ `stepQ then
        if let some v := valOf n then
          if Poincare4D.ActualTypeIIRelevelLimitAudit.countConstIn `Classical.choose v != 0 then
            throwError "Another owned declaration chooses: {n}"
  -- (2) one original base invocation, following generated auxiliary proofs
  let p := N ++ `relevelLimitBase_holds
  let some vb := valOf p | throwError "Missing base proof"
  let mut total := Poincare4D.ActualTypeIIRelevelLimitAudit.countConstIn (N ++ `relevelBase_holds) vb
  for c in vb.getUsedConstants do
    if p.isPrefixOf c && c != p then
      if let some v := valOf c then
        total := total + Poincare4D.ActualTypeIIRelevelLimitAudit.countConstIn (N ++ `relevelBase_holds) v
  unless total == 1 do throwError "relevelBase_holds is invoked {total} times, expected exactly once"
  -- (3) the definitional equivalence theorem is present and standard
  let some ci := env.find? `Poincare4D.ActualTypeIIRelevelLimitAudit.limitBase_iff_fullLiteral
    | throwError "Missing definitional equivalence"
  let axs ← collectAxioms ci.name
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
    throwError "Equivalence uses nonstandard axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.isAppOf `Iff.rfl || v.value.getUsedConstants.contains `Iff.rfl do
      throwError "Equivalence is not by Iff.rfl"
  | _ => throwError "Equivalence is not a theorem"
  liftIO <| IO.println "TYPE_II_RELEVEL_LIMIT_SINGLE_NEXT_CHOICE_PASS"
  liftIO <| IO.println "TYPE_II_RELEVEL_LIMIT_ONE_BASE_INVOCATION_PASS"
  liftIO <| IO.println "TYPE_II_RELEVEL_LIMIT_RAW_FULL_LITERAL_DEFEQ_PASS"
