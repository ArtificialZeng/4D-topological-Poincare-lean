import TypeIIRefinedDepthOneRelevelLiteral
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRefinedRelevel
  let CD := `Poincare4D.ActualTypeIIComponentDescendant
  let RS := `Poincare4D.ActualTypeIIRelevelStep
  let CE := `Poincare4D.BingShrinking.Whitehead.CantorExit
  let RH := `Poincare4D.ActualTypeIIRamifiedHatch
  let W := `Poincare4D.BingShrinking.Whitehead
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  let DT := `Poincare4D.ActualTypeIIDescendantTrace
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `originalRefinedDepthOneRelevelTarget, `TypeIIRefinedDepthOneRelevelTarget),
    (N ++ `originalRefinedDepthOneRelevelFullLiteralTarget, `TypeIIRefinedDepthOneRelevelFullLiteralTarget),
    (RS ++ `relevelBaseTarget, `TypeIIRelevelStepTarget),
    (RS ++ `relevelBase_holds, `TypeIIRelevelStep),
    (RS ++ `StageInv, `TypeIIRelevelStepTarget),
    (RS ++ `exists_sep, `TypeIIRelevelStep),
    (FH ++ `common_margin, `TypeIIFirstHeightMargin),
    (CE ++ `exists_exitLevels_near, `WhiteheadCantorExitDense),
    (W ++ `exists_relevel_finset, `WhiteheadRotatedRelevel),
    (CD ++ `componentDescendant_holds, `TypeIIComponentDescendantCore),
    (CD ++ `liftVertex, `TypeIIComponentDescendantTarget),
    (RH ++ `ramifiedComponent_holds, `TypeIIRamifiedComponents),
    (RH ++ `phaseBudget, `TypeIIRamifiedHatchTarget),
    (DT ++ `Desc, `TypeIIDescendantTraceTarget),
    (DT ++ `par, `TypeIIDescendantTraceTarget),
    (DT ++ `descPiece, `TypeIIDescendantTraceTarget),
    (DT ++ `isCompact_descPiece, `TypeIIDescendantTrace),
    (DT ++ `disjoint_descPiece, `TypeIIDescendantTrace),
    (DT ++ `desc_nested, `TypeIIDescendantTrace)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIRefinedDepthOneRelevelTarget, `TypeIIRefinedDepthOneRelevelFullLiteralTarget,
    `TypeIIRefinedDepthOneRelevelGeometry, `TypeIIRefinedDepthOneRelevelCore, `TypeIIRefinedDepthOneRelevelLiteral]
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
  for (p, t) in #[(N ++ `refinedRelevel_holds, N ++ `originalRefinedDepthOneRelevelTarget),
      (N ++ `refinedRelevelFullLiteral_holds, N ++ `originalRefinedDepthOneRelevelFullLiteralTarget)] do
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
      (N ++ `firstDisk_sub, RH ++ `ramifiedComponent_holds),
      (N ++ `refined_geometry, CD ++ `componentDescendant_holds),
      (N ++ `refined_geometry, N ++ `firstDisk_sub),
      (N ++ `refined_geometry, N ++ `routing_one),
      (N ++ `refined_geometry, N ++ `routing_zero),
      (N ++ `refined_geometry, DT ++ `isCompact_descPiece),
      (N ++ `refined_geometry, DT ++ `disjoint_descPiece),
      (N ++ `refined_geometry, DT ++ `desc_nested),
      (N ++ `refinedRelevel_holds, RS ++ `relevelBase_holds),
      (N ++ `refinedRelevel_holds, N ++ `refined_geometry),
      (N ++ `refinedRelevel_holds, CE ++ `exists_exitLevels_near),
      (N ++ `refinedRelevel_holds, W ++ `exists_relevel_finset),
      (N ++ `refinedRelevel_holds, RS ++ `exists_sep),
      (N ++ `refinedRelevel_holds, FH ++ `common_margin),
      (N ++ `refinedRelevelFullLiteral_holds, N ++ `refinedRelevel_holds)] do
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
  let mut stack : Array Name := #[N ++ `refinedRelevel_holds, N ++ `refinedRelevelFullLiteral_holds]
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
  liftIO <| IO.println "TYPE_II_REFINED_RELEVEL_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_REFINED_RELEVEL_ALL_OWNED_STD3_SAFETY_PASS"

namespace Poincare4D.ActualTypeIIRefinedRelevelAudit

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

theorem refined_iff_fullLiteral :
    Poincare4D.ActualTypeIIRefinedRelevel.originalRefinedDepthOneRelevelTarget ↔
      Poincare4D.ActualTypeIIRefinedRelevel.originalRefinedDepthOneRelevelFullLiteralTarget := Iff.rfl

end Poincare4D.ActualTypeIIRefinedRelevelAudit

#print axioms Poincare4D.ActualTypeIIRefinedRelevel.refinedRelevel_holds
#print axioms Poincare4D.ActualTypeIIRefinedRelevel.refinedRelevelFullLiteral_holds
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRefinedRelevel
  let valOf (n : Name) : Option Expr := match env.find? n with
    | some (.thmInfo v) => some v.value
    | some (.defnInfo v) => some v.value
    | _ => none
  let withAux (p : Name) : Array Expr := Id.run do
    let some vb := valOf p | return #[]
    let mut out := #[vb]
    for c in vb.getUsedConstants do
      if p.isPrefixOf c && c != p then
        if let some v := valOf c then out := out.push v
    return out
  -- the accepted base is invoked exactly once
  let tgt := `Poincare4D.ActualTypeIIRelevelStep.relevelBase_holds
  let total := (withAux (N ++ `refinedRelevel_holds)).foldl
    (fun s v => s + Poincare4D.ActualTypeIIRefinedRelevelAudit.countConstIn tgt v) 0
  unless total == 1 do throwError "relevelBase_holds is invoked {total} times, expected exactly once"
  let some ci := env.find? `Poincare4D.ActualTypeIIRefinedRelevelAudit.refined_iff_fullLiteral
    | throwError "Missing definitional equivalence"
  let axs ← collectAxioms ci.name
  unless axs.all allowed.contains do throwError "Equivalence uses nonstandard axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Iff.rfl do throwError "Equivalence is not by Iff.rfl"
  | _ => throwError "Equivalence is not a theorem"
  liftIO <| IO.println "TYPE_II_REFINED_RELEVEL_ONE_BASE_INVOCATION_PASS"
  liftIO <| IO.println "TYPE_II_REFINED_RELEVEL_RAW_FULL_LITERAL_DEFEQ_PASS"
  liftIO <| IO.println "TYPE_II_REFINED_RELEVEL_EXACT_LITERAL_CONSUMER_PASS"
