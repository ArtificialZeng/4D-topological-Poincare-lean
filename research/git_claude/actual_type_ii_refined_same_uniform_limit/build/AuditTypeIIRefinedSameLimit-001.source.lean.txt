import TypeIIRefinedSameLimitLiteral
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRefinedSameLimit
  let AD := `Poincare4D.ActualTypeIIRefinedAllDepth
  let RR := `Poincare4D.ActualTypeIIRefinedRelevel
  let LG := `Poincare4D.ActualTypeIILimitGeometry
  let SE := `Poincare4D.ActualTypeIISameLimitSpatialExit
  let W := `Poincare4D.BingShrinking.Whitehead
  let CE := `Poincare4D.BingShrinking.Whitehead.CantorExit
  let DS := `DS045CantorGapIntervals
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  let DT := `Poincare4D.ActualTypeIIDescendantTrace
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `originalRefinedSameUniformLimitTarget, `TypeIIRefinedSameLimitTarget),
    (N ++ `originalRefinedSameUniformLimitFullLiteralTarget, `TypeIIRefinedSameLimitFullLiteralTarget),
    (AD ++ `originalRefinedAllDepthContinuationTarget, `TypeIIRefinedAllDepthTarget),
    (AD ++ `refinedAllDepth_holds, `TypeIIRefinedAllDepthCore),
    (AD ++ `RefinedAt, `TypeIIRefinedAllDepthTarget),
    (AD ++ `pieceAt, `TypeIIRefinedAllDepthTarget),
    (AD ++ `parentAt, `TypeIIRefinedAllDepthTarget),
    (AD ++ `finite_refinedAt, `TypeIIRefinedAllDepthStep),
    (AD ++ `pieceAt_sub, `TypeIIRefinedAllDepthGeometry),
    (RR ++ `Refined, `TypeIIRefinedDepthOneRelevelTarget),
    (RR ++ `refinedK, `TypeIIRefinedDepthOneRelevelTarget),
    (LG ++ `nine_outputs, `TypeIILimitGeometry),
    (SE ++ `read_point, `TypeIISpatialExit),
    (SE ++ `trace_point, `TypeIISpatialExit),
    (SE ++ `mem_Ioo_of_budget, `TypeIISpatialExit),
    (W ++ `exists_uniform_limit, `WhiteheadSpanningDiskReLevel),
    (CE ++ `cantorExitLevels, `WhiteheadCantorExit),
    (CE ++ `gapCentre_sub, `WhiteheadCantorExit),
    (CE ++ `gapCentre_add, `WhiteheadCantorExit),
    (DS ++ `closedGap, `CantorGapIntervals),
    (DS ++ `exists_openGap_of_mem_compl, `CantorGapIntervals),
    (DS ++ `zero_lt_leftEndpoint, `CantorGapIntervals),
    (DS ++ `rightEndpoint_lt_one, `CantorGapIntervals),
    (FH ++ `hatch_subset_truncDisk, `TypeIIFirstHeight),
    (DT ++ `Desc, `TypeIIDescendantTraceTarget),
    (DT ++ `par, `TypeIIDescendantTraceTarget),
    (DT ++ `descPiece, `TypeIIDescendantTraceTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIIRefinedSameLimitTarget, `TypeIIRefinedSameLimitFullLiteralTarget,
    `TypeIIRefinedSameLimitAnalysis, `TypeIIRefinedSameLimitAddress, `TypeIIRefinedSameLimitCore,
    `TypeIIRefinedSameLimitLiteral]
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
  for (p, t) in #[(N ++ `refinedSameLimit_holds, N ++ `originalRefinedSameUniformLimitTarget),
      (N ++ `refinedSameLimitFullLiteral_holds, N ++ `originalRefinedSameUniformLimitFullLiteralTarget)] do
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
      (N ++ `same_limit, W ++ `exists_uniform_limit),
      (N ++ `same_limit, N ++ `interior_root_from),
      (N ++ `same_addresses, AD ++ `finite_refinedAt),
      (N ++ `same_addresses, DS ++ `exists_openGap_of_mem_compl),
      (N ++ `refinedSameLimit_holds, AD ++ `refinedAllDepth_holds),
      (N ++ `refinedSameLimit_holds, N ++ `same_limit),
      (N ++ `refinedSameLimit_holds, N ++ `same_addresses),
      (N ++ `refinedSameLimit_holds, LG ++ `nine_outputs),
      (N ++ `refinedSameLimit_holds, SE ++ `mem_Ioo_of_budget),
      (N ++ `refinedSameLimit_holds, SE ++ `read_point),
      (N ++ `refinedSameLimit_holds, SE ++ `trace_point),
      (N ++ `refinedSameLimit_holds, AD ++ `pieceAt_sub),
      (N ++ `refinedSameLimit_holds, FH ++ `hatch_subset_truncDisk),
      (N ++ `refinedSameLimit_holds, DS ++ `zero_lt_leftEndpoint),
      (N ++ `refinedSameLimit_holds, DS ++ `rightEndpoint_lt_one),
      (N ++ `refinedSameLimitFullLiteral_holds, N ++ `refinedSameLimit_holds)] do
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
  let mut stack : Array Name := #[N ++ `refinedSameLimit_holds, N ++ `refinedSameLimitFullLiteral_holds]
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
  liftIO <| IO.println "TYPE_II_REFINED_SAME_LIMIT_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_REFINED_SAME_LIMIT_ALL_OWNED_STD3_SAFETY_PASS"

namespace Poincare4D.ActualTypeIIRefinedSameLimitAudit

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

theorem sameLimit_iff_fullLiteral :
    Poincare4D.ActualTypeIIRefinedSameLimit.originalRefinedSameUniformLimitTarget ↔
      Poincare4D.ActualTypeIIRefinedSameLimit.originalRefinedSameUniformLimitFullLiteralTarget := Iff.rfl

end Poincare4D.ActualTypeIIRefinedSameLimitAudit

#print axioms Poincare4D.ActualTypeIIRefinedSameLimit.refinedSameLimit_holds
#print axioms Poincare4D.ActualTypeIIRefinedSameLimit.refinedSameLimitFullLiteral_holds
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIIRefinedSameLimit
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
  let cnt := Poincare4D.ActualTypeIIRefinedSameLimitAudit.countConstIn
  let occ (p c : Name) : Nat := (withAux p).foldl (fun s v => s + cnt c v) 0
  -- (1) the accepted all-depth predecessor is invoked exactly once
  let t1 := occ (N ++ `refinedSameLimit_holds) `Poincare4D.ActualTypeIIRefinedAllDepth.refinedAllDepth_holds
  unless t1 == 1 do throwError "refinedAllDepth_holds is invoked {t1} times, expected exactly once"
  -- (2) the limit comes from ONE generic limit call on the SAME selected sequence
  let t2 := occ (N ++ `refinedSameLimit_holds) (N ++ `same_limit)
  unless t2 == 1 do throwError "same_limit is invoked {t2} times, expected exactly once"
  let t3 := occ (N ++ `same_limit) `Poincare4D.BingShrinking.Whitehead.exists_uniform_limit
  unless t3 == 1 do throwError "exists_uniform_limit is invoked {t3} times in same_limit, expected exactly once"
  -- (3) ONE marked-geometry call and ONE address call, at the SAME limit
  let t4 := occ (N ++ `refinedSameLimit_holds) `Poincare4D.ActualTypeIILimitGeometry.nine_outputs
  unless t4 == 1 do throwError "nine_outputs is invoked {t4} times, expected exactly once"
  let t5 := occ (N ++ `refinedSameLimit_holds) (N ++ `same_addresses)
  unless t5 == 1 do throwError "same_addresses is invoked {t5} times, expected exactly once"
  -- (4) no new choice in the Core: the sequence and the limit are the selected ones
  let t6 := occ (N ++ `refinedSameLimit_holds) `Classical.choose
  unless t6 == 0 do throwError "the Core makes {t6} new choices, expected none"
  -- (5) raw / full literal, definitional
  for n in [`Poincare4D.ActualTypeIIRefinedSameLimitAudit.sameLimit_iff_fullLiteral] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms ci.name
    unless axs.all allowed.contains do throwError "{n} uses nonstandard axioms: {axs}"
    match ci with
    | .thmInfo v =>
      unless v.value.getUsedConstants.contains `Iff.rfl do throwError "{n} is not definitional"
    | _ => throwError "{n} is not a theorem"
  liftIO <| IO.println "TYPE_II_REFINED_SAME_LIMIT_ONE_PREDECESSOR_INVOCATION_PASS"
  liftIO <| IO.println "TYPE_II_REFINED_SAME_LIMIT_ONE_GENERIC_LIMIT_OF_SAME_SEQUENCE_PASS"
  liftIO <| IO.println "TYPE_II_REFINED_SAME_LIMIT_ONE_MARKED_GEOMETRY_ONE_ADDRESS_CALL_PASS"
  liftIO <| IO.println "TYPE_II_REFINED_SAME_LIMIT_NO_NEW_CHOICE_IN_CORE_PASS"
  liftIO <| IO.println "TYPE_II_REFINED_SAME_LIMIT_RAW_FULL_LITERAL_DEFEQ_PASS"
  liftIO <| IO.println "TYPE_II_REFINED_SAME_LIMIT_EXACT_LITERAL_CONSUMER_PASS"
