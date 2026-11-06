import TypeIILimitGeometryLiteral
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIILimitGeometry
  let RS := `Poincare4D.ActualTypeIIRelevelStep
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  let W := `Poincare4D.BingShrinking.Whitehead
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `limitGeometryTarget, `TypeIILimitGeometryTarget),
    (N ++ `limitGeometryFullLiteralTarget, `TypeIILimitGeometryFullLiteralTarget),
    (RS ++ `relevelLimitBaseTarget, `TypeIIRelevelLimitTarget),
    (RS ++ `relevelLimitFullLiteralTarget, `TypeIIRelevelLimitFullLiteralTarget),
    (RS ++ `relevelLimitBase_holds, `TypeIIRelevelLimitBase),
    (FH ++ `clasp_not_mem_high, `TypeIIFirstHeight),
    (FH ++ `clasp_shift_not_mem_low, `TypeIIFirstHeight),
    (FH ++ `not_mem_hatch_of_truncEdge, `TypeIIFirstHeight),
    (FH ++ `norm_heightLift_le, `TypeIIFirstHeight),
    (FH ++ `boxHeight_clasp_nonpos, `TypeIIFirstHeight),
    (FH ++ `boxHeight_clasp_shift_nonneg, `TypeIIFirstHeight),
    (FH ++ `truncEdge_eq_range, `TypeIIFirstHeight),
    (W ++ `isFlatTwoCell_heightLift_truncDisk, `WhiteheadSpanningDiskFlat),
    (W ++ `IsFlatTwoCell.image_of_openOn, `WhiteheadPlacedFlat),
    (W ++ `truncDisk_inter_preimage, `WhiteheadSpanningDiskCollarTrunc),
    (W ++ `boxHeight_clasp_lt, `WhiteheadSpanningDiskBoxHeight)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIILimitGeometryTarget, `TypeIILimitGeometryFullLiteralTarget, `TypeIILimitGeometry,
    `TypeIILimitGeometryLiteral]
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
  for (p, t) in #[(N ++ `limitGeometry_holds, N ++ `limitGeometryTarget),
      (N ++ `limitGeometryFullLiteral_holds, N ++ `limitGeometryFullLiteralTarget)] do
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
      (N ++ `nine_outputs, W ++ `isFlatTwoCell_heightLift_truncDisk),
      (N ++ `nine_outputs, W ++ `IsFlatTwoCell.image_of_openOn),
      (N ++ `nine_outputs, W ++ `truncDisk_inter_preimage),
      (N ++ `nine_outputs, W ++ `boxHeight_clasp_lt),
      (N ++ `nine_outputs, FH ++ `clasp_not_mem_high),
      (N ++ `nine_outputs, FH ++ `clasp_shift_not_mem_low),
      (N ++ `nine_outputs, FH ++ `not_mem_hatch_of_truncEdge),
      (N ++ `nine_outputs, FH ++ `norm_heightLift_le),
      (N ++ `nine_outputs, FH ++ `boxHeight_clasp_nonpos),
      (N ++ `nine_outputs, FH ++ `boxHeight_clasp_shift_nonneg),
      (N ++ `nine_outputs, FH ++ `truncEdge_eq_range),
      (N ++ `limitGeometry_holds, RS ++ `relevelLimitBase_holds),
      (N ++ `limitGeometry_holds, N ++ `nine_outputs),
      (N ++ `limitGeometryFullLiteral_holds, N ++ `limitGeometry_holds)] do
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
  let mut stack : Array Name := #[N ++ `limitGeometry_holds, N ++ `limitGeometryFullLiteral_holds]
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
  liftIO <| IO.println "TYPE_II_LIMIT_GEOMETRY_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_LIMIT_GEOMETRY_ALL_OWNED_STD3_SAFETY_PASS"

namespace Poincare4D.ActualTypeIILimitGeometryAudit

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

/-- **Definitional equivalence of the raw and the complete literal**, checked in Lean. -/
theorem limitGeometry_iff_fullLiteral :
    Poincare4D.ActualTypeIILimitGeometry.limitGeometryTarget ↔
      Poincare4D.ActualTypeIILimitGeometry.limitGeometryFullLiteralTarget := Iff.rfl

end Poincare4D.ActualTypeIILimitGeometryAudit

#print axioms Poincare4D.ActualTypeIILimitGeometry.limitGeometry_holds
#print axioms Poincare4D.ActualTypeIILimitGeometry.limitGeometryFullLiteral_holds
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIILimitGeometry
  let owned : Array Name := #[`TypeIILimitGeometry, `TypeIILimitGeometryLiteral]
  let valOf (n : Name) : Option Expr := match env.find? n with
    | some (.thmInfo v) => some v.value
    | some (.defnInfo v) => some v.value
    | _ => none
  -- (1) the limit is never reselected: no owned proof declaration chooses
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if let some v := valOf n then
        if Poincare4D.ActualTypeIILimitGeometryAudit.countConstIn `Classical.choose v != 0 then
          throwError "An owned declaration chooses: {n}"
  -- (2) the accepted base is invoked exactly once, following generated auxiliary proofs
  let p := N ++ `limitGeometry_holds
  let some vb := valOf p | throwError "Missing proof"
  let tgt := `Poincare4D.ActualTypeIIRelevelStep.relevelLimitBase_holds
  let mut total := Poincare4D.ActualTypeIILimitGeometryAudit.countConstIn tgt vb
  for c in vb.getUsedConstants do
    if p.isPrefixOf c && c != p then
      if let some v := valOf c then
        total := total + Poincare4D.ActualTypeIILimitGeometryAudit.countConstIn tgt v
  unless total == 1 do throwError "relevelLimitBase_holds is invoked {total} times, expected exactly once"
  -- (3) raw / full-literal definitional equivalence
  let some ci := env.find? `Poincare4D.ActualTypeIILimitGeometryAudit.limitGeometry_iff_fullLiteral
    | throwError "Missing definitional equivalence"
  let axs ← collectAxioms ci.name
  unless axs.all allowed.contains do throwError "Equivalence uses nonstandard axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Iff.rfl do throwError "Equivalence is not by Iff.rfl"
  | _ => throwError "Equivalence is not a theorem"
  -- (4) literal consumer
  match env.find? (N ++ `limitGeometryFullLiteral_holds) with
  | some (.thmInfo v) =>
    unless v.value.getUsedConstants.contains p do throwError "Literal does not consume limitGeometry_holds"
  | _ => throwError "Missing literal proof"
  liftIO <| IO.println "TYPE_II_LIMIT_GEOMETRY_NO_RESELECTION_PASS"
  liftIO <| IO.println "TYPE_II_LIMIT_GEOMETRY_ONE_BASE_INVOCATION_PASS"
  liftIO <| IO.println "TYPE_II_LIMIT_GEOMETRY_RAW_FULL_LITERAL_DEFEQ_PASS"
  liftIO <| IO.println "TYPE_II_LIMIT_GEOMETRY_EXACT_LITERAL_CONSUMER_PASS"
