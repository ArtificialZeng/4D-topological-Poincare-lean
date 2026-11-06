import TypeIISpatialExitLiteral
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIISameLimitSpatialExit
  let LG := `Poincare4D.ActualTypeIILimitGeometry
  let RS := `Poincare4D.ActualTypeIIRelevelStep
  let DT := `Poincare4D.ActualTypeIIDescendantTrace
  let SP := `Poincare4D.ActualTypeIIStagePlacement
  let CE := `Poincare4D.BingShrinking.Whitehead.CantorExit
  let DS := `DS045CantorGapIntervals
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  let W := `Poincare4D.BingShrinking.Whitehead
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `originalSameLimitSpatialTraceTarget, `TypeIISpatialExitTarget),
    (N ++ `originalSameLimitSpatialTraceFullLiteralTarget, `TypeIISpatialExitFullLiteralTarget),
    (LG ++ `limitGeometryTarget, `TypeIILimitGeometryTarget),
    (LG ++ `limitGeometryFullLiteralTarget, `TypeIILimitGeometryFullLiteralTarget),
    (LG ++ `limitGeometry_holds, `TypeIILimitGeometry),
    (RS ++ `StageInv, `TypeIIRelevelStepTarget),
    (DT ++ `Desc, `TypeIIDescendantTraceTarget),
    (DT ++ `par, `TypeIIDescendantTraceTarget),
    (DT ++ `descPiece, `TypeIIDescendantTraceTarget),
    (DT ++ `desc_trace_iff, `TypeIIDescendantTrace),
    (DT ++ `isCompact_descPiece, `TypeIIDescendantTrace),
    (DT ++ `disjoint_descPiece, `TypeIIDescendantTrace),
    (DT ++ `desc_nested, `TypeIIDescendantTrace),
    (DT ++ `descPiece_subset_interior, `TypeIIDescendantTrace),
    (SP ++ `stagePlacement, `TypeIIStagePlacementTarget),
    (SP ++ `stageBox, `TypeIIStagePlacementTarget),
    (SP ++ `stagePlacement_of_le, `TypeIIStagePlacement),
    (FH ++ `tubeOf, `TypeIIFirstHeightTarget),
    (FH ++ `sourceRead, `TypeIIFirstHeightTarget),
    (FH ++ `hatch, `TypeIIFirstHeightTarget),
    (FH ++ `norm_heightLift_le, `TypeIIFirstHeight),
    (FH ++ `hatch_subset_truncDisk, `TypeIIFirstHeight),
    (W ++ `abs_boxHeight_le, `WhiteheadSpanningDiskBoxHeight),
    (CE ++ `cantorExitLevels, `WhiteheadCantorExit),
    (CE ++ `gapCentre_sub, `WhiteheadCantorExit),
    (CE ++ `gapCentre_add, `WhiteheadCantorExit),
    (CE ++ `gapHalfWidth_pos, `WhiteheadCantorExit),
    (DS ++ `closedGap, `CantorGapIntervals),
    (DS ++ `exists_openGap_of_mem_compl, `CantorGapIntervals),
    (DS ++ `zero_lt_leftEndpoint, `CantorGapIntervals),
    (DS ++ `rightEndpoint_lt_one, `CantorGapIntervals)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIISpatialExitTarget, `TypeIISpatialExitFullLiteralTarget, `TypeIISpatialExit,
    `TypeIISpatialExitLiteral]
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
  for (p, t) in #[(N ++ `spatialExit_holds, N ++ `originalSameLimitSpatialTraceTarget),
      (N ++ `spatialExitFullLiteral_holds, N ++ `originalSameLimitSpatialTraceFullLiteralTarget)] do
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
      (N ++ `read_point, SP ++ `stagePlacement_of_le),
      (N ++ `read_point, FH ++ `norm_heightLift_le),
      (N ++ `trace_point, N ++ `read_point),
      (N ++ `trace_point, DT ++ `desc_trace_iff),
      (N ++ `mem_Ioo_of_budget, W ++ `abs_boxHeight_le),
      (N ++ `mem_Ioo_of_budget, DS ++ `zero_lt_leftEndpoint),
      (N ++ `mem_Ioo_of_budget, DS ++ `rightEndpoint_lt_one),
      (N ++ `mem_Ioo_of_budget, CE ++ `gapCentre_sub),
      (N ++ `mem_Ioo_of_budget, CE ++ `gapCentre_add),
      (N ++ `spatial_outputs, N ++ `read_point),
      (N ++ `spatial_outputs, N ++ `trace_point),
      (N ++ `spatial_outputs, DT ++ `disjoint_descPiece),
      (N ++ `spatial_outputs, DT ++ `isCompact_descPiece),
      (N ++ `spatial_outputs, DT ++ `desc_nested),
      (N ++ `spatial_outputs, DT ++ `descPiece_subset_interior),
      (N ++ `spatial_outputs, FH ++ `hatch_subset_truncDisk),
      (N ++ `spatial_outputs, DS ++ `exists_openGap_of_mem_compl),
      (N ++ `spatial_outputs, CE ++ `gapCentre_sub),
      (N ++ `spatial_outputs, CE ++ `gapCentre_add),
      (N ++ `spatialExit_holds, LG ++ `limitGeometry_holds),
      (N ++ `spatialExit_holds, N ++ `mem_Ioo_of_budget),
      (N ++ `spatialExit_holds, N ++ `spatial_outputs),
      (N ++ `spatialExitFullLiteral_holds, N ++ `spatialExit_holds)] do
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
  let mut stack : Array Name := #[N ++ `spatialExit_holds, N ++ `spatialExitFullLiteral_holds]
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
  liftIO <| IO.println "TYPE_II_SPATIAL_EXIT_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_SPATIAL_EXIT_ALL_OWNED_STD3_SAFETY_PASS"

namespace Poincare4D.ActualTypeIISpatialExitAudit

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
theorem spatialExit_iff_fullLiteral :
    Poincare4D.ActualTypeIISameLimitSpatialExit.originalSameLimitSpatialTraceTarget ↔
      Poincare4D.ActualTypeIISameLimitSpatialExit.originalSameLimitSpatialTraceFullLiteralTarget := Iff.rfl

end Poincare4D.ActualTypeIISpatialExitAudit

#print axioms Poincare4D.ActualTypeIISameLimitSpatialExit.spatialExit_holds
#print axioms Poincare4D.ActualTypeIISameLimitSpatialExit.spatialExitFullLiteral_holds
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIISameLimitSpatialExit
  let owned : Array Name := #[`TypeIISpatialExit, `TypeIISpatialExitLiteral]
  let cnt := Poincare4D.ActualTypeIISpatialExitAudit.countConstIn
  let valOf (n : Name) : Option Expr := match env.find? n with
    | some (.thmInfo v) => some v.value
    | some (.defnInfo v) => some v.value
    | _ => none
  -- the value of `n` together with its generated auxiliary proofs
  let withAux (p : Name) : Array Expr := Id.run do
    let some vb := valOf p | return #[]
    let mut out := #[vb]
    for c in vb.getUsedConstants do
      if p.isPrefixOf c && c != p then
        if let some v := valOf c then out := out.push v
    return out
  -- (1) no reselection of the limit: the only selection is the per-point depth label in `spatial_outputs`
  let mut chooseIn : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if let some v := valOf n then
        if cnt `Classical.choose v != 0 then chooseIn := chooseIn.push n
  for n in chooseIn do
    unless (N ++ `spatial_outputs).isPrefixOf n do throwError "An owned declaration outside the label lemma chooses: {n}"
    liftIO <| IO.println s!"LABEL_CHOICE_ONLY_IN\t{n}"
  for v in withAux (N ++ `spatialExit_holds) do
    if cnt `Classical.choose v != 0 then throwError "The public consumer chooses"
  -- (2) the accepted producer is invoked exactly once, following generated auxiliary proofs
  let tgt := `Poincare4D.ActualTypeIILimitGeometry.limitGeometry_holds
  let total := (withAux (N ++ `spatialExit_holds)).foldl (fun s v => s + cnt tgt v) 0
  unless total == 1 do throwError "limitGeometry_holds is invoked {total} times, expected exactly once"
  for v in withAux (N ++ `spatial_outputs) ++ withAux (N ++ `read_point) ++ withAux (N ++ `trace_point) ++
      withAux (N ++ `mem_Ioo_of_budget) do
    if cnt tgt v != 0 then throwError "A helper invokes the producer"
  -- (3) raw / full-literal definitional equivalence
  let some ci := env.find? `Poincare4D.ActualTypeIISpatialExitAudit.spatialExit_iff_fullLiteral
    | throwError "Missing definitional equivalence"
  let axs ← collectAxioms ci.name
  unless axs.all allowed.contains do throwError "Equivalence uses nonstandard axioms: {axs}"
  match ci with
  | .thmInfo v =>
    unless v.value.getUsedConstants.contains `Iff.rfl do throwError "Equivalence is not by Iff.rfl"
  | _ => throwError "Equivalence is not a theorem"
  -- (4) literal consumer
  match env.find? (N ++ `spatialExitFullLiteral_holds) with
  | some (.thmInfo v) =>
    unless v.value.getUsedConstants.contains (N ++ `spatialExit_holds) do
      throwError "Literal does not consume spatialExit_holds"
  | _ => throwError "Missing literal proof"
  liftIO <| IO.println "TYPE_II_SPATIAL_EXIT_NO_LIMIT_RESELECTION_PASS"
  liftIO <| IO.println "TYPE_II_SPATIAL_EXIT_ONE_PRODUCER_INVOCATION_PASS"
  liftIO <| IO.println "TYPE_II_SPATIAL_EXIT_RAW_FULL_LITERAL_DEFEQ_PASS"
  liftIO <| IO.println "TYPE_II_SPATIAL_EXIT_EXACT_LITERAL_CONSUMER_PASS"
