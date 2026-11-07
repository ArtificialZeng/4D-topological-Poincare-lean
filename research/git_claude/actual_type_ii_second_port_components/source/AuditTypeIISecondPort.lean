import TypeIISecondPortLiteral
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIISecondPort
  let CD := `Poincare4D.ActualTypeIIComponentDescendant
  let RH := `Poincare4D.ActualTypeIIRamifiedHatch
  let HM := `Poincare4D.ActualTypeIIHatchMeridian
  let W := `Poincare4D.BingShrinking.Whitehead
  let DD := `Poincare4D.ActualDepthDesign
  let DT := `Poincare4D.ActualTypeIIDescendantTrace
  let OC := `Poincare4D.ActualDesignOpenCharts
  let FH := `Poincare4D.ActualTypeIIFirstHeight
  -- origin: frozen targets and every consumed original declaration
  for (n, m) in #[
    (N ++ `originalSecondPortComponentsBudgetTarget, `TypeIISecondPortTarget),
    (N ++ `originalSecondPortComponentsTarget, `TypeIISecondPortTarget),
    (N ++ `secondInputAngle, `TypeIISecondPortTarget),
    (N ++ `originalSecondPortComponentsBudgetFullLiteralTarget, `TypeIISecondPortFullLiteralTarget),
    (N ++ `originalSecondPortComponentsFullLiteralTarget, `TypeIISecondPortFullLiteralTarget),
    (CD ++ `originalRamifiedComponentDescendantTraceTarget, `TypeIIComponentDescendantTarget),
    (CD ++ `componentDescendant_holds, `TypeIIComponentDescendantCore),
    (CD ++ `liftVertex, `TypeIIComponentDescendantTarget),
    (CD ++ `compW, `TypeIIComponentDescendantTarget),
    (CD ++ `stdPath_liftVertex, `TypeIIComponentDescendantRead),
    (RH ++ `phaseLift, `TypeIIRamifiedHatchTarget),
    (RH ++ `phaseBudget, `TypeIIRamifiedHatchTarget),
    (RH ++ `hatchAlpha, `TypeIIRamifiedHatchTarget),
    (RH ++ `sigmaOf, `TypeIIRamifiedComponents),
    (RH ++ `arc_at, `TypeIIRamifiedComponents),
    (RH ++ `norm_W, `TypeIIRamifiedComponents),
    (RH ++ `norm_source, `TypeIIRamifiedComponents),
    (RH ++ `pi_gt_three'', `TypeIIRamifiedComponents),
    (RH ++ `phaseLift_le, `TypeIIRamifiedPhase),
    (RH ++ `angleH_phaseLift, `TypeIIRamifiedPhase),
    (RH ++ `budget_small, `TypeIIRamifiedPhase),
    (HM ++ `conjIf, `TypeIIHatchMeridianTarget),
    (HM ++ `hatchMap, `TypeIIHatchMeridianTarget),
    (HM ++ `hatchAngle, `TypeIIHatchMeridianTarget),
    (HM ++ `parentSign, `TypeIIHatchMeridianTarget),
    (HM ++ `diskUinv, `TypeIIHatchMeridianTarget),
    (HM ++ `lowMap, `TypeIIHatchMeridianTarget),
    (HM ++ `highMap, `TypeIIHatchMeridianTarget),
    (HM ++ `hatchMap_injective, `TypeIIHatchMeridian),
    (HM ++ `childC_eq, `TypeIIHatchMeridian),
    (HM ++ `norm_angleH_sq, `TypeIIHatchMeridian),
    (HM ++ `conjIf_conjIf, `TypeIIHatchMeridian),
    (HM ++ `conjIf_injective, `TypeIIHatchMeridian),
    (HM ++ `guard_iff, `TypeIIHatchComponent),
    (W ++ `slice_generic, `WhiteheadSpanningDiskSlice),
    (W ++ `stageT, `WhiteheadSpanningDiskSlice),
    (W ++ `norm_tubeChart_le_seventeen_sixtyfourths, `WhiteheadRotationPair),
    (W ++ `frameMap, `TubeCharts),
    (W ++ `frameInv, `TubeCharts),
    (W ++ `frameMap_frameInv, `TubeCharts),
    (W ++ `frameInv_frameMap, `TubeCharts),
    (W ++ `norm_frameMap, `TubeCharts),
    (W ++ `tubeChart, `WhiteheadTube),
    (W ++ `mem_tubeChart_source, `WhiteheadTube),
    (W ++ `wtr, `WhiteheadTube),
    (W ++ `wtε, `WhiteheadTube),
    (W ++ `wtR, `WhiteheadTube),
    (W ++ `AI, `WhiteheadTube),
    (W ++ `AIII, `WhiteheadTube),
    (W ++ `lq, `LevelLoop),
    (DD ++ `stdPath_succ, `DepthDesignContract),
    (DD ++ `stdPath, `DepthDesignContract),
    (DD ++ `stdPattern, `DepthDesignContract),
    (DD ++ `relStd, `DepthTubes),
    (DD ++ `ancestor, `DepthTubes),
    (DT ++ `Desc, `TypeIIDescendantTraceTarget),
    (DT ++ `par, `TypeIIDescendantTraceTarget),
    (DT ++ `descPiece, `TypeIIDescendantTraceTarget),
    (OC ++ `childPhase, `DesignOpenCharts),
    (OC ++ `childA, `DesignOpenCharts),
    (OC ++ `childC, `DesignOpenCharts),
    (OC ++ `childC_ne, `DesignOpenCharts),
    (OC ++ `angleH, `DesignOpenCharts),
    (OC ++ `toPair, `DesignOpenChartsTarget),
    (FH ++ `sourceRead, `TypeIIFirstHeightTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  -- all owned declarations, including private and generated ones
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`TypeIISecondPortTarget, `TypeIISecondPortFullLiteralTarget, `TypeIISecondPortFirst,
    `TypeIISecondPortSlice, `TypeIISecondPortMetric, `TypeIISecondPortCore, `TypeIISecondPortLiteral]
  -- the owned declarations, enumerated from the owned modules' own constant tables (private/generated included)
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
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
  for (p, t) in #[(N ++ `secondPortBudget_holds, N ++ `originalSecondPortComponentsBudgetTarget),
      (N ++ `secondPort_holds, N ++ `originalSecondPortComponentsTarget),
      (N ++ `secondPortBudgetFullLiteral_holds, N ++ `originalSecondPortComponentsBudgetFullLiteralTarget),
      (N ++ `secondPortFullLiteral_holds, N ++ `originalSecondPortComponentsFullLiteralTarget)] do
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
      (N ++ `secondPortBudget_holds, CD ++ `componentDescendant_holds),
      (N ++ `secondPortBudget_holds, N ++ `second_forward),
      (N ++ `secondPortBudget_holds, N ++ `second_point),
      (N ++ `secondPortBudget_holds, N ++ `second_components_generic),
      (N ++ `secondPortBudget_holds, N ++ `phaseLift_unary),
      (N ++ `secondPortBudget_holds, N ++ `angle_secondInput),
      (N ++ `secondPortBudget_holds, N ++ `J_N),
      (N ++ `secondPortBudget_holds, N ++ `N_J),
      (N ++ `secondPortBudget_holds, N ++ `norm_J),
      (N ++ `secondPortBudget_holds, N ++ `isometry_J),
      (N ++ `secondPortBudget_holds, N ++ `dist_diskUinv),
      (N ++ `secondPortBudget_holds, N ++ `dist_inner),
      (N ++ `secondPortBudget_holds, N ++ `dist_hatchMap_le),
      (N ++ `secondPortBudget_holds, HM ++ `guard_iff),
      (N ++ `secondPortBudget_holds, CD ++ `stdPath_liftVertex),
      (N ++ `secondPortBudget_holds, DD ++ `stdPath_succ),
      (N ++ `secondPortBudget_holds, RH ++ `phaseLift_le),
      (N ++ `secondPortBudget_holds, RH ++ `angleH_phaseLift),
      (N ++ `secondPortBudget_holds, RH ++ `norm_source),
      (N ++ `secondPortBudget_holds, HM ++ `hatchMap_injective),
      (N ++ `secondPortBudget_holds, W ++ `mem_tubeChart_source),
      (N ++ `second_forward, W ++ `norm_tubeChart_le_seventeen_sixtyfourths),
      (N ++ `second_forward, W ++ `slice_generic),
      (N ++ `second_forward, RH ++ `arc_at),
      (N ++ `second_forward, N ++ `guard_angle_real),
      (N ++ `second_point, RH ++ `arc_at),
      (N ++ `second_point, RH ++ `norm_W),
      (N ++ `second_point, N ++ `guard_angle_real),
      (N ++ `second_point, W ++ `frameMap_frameInv),
      (N ++ `second_components_generic, N ++ `compW_inj),
      (N ++ `dist_hatchMap_le, HM ++ `lowMap),
      (N ++ `dist_hatchMap_le, HM ++ `highMap),
      (N ++ `margin_of_cases, RH ++ `budget_small),
      (N ++ `margin_of_cases, N ++ `phaseBudget_unary),
      (N ++ `margin_of_cases, RH ++ `pi_gt_three''),
      (N ++ `secondPort_holds, N ++ `secondPortBudget_holds),
      (N ++ `secondPort_holds, N ++ `margin_of_cases),
      (N ++ `secondPortBudgetFullLiteral_holds, N ++ `secondPortBudget_holds),
      (N ++ `secondPortFullLiteral_holds, N ++ `secondPort_holds)] do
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
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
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
  let mut stack : Array Name := #[N ++ `secondPortBudget_holds, N ++ `secondPort_holds,
    N ++ `secondPortBudgetFullLiteral_holds, N ++ `secondPortFullLiteral_holds]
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
  liftIO <| IO.println "TYPE_II_SECOND_PORT_PROVED_EXACT_FROZEN_TYPES"
  liftIO <| IO.println "OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE"
  liftIO <| IO.println "TYPE_II_SECOND_PORT_ALL_OWNED_STD3_SAFETY_PASS"

namespace Poincare4D.ActualTypeIISecondPortAudit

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

theorem budget_iff_fullLiteral :
    Poincare4D.ActualTypeIISecondPort.originalSecondPortComponentsBudgetTarget ↔
      Poincare4D.ActualTypeIISecondPort.originalSecondPortComponentsBudgetFullLiteralTarget := Iff.rfl

theorem cases_iff_fullLiteral :
    Poincare4D.ActualTypeIISecondPort.originalSecondPortComponentsTarget ↔
      Poincare4D.ActualTypeIISecondPort.originalSecondPortComponentsFullLiteralTarget := Iff.rfl

end Poincare4D.ActualTypeIISecondPortAudit

#print axioms Poincare4D.ActualTypeIISecondPort.secondPortBudget_holds
#print axioms Poincare4D.ActualTypeIISecondPort.secondPort_holds
#print axioms Poincare4D.ActualTypeIISecondPort.secondPortBudgetFullLiteral_holds
#print axioms Poincare4D.ActualTypeIISecondPort.secondPortFullLiteral_holds
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualTypeIISecondPort
  let parent := `Poincare4D.ActualTypeIIComponentDescendant.componentDescendant_holds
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
  let cnt := Poincare4D.ActualTypeIISecondPortAudit.countConstIn
  let occ (p c : Name) : Nat := (withAux p).foldl (fun s v => s + cnt c v) 0
  let A := N ++ `secondPortBudget_holds
  let B := N ++ `secondPort_holds
  -- (1) Entry A uses the actual parent exactly once
  unless occ A parent == 1 do throwError "Entry A invokes componentDescendant_holds {occ A parent} times, expected once"
  -- (2) Entry B uses Entry A exactly once and the parent never directly
  unless occ B A == 1 do throwError "Entry B invokes Entry A {occ B A} times, expected once"
  unless occ B parent == 0 do throwError "Entry B invokes the parent directly"
  -- (3) no other owned declaration uses the parent: one actual parent use per entry, transitively
  let owned : Array Name := #[`TypeIISecondPortTarget, `TypeIISecondPortFullLiteralTarget, `TypeIISecondPortFirst,
    `TypeIISecondPortSlice, `TypeIISecondPortMetric, `TypeIISecondPortCore, `TypeIISecondPortLiteral]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  unless ownedNames.contains A && ownedNames.contains B do throwError "Owned enumeration misses an entry"
  for n in ownedNames do
    if let some idx := env.getModuleIdxFor? n then
      if owned.contains env.header.moduleNames[idx.toNat]! && !(A.isPrefixOf n) then
        if let some v := valOf n then
          unless cnt parent v == 0 do throwError "Owned {n} uses the parent outside Entry A"
  -- (4) raw / full literal, definitional, for both entries
  for n in [`Poincare4D.ActualTypeIISecondPortAudit.budget_iff_fullLiteral,
      `Poincare4D.ActualTypeIISecondPortAudit.cases_iff_fullLiteral] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms ci.name
    unless axs.all allowed.contains do throwError "{n} uses nonstandard axioms: {axs}"
    match ci with
    | .thmInfo v =>
      unless v.value.getUsedConstants.contains `Iff.rfl do throwError "{n} is not definitional"
    | _ => throwError "{n} is not a theorem"
  liftIO <| IO.println "TYPE_II_SECOND_PORT_ONE_ACTUAL_PARENT_USE_PER_ENTRY_PASS"
  liftIO <| IO.println "TYPE_II_SECOND_PORT_RAW_FULL_LITERAL_DEFEQ_BOTH_ENTRIES_PASS"
  liftIO <| IO.println "TYPE_II_SECOND_PORT_EXACT_LITERAL_CONSUMERS_PASS"
