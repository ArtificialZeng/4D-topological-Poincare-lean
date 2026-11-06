import OriginalCleanArcMain
import Lean

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualOriginalCleanBoundaryArcs

theorem checked_repaired_at_clean_literal : repairedAtCleanLiteralTarget :=
  repairedAtClean_exact.mp actual_repaired_at_clean

theorem checked_repaired_at_clean_forget_literal : repairedAtCleanForgetLiteralTarget :=
  repairedAtCleanForget_exact.mp actual_repaired_at_clean_forget

end Poincare4D.ActualOriginalCleanBoundaryArcs

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `CleanArcPairProperty,
    `RepairedAtCleanTarget,
    `RepairedAtCleanLiteral,
    `RepairedAtCleanCore,
    `OriginalCleanArcFamilyTarget,
    `OriginalCleanArcFamilyAdapter,
    `OriginalCleanArcTarget,
    `OriginalCleanArcLiteral,
    `OriginalCleanArcNormalization,
    `OriginalCleanArcCore,
    `OriginalCleanArcMain,
    `AuditOriginalCleanBoundaryArcs]
  let ownedSet := owned.foldl (fun (seen : Std.HashSet Name) m => seen.insert m) {}
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalCleanBoundaryArcs
    if ownedSet.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count + 1
      if isPrivateName n then priv := priv + 1
      if n.isInternalDetail then gen := gen + 1
      modules := modules.insert m (modules.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"

  let main := `Poincare4D.ActualOriginalCleanBoundaryArcs.actual_original_clean_boundary_arcs
  let contracts : Array (Name × Name × Name × Name × Name) := #[
    (main,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcPairTarget,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcPairLiteralTarget,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcPair_contract_iff,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.actual_original_clean_boundary_arcs_literal),
    (`Poincare4D.ActualOriginalCleanBoundaryArcs.actual_repaired_at_clean,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.repairedAtCleanTarget,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.repairedAtCleanLiteralTarget,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.repairedAtClean_exact,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.checked_repaired_at_clean_literal),
    (`Poincare4D.ActualOriginalCleanBoundaryArcs.actual_repaired_at_clean_forget,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.repairedAtCleanForgetTarget,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.repairedAtCleanForgetLiteralTarget,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.repairedAtCleanForget_exact,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.checked_repaired_at_clean_forget_literal)]
  let fromWitness := `Poincare4D.ActualOriginalCleanBoundaryArcs.actual_original_clean_boundary_arcs_from_witness
  let forget := `Poincare4D.ActualOriginalCleanBoundaryArcs.actual_original_clean_boundary_arcs_forget
  let pairForget := `Poincare4D.ActualOriginalCleanBoundaryArcs.actual_original_clean_boundary_arcs_pair_forget
  let rawContracts := contracts.map (fun (p, r, _, _, _) => (p,r)) ++ #[
    (fromWitness, `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcFromWitnessTarget),
    (forget, `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcForgetTarget),
    (pairForget, `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcPairForgetTarget)]
  for (producer, raw) in rawContracts do
    let some (.thmInfo pi) := env.find? producer | throwError "Missing actual producer {producer}"
    let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen raw {raw}"
    let levels := pi.levelParams.map Level.param
    unless pi.levelParams.length == ri.levelParams.length && pi.type == mkConst raw levels do
      throwError "Changed exact raw type {producer} {raw}"
    liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  for (producer, raw, literal, contract, literalProducer) in contracts do
    let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen raw {raw}"
    let some (.defnInfo li) := env.find? literal | throwError "Missing full literal {literal}"
    let some (.thmInfo bi) := env.find? contract | throwError "Missing compiled raw/literal contract {contract}"
    let some (.thmInfo lpi) := env.find? literalProducer | throwError "Missing literal producer {literalProducer}"
    let levels := bi.levelParams.map Level.param
    unless ri.levelParams.length == li.levelParams.length &&
        ri.levelParams.length == bi.levelParams.length &&
        bi.type == mkApp2 (mkConst `Iff) (mkConst raw levels) (mkConst literal levels) do
      throwError "Changed compiled raw/literal contract {contract}"
    let litLevels := lpi.levelParams.map Level.param
    unless li.value.isForall && lpi.levelParams.length == li.levelParams.length do
      throwError "Expected complete literal {literal}"
    if producer == main then
      let expected := li.value.instantiateLevelParams li.levelParams litLevels
      unless lpi.type.isForall && (← liftTermElabM <| Meta.isDefEq lpi.type expected) do
        throwError "Changed full inline Main type {literalProducer}"
    else
      let rawBody := ri.value.instantiateLevelParams ri.levelParams levels
      let literalBody := li.value.instantiateLevelParams li.levelParams levels
      unless (← liftTermElabM <| Meta.isDefEq rawBody literalBody) do
        throwError "Changed complete helper literal body {literal}"
      unless lpi.type == mkConst literal litLevels do
        throwError "Changed helper literal supplier type {literalProducer}"
    liftIO <| IO.println s!"LITERAL {literalProducer} {literal}"
    liftIO <| IO.println s!"CONTRACT {contract} {raw} {literal}"

  let asLiteral := `Poincare4D.ActualOriginalCleanBoundaryArcs.actual_original_clean_boundary_arcs_as_literal
  let oldPair := `Poincare4D.ActualOriginalCleanBoundaryArcs.actual_original_clean_boundary_arcs_old_pair
  let literalTarget := `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcPairLiteralTarget
  let oldPairTarget := `Poincare4D.ActualOriginalRepairedSphereLedger.originalRepairedSpherePairTarget
  let some (.thmInfo ai) := env.find? asLiteral | throwError "Missing original named literal supplier"
  let some (.thmInfo oi) := env.find? oldPair | throwError "Missing same-original old-pair consumer"
  unless ai.type == mkConst literalTarget do throwError "Changed named original literal supplier"
  unless oi.type == mkConst oldPairTarget do throwError "Changed same-original old-pair consumer"
  liftIO <| IO.println s!"AS_LITERAL {asLiteral} {literalTarget}"
  liftIO <| IO.println s!"OLD_PAIR {oldPair} {oldPairTarget}"

  let mainRequired : Array Name := #[
    `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcPairTarget_holds,
    `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcFromWitnessTarget_holds,
    `Poincare4D.ActualOriginalCleanBoundaryArcs.normalizedRealizedWithCleanArcLedger_of_repaired,
    `Poincare4D.ActualOriginalCleanBoundaryArcs.protectedCleanArcSphereFamily_of_repaired,
    `Poincare4D.ActualOriginalCleanBoundaryArcs.actual_repaired_at_clean,
    `Poincare4D.ActualOriginalRepairedSphereLedger.actual_original_repaired_sphere_ledger,
    `Poincare4D.ActualRepairedSphereCleanArcs.actual_clean_physical_arcs,
    `Poincare4D.ActualRepairedSphereCleanArcs.originalUnitFootInteriorTarget_holds,
    `Poincare4D.ActualRepairedSphereCleanArcs.diskSelfPairsSubtypeTarget_holds,
    `Poincare4D.ActualRepairedSphereCleanArcs.boundedPlanarArcTarget_holds,
    `Poincare4D.ActualRepairedSphereCleanArcs.actual_finite_sheet_foot,
    `Poincare4D.ActualRepairedSphereCleanArcs.original_ball_bending_window,
    `Poincare4D.RegularSphereArcsTakeover.exists_regular_smooth_sphere_arc_avoiding_finset,
    `Poincare4D.ActualOriginalC3TransverseAssembly.originalSourceCollar_norm]
  let originalRequired : Array Name := #[
    `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcForgetTarget_holds,
    `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcPairForgetTarget_holds,
    `Poincare4D.ActualOriginalCleanBoundaryArcs.normalizedRealizedWithCleanArcLedger_forget,
    `Poincare4D.ActualOriginalCleanBoundaryArcs.protectedCleanArcSphereFamily_forget,
    `Poincare4D.ActualOriginalCleanBoundaryArcs.actual_repaired_at_clean_forget,
    `Poincare4D.ActualOriginalCleanBoundaryArcs.originalCleanArcPair_contract_iff]
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:3] do
    -- Check main suppliers before adding the remaining original consumers or any helper roots.
    let mut stack := if phase == 0 then #[main]
    else if phase == 1 then #[fromWitness, forget, pairForget, oldPair, asLiteral,
      `Poincare4D.ActualOriginalCleanBoundaryArcs.actual_original_clean_boundary_arcs_literal]
    else contracts.flatMap (fun (p, r, l, b, lp) => #[p, r, l, b, lp])
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
        if let some imp := Lean.Compiler.getImplementedBy? env n then
          unless inheritedCoreRuntime.contains n do
            throwError "Replaced mathematical closure {n} {imp}"
          liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {imp}"
        if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for e in vals.push ci.type do
          for k in e.getUsedConstants do
            unless seen.contains k do stack := stack.push k
    if phase < 2 then
      let required := if phase == 0 then mainRequired else originalRequired
      for n in required do
        unless seen.contains n do throwError "Missing actual original clean-arc dependency {n}"
        let some i := env.getModuleIdxFor? n | throwError "Missing provider for actual supplier {n}"
        liftIO <| IO.println s!"USES {n}"
        liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
      if phase == 0 then
        liftIO <| IO.println s!"MAIN_CLOSURE {seen.size}"
      else
        liftIO <| IO.println s!"ORIGINAL_CLOSURE {seen.size}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_CLEAN_BOUNDARY_ARCS_SAME_REPAIR_ALL_LABELS_ORIGINAL_DISK"
  liftIO <| IO.println "CLEAN_BOUNDARY_ARCS_ONLY_FRAMING_DISKS_DET_CASSON_AND_FULL_THEOREM_UNPROVED"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {mainRequired.size + originalRequired.size} EXACT_TARGETS {rawContracts.size} LITERALS {contracts.size} STD3 {allowed}"
