import MatchedSheetWhitneyCircleCore
import Lean

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualMatchedWhitneyBoundary

theorem checked_actual_matched_sheet_whitney_circle : matchedSheetWhitneyCircleTarget :=
  actual_matched_sheet_whitney_circle

end Poincare4D.ActualMatchedWhitneyBoundary

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `MatchedWhitneyPathsTarget,
    `MatchedWhitneyPathsLiteral,
    `MatchedWhitneyPathsCore,
    `TwoHalfNullCircleTarget,
    `TwoHalfNullCircleLiteral,
    `TwoHalfNullCircleCore,
    `MatchedSheetWhitneyCircleTarget,
    `MatchedSheetWhitneyCircleLiteral,
    `MatchedSheetWhitneyCircleCore,
    `AuditActualMatchedWhitneyBoundary]
  let ownedSet := owned.foldl (fun (seen : Std.HashSet Name) m => seen.insert m) {}
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditActualMatchedWhitneyBoundary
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

  let main := `Poincare4D.ActualMatchedWhitneyBoundary.actual_matched_sheet_whitney_circle
  let contracts : Array (Name × Name × Name) := #[
    (main, `Poincare4D.ActualMatchedWhitneyBoundary.matchedSheetWhitneyCircleTarget,
      `Poincare4D.ActualMatchedWhitneyBoundary.matchedSheetWhitneyCircle_exact),
    (`Poincare4D.ActualMatchedWhitneyBoundary.actual_matched_whitney_paths,
      `Poincare4D.ActualMatchedWhitneyBoundary.matchedWhitneyPathsTarget,
      `Poincare4D.ActualMatchedWhitneyBoundary.matchedWhitneyPaths_exact),
    (`Poincare4D.ActualMatchedWhitneyBoundary.actual_two_half_null_circle,
      `Poincare4D.ActualMatchedWhitneyBoundary.twoHalfNullCircleTarget,
      `Poincare4D.ActualMatchedWhitneyBoundary.twoHalfNullCircle_exact)]
  for (proof, raw, exactType) in contracts do
    let some (.thmInfo p) := env.find? proof | throwError "Missing actual proof {proof}"
    let some (.defnInfo r) := env.find? raw | throwError "Missing frozen raw {raw}"
    let some (.thmInfo e) := env.find? exactType | throwError "Missing full literal {exactType}"
    unless p.levelParams.isEmpty && r.levelParams.isEmpty && e.levelParams.isEmpty &&
        p.type == mkConst raw do throwError "Changed actual proof type {proof}"
    let .app (.app (.const `Iff _) lhs) rhs := e.type | throwError "Wrong literal type {exactType}"
    unless lhs == mkConst raw && rhs.isForall &&
        (← liftTermElabM <| Meta.isDefEq rhs r.value) do
      throwError "Changed full literal body {exactType}"
    liftIO <| IO.println s!"SUPPLIED {proof} {raw}"
    liftIO <| IO.println s!"CONTRACT {exactType} {raw} INLINE"
  let required : Array Name := #[
    `Poincare4D.ActualMatchedWhitneyBoundary.actual_matched_whitney_paths,
    `Poincare4D.ActualMatchedWhitneyBoundary.actual_two_half_null_circle,
    `Poincare4D.ActualIntervalWhitneyCircle.actual_sheet_whitney_circle,
    `Poincare4D.WhiskeredWhitney.mapped_source_paths_homotopic_of_labels,
    `Poincare4D.WhiskeredWhitney.homotopic_paths_loop_null,
    `DifferentialGeometry.Topology.pathToCircle_nullhomotopic_iff,
    `Poincare4D.ActualOriginalResidualGroupLabels.cellBoundaryThree_simplyConnected,
    `Poincare4D.WhitneyBoundaryCircle.exists_embedded_circle_of_two_arcs]
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[main]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        unless inheritedCoreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in required do
    unless seen.contains n do throwError "Missing actual circle dependency {n}"
    let some i := env.getModuleIdxFor? n | throwError "Missing provider {n}"
    liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_RETAINED_EQUAL_LABELS_SAME_PHYSICAL_WHITNEY_CIRCLE_NULL"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
