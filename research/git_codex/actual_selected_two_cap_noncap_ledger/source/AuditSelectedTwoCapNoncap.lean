import SelectedTwoCapNoncapMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedTwoCapNoncapGate
theorem checked_raw : ActualSelectedTwoCapNoncapLedger.selectedTwoCapNoncapLedgerTarget :=
  ActualSelectedTwoCapNoncapLedger.actual_selected_two_cap_noncap_ledger
end Poincare4D.ActualSelectedTwoCapNoncapGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SelectedTwoCapNoncapTarget,`SelectedTwoCapNoncapCore,`SelectedTwoCapNoncapMain,`AuditSelectedTwoCapNoncap]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSelectedTwoCapNoncap
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    unless modules.getD m 0 > 0 do throwError "Missing actual owned module {m}"
  let producers : Array Name := #[`Poincare4D.ActualSelectedTwoCapNoncapLedger.actual_selected_two_cap_noncap_ledger]
  let targets : Array Name := #[`Poincare4D.ActualSelectedTwoCapNoncapLedger.selectedTwoCapNoncapLedgerTarget]
  let literals : Array Name := #[`Poincare4D.ActualSelectedTwoCapNoncapLedger.actual_selected_two_cap_noncap_ledger_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer {producers[i]!}"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing exact raw {targets[i]!}"
    let expected ←liftTermElabM <| Meta.forallTelescope ti.type fun xs _ =>
      Meta.mkForallFVars xs (mkAppN (mkConst targets[i]!) xs)
    unless (←liftTermElabM <| Meta.isDefEq ci.type expected) do
      throwError "Changed EXACT complete parameterized raw producer type {producers[i]!}"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    if i < literals.size then
      let some li := env.find? literals[i]! | throwError "Missing complete literal"
      let literalExpected ←liftTermElabM <| Meta.forallTelescope ti.type fun xs _ =>
        Meta.mkForallFVars xs (mkAppN ti.value xs)
      unless (←liftTermElabM <| Meta.isDefEq li.type literalExpected) do
        throwError "Changed FULL native/source/parameter literal {literals[i]!}"
      liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let roots : Array Name := producers ++ literals
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Unproved actual closure axiom {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Mathematical implementedBy {n}: {impl}"
        liftIO <| IO.println s!"INHERITED_RUNTIME_MAPPING {n} {impl}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualSelectedTwoCapNoncapLedger.independent_caps_off_core,`Poincare4D.ActualSelectedTwoCapNoncapLedger.selectedTwoCapNoncapLedgerTarget_holds,`Poincare4D.ActualPhaseLiftCompression.exists_transition_annulus_avoiding_opposing,`Poincare4D.ActualPhaseLiftCompression.actual_noncentral_positive_coordinates,`Poincare4D.ActualPhaseLiftCompression.unique_central_opposite_hit,`Poincare4D.ActualPhaseLiftCompression.noncore_profile_in_annulus,`Poincare4D.ActualPhaseLiftCompression.clock_monotone_of_actual_data,`Poincare4D.ActualPhaseLiftCompression.two_lift_middle_eq,`Poincare4D.ActualIncomingJointCollar.roundedCompression_middle_mark]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "SAME_SELECTED_CAPS_PROFILES_REAL_NONCAP_RESERVED_UNIT_INTERNALLY_CHOSEN_COMPACT_TRANSITION_COLLAR_NOT_ORIGINAL_ONLY_OR_UNIT_IN_ANY_SMALL_CUT"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {producers.size} FULL_LITERALS {literals.size} NONCAP_LEDGER_TARGETS 1 ORIGINAL_TARGETS 0 STD3 {allowed}"
