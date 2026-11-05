import SelectedSphereInteriorMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedSphereInterior

theorem checked_selected_sphere_interior : selectedSphereInteriorTarget :=
  actual_selected_sphere_interior

end Poincare4D.ActualSelectedSphereInterior

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SelectedSphereInteriorTarget, `SelectedSphereInteriorLiteral,
    `SelectedSphereInteriorCore, `SelectedSphereInteriorMain, `AuditSelectedSphereInterior]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSelectedSphereInterior
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count + 1
      if isPrivateName n then priv := priv + 1
      if n.isInternalDetail then gen := gen + 1
      modules := modules.insert m (modules.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"

  let contracts : Array (Name × Name × Name × Name × Name) := #[
    (`Poincare4D.ActualSelectedSphereInterior.actual_joint_sphere_interior,
      `Poincare4D.ActualSelectedSphereInterior.jointSphereInteriorTarget,
      `Poincare4D.ActualSelectedSphereInterior.jointSphereInteriorLiteralTarget,
      `Poincare4D.ActualSelectedSphereInterior.jointSphereInterior_exact,
      `Poincare4D.ActualSelectedSphereInterior.actual_joint_sphere_interior_literal),
    (`Poincare4D.ActualSelectedSphereInterior.actual_selected_sphere_interior,
      `Poincare4D.ActualSelectedSphereInterior.selectedSphereInteriorTarget,
      `Poincare4D.ActualSelectedSphereInterior.selectedSphereInteriorLiteralTarget,
      `Poincare4D.ActualSelectedSphereInterior.selectedSphereInterior_exact,
      `Poincare4D.ActualSelectedSphereInterior.actual_selected_sphere_interior_literal)]
  for (producer, raw, literal, contract, literalProducer) in contracts do
    let some (.thmInfo pi) := env.find? producer | throwError "Missing actual producer {producer}"
    let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen raw {raw}"
    let some (.defnInfo li) := env.find? literal | throwError "Missing full literal {literal}"
    let some (.thmInfo bi) := env.find? contract | throwError "Missing compiled raw/literal contract {contract}"
    let some (.thmInfo lpi) := env.find? literalProducer | throwError "Missing literal producer {literalProducer}"
    unless pi.type == mkConst raw do throwError "Changed exact raw type {producer} {raw}"
    unless bi.type == mkApp2 (mkConst `Iff) (mkConst raw) (mkConst literal) do
      throwError "Changed compiled raw/literal contract {contract}"
    unless li.value.isForall && (← liftTermElabM <| Meta.isDefEq ri.value li.value) do
      throwError "Changed explicit full literal body {literal}"
    unless lpi.type.isForall && (← liftTermElabM <| Meta.isDefEq lpi.type li.value) do
      throwError "Changed complete inline supplier type {literalProducer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
    liftIO <| IO.println s!"LITERAL {literalProducer} {literal}"
    liftIO <| IO.println s!"CONTRACT {contract} {raw} {literal}"

  let required : Array Name := #[
    `Poincare4D.ActualSelectedSphereInterior.selectedSphereInteriorTarget_holds,
    `Poincare4D.ActualSelectedSphereInterior.jointSphereInteriorTarget_holds,
    `Poincare4D.ActualOriginalExpandedSphereLedgerApplication.fixedSelectedSphereProperty,
    `Poincare4D.ActualMaskedCapSphereFeet.selectedSphere,
    `Poincare4D.ActualIncomingJointCollar.phase_norm,
    `PartialDiffeomorph.isLocalDiffeomorphAt,
    `IsLocalDiffeomorphAt.isInteriorPoint_iff,
    `ModelWithCorners.isOpen_interior,
    `generalized_tube_lemma]
  let inheritedCoreRuntime : Array Name := #[`Lean.Name.anonymous, `Lean.Name.str, `Nat.repr,
    `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:2] do
    -- Check the required geometry from the selected-sphere producer alone.
    let mut stack := if phase == 0 then
      #[`Poincare4D.ActualSelectedSphereInterior.actual_selected_sphere_interior]
    else contracts.flatMap (fun (p, r, l, b, lp) => #[p, r, l, b, lp])
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
        if let some imp := Lean.Compiler.getImplementedBy? env n then
          unless inheritedCoreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"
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
    if phase == 0 then
      for n in required do
        unless seen.contains n do throwError "Missing actual selected-sphere interior dependency {n}"
        let some i := env.getModuleIdxFor? n | throwError "Missing provider for actual supplier {n}"
        liftIO <| IO.println s!"USES {n}"
        liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
      liftIO <| IO.println s!"MAIN_CLOSURE {seen.size}"
  liftIO <| IO.println "ACTUAL_ZERO_TWO_LIFT_SPHERE_AND_SAME_SELECTED_FAMILY_INTERIOR_FOR_STRICTLY_SMALLER_BALL"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
