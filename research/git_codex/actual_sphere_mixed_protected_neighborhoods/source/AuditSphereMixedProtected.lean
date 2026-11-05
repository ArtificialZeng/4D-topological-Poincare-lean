import SphereMixedProtectedCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods

theorem checked_sphere_local_injection_literal : sphereLocalInjectionLiteralTarget :=
  sphereLocalInjection_exact.mp actual_sphere_local_injection

end Poincare4D.ActualSphereMixedProtectedNeighborhoods

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[
    `CompactFiniteProtectedTarget, `CompactFiniteProtectedLiteral, `CompactFiniteProtectedCore,
    `SphereLocalInjectionTarget, `SphereLocalInjectionLiteral, `SphereLocalInjectionCore,
    `SphereMixedUniqueFiberTarget, `SphereMixedUniqueFiberLiteral, `SphereMixedUniqueFiberCore,
    `SphereMixedProtectedTarget, `SphereMixedProtectedLiteral, `SphereMixedProtectedCore,
    `AuditSphereMixedProtected]
  let ownedSet := owned.foldl (fun (seen : Std.HashSet Name) m => seen.insert m) {}
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSphereMixedProtected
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

  let contracts : Array (Name × Name × Name × Name × Name) := #[
    (`Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_compact_finite_protected,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.compactFiniteProtectedTarget,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.compactFiniteProtectedLiteralTarget,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.compactFiniteProtected_exact,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_compact_finite_protected_literal),
    (`Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_local_injection,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereLocalInjectionTarget,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereLocalInjectionLiteralTarget,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereLocalInjection_exact,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.checked_sphere_local_injection_literal),
    (`Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_mixed_unique_fiber,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereMixedUniqueFiberTarget,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereMixedUniqueFiberLiteralTarget,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereMixedUniqueFiber_exact,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_mixed_unique_fiber_literal),
    (`Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_mixed_protected,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereMixedProtectedTarget,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereMixedProtectedLiteralTarget,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereMixedProtected_exact,
      `Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_mixed_protected_literal)]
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
    unless lpi.type == mkConst literal do
      throwError "Changed literal supplier type {literalProducer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
    liftIO <| IO.println s!"LITERAL {literalProducer} {literal}"
    liftIO <| IO.println s!"CONTRACT {contract} {raw} {literal}"

  let required : Array Name := #[
    `Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_compact_finite_protected,
    `Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_local_injection,
    `Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_mixed_unique_fiber,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.finite_injective_open_separation,
    `Poincare4D.ActualImmersionSelfPairs.exists_open_injOn_of_native_rank,
    `Poincare4D.ParametricImmersionSeparation.exists_open_injOn_of_euclidean_rank]
  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  for phase in [:2] do
    -- Required producers must occur in the final consumer's genuine dependency closure.
    let mut stack := if phase == 0 then
      #[`Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_mixed_protected]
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
    if phase == 0 then
      for n in required do
        unless seen.contains n do throwError "Missing actual mixed protection dependency {n}"
        let some i := env.getModuleIdxFor? n | throwError "Missing provider for actual supplier {n}"
        liftIO <| IO.println s!"USES {n}"
        liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
      liftIO <| IO.println s!"MAIN_CLOSURE {seen.size}"
  liftIO <| IO.println "ACTUAL_SELECTED_SPHERE_AND_EXPANDED_DISK_FULL_SOURCE_PROTECTION"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {contracts.size} LITERALS {contracts.size} STD3 {allowed}"
