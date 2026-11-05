import AdjacentColevelBoundaryMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAdjacentColevelBoundaryGate
theorem checked_raw : Poincare4D.ActualAdjacentColevelBoundary.adjacentColevelBoundaryTarget := Poincare4D.ActualAdjacentColevelBoundary.actual_adjacent_colevel_boundary
end Poincare4D.ActualAdjacentColevelBoundaryGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`AdjacentColevelBoundaryTarget,`AdjacentColevelBoundaryCore,`AdjacentColevelBoundaryMain,`AuditAdjacentColevelBoundary]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditAdjacentColevelBoundary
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
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[`Poincare4D.ActualAdjacentColevelBoundary.actual_adjacent_colevel_boundary]
  let targets : Array Name := #[`Poincare4D.ActualAdjacentColevelBoundary.adjacentColevelBoundaryTarget]
  let literals : Array Name := #[`Poincare4D.ActualAdjacentColevelBoundary.actual_adjacent_colevel_boundary_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualAdjacentColevelBoundary.adjacentBoundary_bijective_iff]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial actual closure {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Mathematical implementedBy actual closure {n}: {impl}"
        liftIO <| IO.println s!"INHERITED_RUNTIME_MAPPING {n} {impl}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  liftIO <| IO.println "ADDITIONAL_ACTUAL_CLOSURE_ROOT_BASIS_CONJUGACY_IFF_NOT_RAW_DIRECT_DEPENDENCY"
  let required : Array Name := #[`Poincare4D.ActualAdjacentColevelBoundary.geometricBoundary,`Poincare4D.ActualAdjacentColevelBoundary.lowerThreeToUpperTwo,`Poincare4D.ActualAdjacentColevelBoundary.adjacentBoundaryMap,`Poincare4D.ActualAdjacentColevelBoundary.linearMap_finsupp_column_expansion,`Poincare4D.ActualAdjacentColevelBoundary.adjacentBoundary_bijective_iff,`Poincare4D.ActualChosenColevelCoordinates.chosen_read_colevel_coordinates,`Poincare4D.ActualChosenColevelCoordinates.basis_colevelCoordinates,`Poincare4D.ActualColevelThreeBasis.actual_colevel_three_basis,`Poincare4D.ActualColevelTwoBasis.actual_colevel_two_basis,`Poincare4D.ActualNativeThreeLowerRead.wholeLowerHomeomorph]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #[]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_SAME_A2_A3_RELATIVE_CONNECTING_LOWER_TRANSPORT_SAME_SRET_INTEGER_BOUNDARY_ALL_STRATA_FULL_FINSUPP_COLUMNS_EXACT_CHOSEN_READ_BASIS_CONJUGACY_NOT_ACTUAL_INVERTIBILITY_ZERO_FRAMING_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
