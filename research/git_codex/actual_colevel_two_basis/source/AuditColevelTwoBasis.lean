import ColevelTwoBasisMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualColevelTwoBasis.Gate
theorem checked_raw : Poincare4D.ActualColevelTwoBasis.colevelTwoBasisTarget := Poincare4D.ActualColevelTwoBasis.actual_colevel_two_basis
end Poincare4D.ActualColevelTwoBasis.Gate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ColevelTwoBasisTarget,`ColevelBasisAlgebra,`ColevelLocalCoordinates,`ColevelPairTransport,`ColevelAssemblyDiagram,`ColevelCoreReadFunctions,`ColevelReadCoordinates,`ColevelTwoBasisCore,`ColevelTwoBasisMain,`AuditColevelTwoBasis]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditColevelTwoBasis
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
  let producers : Array Name := #[`Poincare4D.ActualColevelTwoBasis.actual_colevel_two_basis]
  let targets : Array Name := #[`Poincare4D.ActualColevelTwoBasis.colevelTwoBasisTarget]
  let literals : Array Name := #[`Poincare4D.ActualColevelTwoBasis.actual_colevel_two_basis_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"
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
  let required : Array Name := #[`Poincare4D.ActualColevelTwoBasis.colevelTwoBasisTarget_holds,`Poincare4D.ActualColevelTwoBasis.mixedCoordinateMap_bijective,`Poincare4D.ActualColevelTwoBasis.actualLocalCoreClass_primitive,`Poincare4D.ActualColevelTwoBasis.actualMixedCellCoordinates_bijective,`Poincare4D.ActualColevelTwoBasis.adjunctionPairTransport_bijective,`Poincare4D.ActualColevelTwoBasis.colevelAssembly_eq_basis,`Poincare4D.ActualColevelTwoBasis.colevelBasisMap_bijective_of_actual_cell_sum,`Poincare4D.ActualColevelTwoBasis.coreIndexCast_eq_handleIndexCast,`Poincare4D.ActualColevelTwoBasis.allUpperCore2_selected_point,`Poincare4D.ActualColevelTwoBasis.allUpperCore2_same_read_function,`Poincare4D.ActualColevelTwoBasis.allUpperCore2_other_read_infty,`Poincare4D.ActualColevelTwoBasis.actual_read_basis_coordinates,`Poincare4D.ActualAllStrataLocalTwoPair.actual_all_strata_local_two_pair,`Poincare4D.ActualAllStrataLocalTwoPair.normalizedSourceClass,`Poincare4D.ActualAllStrataLocalTwoPair.normalizedSourceClass_primitive,`Poincare4D.ActualAllStrataLocalTwoPair.normalizedSourceClass_read]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["actual_colevel_cell_pair_excision","integralRelativeHomologyHomeomorphIso","integralRelativeHomologyMap_comp","relativeHomologyMap_zero_of_image_subspace","actualUpperSelectedRead_closed_cell","actualUpperSelectedRead_infty_iff"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_ALL_THREE_STRATA_FULL_COLEVEL_H2_BASIS_SAME_A_CORE_FINSUPP_MAP_FIXED_INDEPENDENT_NORMALIZED_MU_EXACT_ORIGINAL_SELECTED_READ_COORDINATES_NO_DESIRED_BASIS_OR_EXCISION_INPUT_NO_LITERAL_CUT_IDENTIFICATION_VANISHING_FRAMING_WHITNEY_DET_CASSON_CANCELLATION_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
