import ColevelLowerCollarMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualColevelLowerCollar.Gate
theorem checked_raw : Poincare4D.ActualColevelLowerCollar.colevelLowerCollarTarget := Poincare4D.ActualColevelLowerCollar.actual_colevel_lower_collar
end Poincare4D.ActualColevelLowerCollar.Gate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ColevelLowerCollarTarget,`ColevelLowerRadius,`ColevelLowerStep,`ColevelCollarParameters,`ColevelLowerContinuity,`ColevelLowerCollarCore,`ColevelLowerCollarMain,`AuditColevelLowerCollar]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditColevelLowerCollar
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
  let producers : Array Name := #[`Poincare4D.ActualColevelLowerCollar.actual_colevel_lower_collar]
  let targets : Array Name := #[`Poincare4D.ActualColevelLowerCollar.colevelLowerCollarTarget]
  let literals : Array Name := #[`Poincare4D.ActualColevelLowerCollar.actual_colevel_lower_collar_literal]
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
  let required : Array Name := #[`Poincare4D.ActualColevelLowerCollar.colevelLowerCollarTarget_holds,`Poincare4D.ActualColevelLowerCollar.actualLowerCollarHomotopy,`Poincare4D.ActualColevelLowerCollar.actualLowerCollarHomotopy_zero,`Poincare4D.ActualColevelLowerCollar.actualLowerCollarHomotopy_lower,`Poincare4D.ActualColevelLowerCollar.actualLowerCollarHomotopy_one,`Poincare4D.ActualColevelLowerCollar.actualLowerCollarHomotopy_cell,`Poincare4D.ActualColevelLowerCollar.continuous_adjunctionRadius,`Poincare4D.ActualColevelLowerCollar.lowerNeighborhood_isOpen,`Poincare4D.ActualColevelLowerCollar.lowerCopy_subset_neighborhood,`Poincare4D.ActualColevelLowerCollar.adjunctionStep,`Poincare4D.ActualColevelLowerCollar.cellStep_face,`Poincare4D.ActualColevelLowerCollar.adjunctionStep_mem,`Poincare4D.ActualColevelLowerCollar.adjunctionStep_zero,`Poincare4D.ActualColevelLowerCollar.adjunctionStep_one_lower,`Poincare4D.ActualColevelLowerCollar.adjunctionStep_cell,`Poincare4D.ActualColevelLowerCollar.continuous_lowerHomotopyFunction,`Poincare4D.ActualColevelLowerCollar.continuous_parameterStep,`Poincare4D.ActualColevelLowerCollar.continuous_cellParameterStep,`Poincare4D.ActualColevelLowerCollar.parameterProjection_isQuotientMap,`Poincare4D.ActualColevelLowerCollar.restrictedAdjunctionQuotient_isQuotientMap,`Poincare4D.ActualColevelLowerCollar.collarParameterHomeomorph,`Poincare4D.ActualColevelLowerCollar.continuous_parameterToSum,`Poincare4D.ActualColevelLowerCollar.isOpenMap_parameterToSum,`Topology.IsQuotientMap.restrictPreimage_isOpen,`Topology.IsQuotientMap.continuous_lift_prod_right,`Poincare4D.ActualAllStrataCellFaceCollar.actualCellCollarHomotopy,`Poincare4D.ActualAllStrataCellFaceCollar.actualCellCollarHomotopy_face,`Poincare4D.ActualAllStrataCellFaceCollar.actualCellCollarHomotopy_radius,`Poincare4D.ActualAllStrataCellFaceCollar.continuous_cellRadius,`Poincare4D.ActualAllStrataCellFaceCollar.onFace_iff_radius]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["cellSpace","onFace","adjunction_coherence"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_SAME_COLEVEL_ADJUNCTION_OPEN_LOWER_COLLAR_QUOTIENT_PRODUCT_DESCENT_ALL_LOWER_FIXED_SAME_CELL_TRAJECTORIES_EMPTY_MIXED_STRATA_NO_EXCISION_OR_BASIS"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
