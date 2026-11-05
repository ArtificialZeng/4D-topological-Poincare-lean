import ColevelThreeBasisMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualColevelThreeBasis

theorem checked_frozen_raw : colevelThreeBasisTarget := actual_colevel_three_basis

end Poincare4D.ActualColevelThreeBasis

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ColevelThreeAssembly,`ColevelThreeBasisCore,`ColevelThreeBasisMain,`ColevelThreeBasisTarget,`ColevelThreeCellExcision,`ColevelThreeCoordinates,`ColevelThreeLocalPair,`AuditColevelThreeBasis]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditColevelThreeBasis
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
  let producer := `Poincare4D.ActualColevelThreeBasis.actual_colevel_three_basis
  let target := `Poincare4D.ActualColevelThreeBasis.colevelThreeBasisTarget
  let literal := `Poincare4D.ActualColevelThreeBasis.actual_colevel_three_basis_literal
  let some ci := env.find? producer | throwError "Missing actual ALL-strata degree-three basis producer"
  unless ci.type == mkConst target do throwError "Changed exact frozen C3 producer type"
  let some (.defnInfo ti) := env.find? target | throwError "Missing exact frozen C3 raw"
  let some li := env.find? literal | throwError "Missing complete C3 literal"
  unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed complete C3 literal"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"LITERAL {literal} {target}"
  let roots : Array Name := #[producer,literal,
    `Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass_boundary]

  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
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
  let required : Array Name := #[
    `Poincare4D.ActualColevelThreeBasis.colevelThreeBasisTarget_holds,
    `Poincare4D.ActualColevelThreeBasis.colevelThreeBasisMap,
    `Poincare4D.ActualColevelThreeBasis.allCellCore3,
    `Poincare4D.ActualColevelThreeBasis.allCellCore3_maps,
    `Poincare4D.ActualColevelThreeBasis.allUpperCore3,
    `Poincare4D.ActualColevelThreeBasis.allUpperCore3_maps,
    `Poincare4D.ActualColevelThreeBasis.allCellCore3_relative_bijective,
    `Poincare4D.ActualColevelThreeBasis.allCell_off_three_subsingleton,
    `Poincare4D.ActualColevelThreeBasis.closedDisk_relative_three_subsingleton,
    `Poincare4D.ActualColevelThreeBasis.actualLocalThreeCoreClass_primitive,
    `Poincare4D.ActualColevelThreeBasis.actualMixedThreeCellCoordinates_bijective,
    `Poincare4D.ActualColevelThreeBasis.allDegreeCellSum,
    `Poincare4D.ActualColevelThreeBasis.allDegreeCellSum_baseExpansion_value,
    `Poincare4D.ActualColevelThreeBasis.allDegreeCellSum_bijective,
    `Poincare4D.ActualColevelThreeBasis.adjunctionPairTransport3_bijective,
    `Poincare4D.ActualColevelThreeBasis.actual_three_core_inclusion_transport,
    `Poincare4D.ActualColevelThreeBasis.colevelThreeAssembly_eq_basis,
    `Poincare4D.ActualColevelThreeBasis.colevelThreeAssembly_bijective,
    `Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass,
    `Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass_primitive,
    `Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass_boundary,
    `Poincare4D.ActualAllStrataLocalTwoPair.handleCore_relative_bijective,
    `Poincare4D.ActualAllStrataLocalTwoPair.halfHandleCore_relative_bijective,
    `Poincare4D.ActualAllStrataLocalTwoPair.diskValue_relative_bijective,
    `Poincare4D.ActualColevelTwoBasis.mixedCoordinateMap_bijective,
    `Poincare4D.ActualColevelTwoBasis.adjunctionToUpper_maps,
    `Poincare4D.ActualColevelTwoBasis.upperToAdjunction_maps,
    `Poincare4D.ActualColevelCellPairExcision.finiteDisjointPairSum_bijective,
    `Poincare4D.ActualColevelCellPairExcision.cellLocalTransfer_bijective,
    `Poincare4D.ActualColevelCellPairExcision.cellLocalTransfer_square,
    `Poincare4D.ActualColevelCellPairExcision.relativeBaseExpansion_bijective,
    `Poincare4D.ActualColevelLowerCollar.actual_colevel_lower_collar,
    `Poincare4D.ActualAllStrataCellFaceCollar.actual_all_strata_cell_face_collar,
    `DifferentialGeometry.Topology.integralRelativeOpenExcisionIso,
    `DifferentialGeometry.Topology.integralRelativeHomologyHomeomorphIso,
    `DifferentialGeometry.Topology.integralRelativeHomologyMap_comp,
    `DifferentialGeometry.Topology.integralEuclideanLocalZero_subsingleton,
    `DifferentialGeometry.Topology.integralLocalHomology_subsingleton_of_finrank_lt]
  for n in required do
    unless seen.contains n do throwError "Missing actual cell-pair supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "SAME_F_A_A_ALL_STRATA_TRUE_H3_CORE_BASIS_EXISTING_SOURCE_CLASS_LITERAL_FINSUPP_REAL_LOCAL_OFFDEGREE_AND_N3_EXCISION_EMPTY_MIXED_ALLOWED"
  liftIO <| IO.println "EXACT_C3_BASIS_ONLY_NO_BOUNDARY_MATRIX_INCIDENCE_VANISHING_OR_UNIT_WHITNEY_DET_CASSON_CANCELLATION_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
