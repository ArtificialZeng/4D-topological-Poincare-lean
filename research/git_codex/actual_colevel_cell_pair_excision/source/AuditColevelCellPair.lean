import ColevelCellPairMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualColevelCellPairExcision

theorem checked_frozen_raw : colevelCellSumTarget := actual_colevel_cell_sum

end Poincare4D.ActualColevelCellPairExcision

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ColevelBaseHomotopy,`ColevelCellInteriors,`ColevelCellPairComparison,`ColevelCellPairCore,`ColevelCellPairMain,`ColevelCellPairTarget,`ColevelComponentPairMaps,`ColevelFiniteDisjointExcision,`ColevelFiniteSigmaPair,`ColevelInclusionDiagram,`AuditColevelCellPair]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditColevelCellPair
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
  let producer := `Poincare4D.ActualColevelCellPairExcision.actual_colevel_cell_sum
  let target := `Poincare4D.ActualColevelCellPairExcision.colevelCellSumTarget
  let literal := `Poincare4D.ActualColevelCellPairExcision.actual_colevel_cell_sum_literal
  let some ci := env.find? producer | throwError "Missing actual ALL-cell inclusion sum producer"
  unless ci.type == mkConst target do throwError "Changed exact frozen R1 producer type"
  let some (.defnInfo ti) := env.find? target | throwError "Missing exact frozen R1 raw"
  let some li := env.find? literal | throwError "Missing complete R1 literal"
  unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed complete R1 literal"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"LITERAL {literal} {target}"
  let roots : Array Name := #[producer,literal,
    `Poincare4D.ActualColevelCellPairExcision.actual_colevel_cell_pair_excision,
    `Poincare4D.ActualColevelCellPairExcision.actual_colevel_cell_sum_value,
    `Poincare4D.ActualColevelCellPairExcision.finiteSigmaPairSum_bijective,
    `Poincare4D.ActualColevelCellPairExcision.finiteSigmaPairComponent_sum,
    `Poincare4D.ActualColevelCellPairExcision.finiteSigmaPairSum_components]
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
  let required : Array Name := #[`Poincare4D.ActualColevelCellPairExcision.colevelCellSumTarget_holds,
    `Poincare4D.ActualColevelCellPairExcision.colevelCellSum,
    `Poincare4D.ActualColevelCellPairExcision.cellIntoAdjunction_maps,
    `Poincare4D.ActualColevelCellPairExcision.colevelCellSum_baseExpansion_value,
    `Poincare4D.ActualColevelCellPairExcision.finiteDisjointPairSum_bijective,
    `Poincare4D.ActualColevelCellPairExcision.finiteDisjointPairEquiv_apply,
    `Poincare4D.ActualColevelCellPairExcision.finiteSigmaPairSum_bijective,
    `Poincare4D.ActualColevelCellPairExcision.finiteSigmaPairComponent_sum,
    `Poincare4D.ActualColevelCellPairExcision.finiteSigmaPairSum_components,
    `Poincare4D.ActualColevelCellPairExcision.cellLocalTransfer_bijective,
    `Poincare4D.ActualColevelCellPairExcision.cellLocalTransfer_square,
    `Poincare4D.ActualColevelCellPairExcision.interiorComponent_square,
    `Poincare4D.ActualColevelCellPairExcision.cellInteriorHomeomorph,
    `Poincare4D.ActualColevelCellPairExcision.cellInteriorHomeomorph_point,
    `Poincare4D.ActualColevelCellPairExcision.isOpen_openCellImage,
    `Poincare4D.ActualColevelCellPairExcision.openCellImage_pairwise_disjoint,
    `Poincare4D.ActualColevelCellPairExcision.lower_union_openCellImages,
    `Poincare4D.ActualColevelCellPairExcision.relativeBaseExpansion_bijective,
    `Poincare4D.ActualColevelCellPairExcision.cellFace_to_collar_bijective,
    `Poincare4D.ActualColevelCellPairExcision.cellInterior_excision_bijective,
    `Poincare4D.ActualColevelLowerCollar.actual_colevel_lower_collar,
    `Poincare4D.ActualAllStrataCellFaceCollar.actual_all_strata_cell_face_collar,
    `DifferentialGeometry.Topology.integralRelativeOpenExcisionIso,
    `DifferentialGeometry.Topology.integralRelativeHomologyHomeomorphIso,
    `DifferentialGeometry.Topology.integralRelativeHomologyMap_bijective_of_absolute_and_subspace,
    `DifferentialGeometry.Topology.integralRelativeHomologyMap_comp,
    `DifferentialGeometry.Homology.disjointRelativeHomologyIso,
    `DifferentialGeometry.Homology.disjointRelativeHomologyIso_ι_hom,
    `DifferentialGeometry.Homology.relativeHomologySigmaIso,
    `DifferentialGeometry.Homology.relativeHomologySigmaIso_ι_hom]
  for n in required do
    unless seen.contains n do throwError "Missing actual cell-pair supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "SAME_ADJUNCTION_ALL_STRATA_LITERAL_INCLUSION_FINITE_SUM_REAL_LOCAL_GLOBAL_COLLARS_OPEN_EXCISION_AND_COMPONENT_HOMEOMORPHISMS_EMPTY_INDEX_ALLOWED"
  liftIO <| IO.println "EXACT_R1_ONLY_NO_BASIS_MATRIX_ORIENTATION_UNIT_WHITNEY_DET_CASSON_CANCELLATION_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
