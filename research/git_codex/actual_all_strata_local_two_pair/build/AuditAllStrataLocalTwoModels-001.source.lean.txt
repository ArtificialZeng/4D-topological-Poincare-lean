import NormalizedDiskReadMain
import AuditAllStrataLocalTwoPair
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAllStrataLocalTwoPair

theorem checked_complete_models_raw : normalizedClosedDiskReadTarget ∧ allStrataLocalTwoPairTarget :=
  actual_all_strata_local_two_models

end Poincare4D.ActualAllStrataLocalTwoPair

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`AllDegreeClosedDiskRadial,`AllStrataDegreeTwoCore,`AllStrataLocalTwoPairCore,`AllStrataLocalTwoPairMain,`AllStrataLocalTwoPairTarget,`AuditAllStrataLocalTwoPair,`ClosedDiskEuclideanPair,`LocalModelContractions,`LocalModelPairEquivalences,`NormalizedDiskReadCore,`NormalizedDiskReadGeometry,`NormalizedDiskReadLocalizers,`NormalizedDiskReadMain,`NormalizedDiskReadTarget,`AuditAllStrataLocalTwoModels]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditAllStrataLocalTwoModels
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
  let producers : Array Name := #[
    `Poincare4D.ActualAllStrataLocalTwoPair.actual_all_strata_local_two_pair,
    `Poincare4D.ActualAllStrataLocalTwoPair.actual_normalized_closed_disk_read]
  let targets : Array Name := #[
    `Poincare4D.ActualAllStrataLocalTwoPair.allStrataLocalTwoPairTarget,
    `Poincare4D.ActualAllStrataLocalTwoPair.normalizedClosedDiskReadTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualAllStrataLocalTwoPair.actual_all_strata_local_two_pair_literal,
    `Poincare4D.ActualAllStrataLocalTwoPair.actual_normalized_closed_disk_read_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing full literal"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed full literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualAllStrataLocalTwoPair.actual_all_strata_local_two_models]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualAllStrataLocalTwoPair.allStrataLocalTwoPairTarget_holds,
    `Poincare4D.ActualAllStrataLocalTwoPair.allCell_off_two_subsingleton,
    `Poincare4D.ActualAllStrataLocalTwoPair.allCellCore2_relative_bijective,
    `Poincare4D.ActualAllStrataLocalTwoPair.handleCore_relative_bijective,
    `Poincare4D.ActualAllStrataLocalTwoPair.halfHandleCore_relative_bijective,
    `Poincare4D.ActualAllStrataLocalTwoPair.handleContraction_onFace,
    `Poincare4D.ActualAllStrataLocalTwoPair.halfHandleContraction_onFace,
    `Poincare4D.ActualAllStrataLocalTwoPair.diskValue_relative_bijective,
    `Poincare4D.ActualAllStrataLocalTwoPair.closedDisk_relative_two_subsingleton,
    `Poincare4D.ActualAllStrataLocalTwoPair.cellDegree,
    `Poincare4D.ActualAllStrataLocalTwoPair.cellFace,
    `Poincare4D.ActualAllStrataLocalTwoPair.allCellCore2,
    `Poincare4D.ActualAllStrataLocalTwoPair.allCellCore2_maps,
    `Poincare4D.ActualAllStrataLocalTwoPair.normalizedClosedDiskReadTarget_holds,
    `Poincare4D.ActualAllStrataLocalTwoPair.normalizedSourceClass,
    `Poincare4D.ActualAllStrataLocalTwoPair.normalizedSourceClass_primitive,
    `Poincare4D.ActualAllStrataLocalTwoPair.normalizedSourceClass_read,
    `Poincare4D.ActualAllStrataLocalTwoPair.sourceCanonicalLocalizer,
    `Poincare4D.ActualAllStrataLocalTwoPair.sourceCanonicalLocalizer_bijective,
    `Poincare4D.ActualAllStrataLocalTwoPair.closedDiskRead_localizer_square,
    `Poincare4D.ActualAllStrataLocalTwoPair.targetGenerator_primitive,
    `Poincare4D.ActualAllStrataLocalTwoPair.closedDiskRelativeRead,
    `Poincare4D.ActualAllStrataLocalTwoPair.targetGenerator,
    `Poincare4D.ActualAllStrataLocalTwoPair.continuous_closedDiskRead,
    `Poincare4D.ActualAllStrataLocalTwoPair.closedDiskReadMap_comp_interior,
    `Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceLocalization_bijective,
    `Poincare4D.ActualOriginalTwoCoreRelativeRead.targetLocalization_bijective,
    `Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceInteriorInclusion_local_bijective,
    `Poincare4D.ActualOriginalTwoCoreRelativeRead.targetFiniteInclusion_local_bijective]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["integralRelativeHomologyMap_bijective_of_absolute_and_subspace","integralEuclideanLocalZero_subsingleton","integralLocalHomology_subsingleton_of_finrank_lt","puncturedSpaceSphereHomotopyEquiv_inv_apply","onFace","cellSpace","integral_canonical_sphere_primitive","integralAbsoluteToRelativeIsoOfContractible","openProductCollapse_continuous"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Actual supplier ambiguous/missing {suffix}: {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let mut muSeen : Std.HashSet Name := {}
  let mut muStack := #[`Poincare4D.ActualAllStrataLocalTwoPair.normalizedSourceClass]
  while !muStack.isEmpty do
    let n := muStack.back!
    muStack := muStack.pop
    unless muSeen.contains n do
      muSeen := muSeen.insert n
      let some ci := env.find? n | throwError "Unknown independent mu closure {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless muSeen.contains k do muStack := muStack.push k
  let forbidden : Array Name := #[
    `Poincare4D.ActualAllStrataLocalTwoPair.closedDiskRelativeRead,
    `Poincare4D.ActualAllStrataLocalTwoPair.closedDiskReadMap,
    `Poincare4D.ActualAllStrataLocalTwoPair.normalizedPuncturedRead,
    `Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRead,
    `Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRelativeRead]
  for n in forbidden do
    if muSeen.contains n then throwError "Source generator depends on read/original D producer {n}"
  liftIO <| IO.println s!"MU_INDEPENDENT_READ_AND_ORIGINAL_D_CLOSURE {muSeen.size}"
  liftIO <| IO.println "ACTUAL_FULL_R2_ALL_ORIGINAL_STRATA_LOCAL_H2_MODELS_AND_INDEPENDENT_CANONICAL_NORMALIZED_SOURCE_CLASS_PRIMITIVE_TRUE_FIXED_CLOSED_DISK_RELATIVE_READ_VALUE_EMPTY_MIXED_FAMILIES_NO_ORIGINAL_ELIGIBLE_POINT_D"
  liftIO <| IO.println "NO_R1_COLEVEL_EXCISION_GLOBAL_RELATIVE_C2_BASIS_INTEGER_MATRIX_ALGEBRAIC_VANISHING_WHITNEY_DET_CASSON_CANCELLATION_OR_ORIGINAL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
