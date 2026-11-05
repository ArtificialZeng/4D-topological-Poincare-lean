import AllStrataLocalTwoPairMain
import AllDegreeClosedDiskRadial
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAllStrataLocalTwoPair

theorem checked_full_raw : allStrataLocalTwoPairTarget := actual_all_strata_local_two_pair

end Poincare4D.ActualAllStrataLocalTwoPair

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`AllStrataLocalTwoPairTarget,`LocalModelContractions,`LocalModelPairEquivalences,`AllDegreeClosedDiskRadial,`AllStrataDegreeTwoCore,`ClosedDiskEuclideanPair,`AllStrataLocalTwoPairCore,`AllStrataLocalTwoPairMain,`AuditAllStrataLocalTwoPair]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditAllStrataLocalTwoPair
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
  let producer := `Poincare4D.ActualAllStrataLocalTwoPair.actual_all_strata_local_two_pair
  let target := `Poincare4D.ActualAllStrataLocalTwoPair.allStrataLocalTwoPairTarget
  let literal := `Poincare4D.ActualAllStrataLocalTwoPair.actual_all_strata_local_two_pair_literal
  let some ci := env.find? producer | throwError "Missing actual producer"
  unless ci.type == mkConst target do throwError "Changed exact frozen producer type"
  let some (.defnInfo ti) := env.find? target | throwError "Missing frozen full raw"
  let some li := env.find? literal | throwError "Missing complete literal"
  unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed complete literal"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"LITERAL {literal} {target}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[producer,literal]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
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
  let required : Array Name := #[
    `Poincare4D.ActualAllStrataLocalTwoPair.allStrataLocalTwoPairTarget_holds,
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
    `Poincare4D.ActualAllStrataLocalTwoPair.allCellCore2_maps]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["integralRelativeHomologyMap_bijective_of_absolute_and_subspace","integralEuclideanLocalZero_subsingleton","integralLocalHomology_subsingleton_of_finrank_lt","puncturedSpaceSphereHomotopyEquiv_inv_apply","onFace","cellSpace"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_ALL_ORIGINAL_INTERIOR_BOTTOM_TOP_LOCAL_PAIRS_EXACT_CORE_RELATIVE_H2_MAP_ISO_OFF_INDEX_TWO_TRIVIAL_INCLUDING_ZERO_ONE_EMPTY_MIXED_FAMILIES_TRUE_POSITIVE_DISK_AND_PHYSICAL_TIME_HOMOTOPIES_NEGATIVE_FACE_RETAINED"
  liftIO <| IO.println "MODULE_A_ONLY_NORMALIZED_CLOSED_DISK_READ_PRIMITIVE_CALIBRATION_NOT_YET_SUPPLIED_NO_R1_EXCISION_FULL_COLEVEL_BASIS_MATRIX_VANISHING_WHITNEY_DET_CASSON_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
