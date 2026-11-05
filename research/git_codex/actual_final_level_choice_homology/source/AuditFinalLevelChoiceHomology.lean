import FinalLevelChoiceHomologyMain
import Lean

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualFinalLevelChoiceHomology

theorem checked_generic_raw : finalLevelChoiceHomologyTarget := actual_final_level_choice_homology

theorem checked_normalized_raw : normalizedLevelChoiceHomologyTarget := actual_normalized_level_choice_homology

end Poincare4D.ActualFinalLevelChoiceHomology

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`FinalLevelChoiceHomologyTarget,`FinalLevelChoiceHomologyCore,
    `FinalLevelChoiceHomologyMain,`AuditFinalLevelChoiceHomology]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditFinalLevelChoiceHomology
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
  let producers : Array Name := #[`Poincare4D.ActualFinalLevelChoiceHomology.actual_final_level_choice_homology,
    `Poincare4D.ActualFinalLevelChoiceHomology.actual_normalized_level_choice_homology]
  let targets : Array Name := #[`Poincare4D.ActualFinalLevelChoiceHomology.finalLevelChoiceHomologyTarget,
    `Poincare4D.ActualFinalLevelChoiceHomology.normalizedLevelChoiceHomologyTarget]
  let literals : Array Name := #[`Poincare4D.ActualFinalLevelChoiceHomology.actual_final_level_choice_homology_literal,
    `Poincare4D.ActualFinalLevelChoiceHomology.actual_normalized_level_choice_homology_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual final regularity producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen final regularity producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen final regularity raw"
    let some li := env.find? literals[i]! | throwError "Missing complete final regularity literal"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed complete final regularity literal"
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
    `Poincare4D.ActualFinalLevelChoiceHomology.finalLevelChoiceProperty,
    `Poincare4D.ActualFinalLevelChoiceHomology.actualFinalLevelChoice,
    `Poincare4D.ActualFinalLevelChoiceHomology.actualFinalLevelChoice_continuous,
    `Poincare4D.ActualFinalLevelChoiceHomology.actualFinalLevelChoice_inverse_continuous,
    `Poincare4D.ActualFinalLevelChoiceHomology.actualFinalLevelChoice_one,
    `Poincare4D.ActualFinalLevelChoiceHomology.finalLevelChoiceHomologyTarget_holds,
    `Poincare4D.ActualFinalLevelChoiceHomology.normalizedLevelChoiceHomologyTarget_holds,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice_zero_iff,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice_continuous,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice_inverse_continuous,
    `Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice_one,
    `Poincare4D.ActualJointGlobalRegularFamily.normalizedFamily_one,
    `DifferentialGeometry.Topology.integralSingularHomologyMap_homotopic,
    `DifferentialGeometry.Topology.integralSingularHomologyMap_id,
    `DifferentialGeometry.Topology.integralSingularHomologyMap_comp]
  for n in required do
    unless seen.contains n do throwError "Missing actual final-level choice/homology supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "INTRINSIC_SAME_S_T_H_LITERAL_FINAL_LEVEL_ACTUAL_CHOICE_FORWARD_INVERSE_JOINT_CONTINUITY_TWO_HOMOTOPIES_ALL_DEGREES_SAME_READ_SOURCE"
  liftIO <| IO.println "GENERIC_AND_ORIGINAL_NORMALIZED_TOPOLOGICAL_HOMOTOPY_HOMOLOGY_ONLY_NO_SMOOTH_CHOICE_THOM_ORIENTATION_DEGREE_UNIT_WHITNEY_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
