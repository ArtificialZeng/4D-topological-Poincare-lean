import UnitUniformMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitUniformIntegerInsertionGate
theorem actual_physical : ActualUnitUniformIntegerInsertion.unitUniformPhysicalTarget :=
  ActualUnitUniformIntegerInsertion.actual_unit_uniform_physical
theorem actual_global : ActualUnitUniformIntegerInsertion.unitUniformInsertionTarget :=
  ActualUnitUniformIntegerInsertion.actual_unit_uniform_insertion
end Poincare4D.ActualUnitUniformIntegerInsertionGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`UnitUniformTarget, `UnitUniformFitCore,
    `UnitUniformGlobalCore, `UnitUniformMain, `AuditUnitUniform]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitUniform
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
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
    `Poincare4D.ActualUnitUniformIntegerInsertion.actual_unit_uniform_physical,
    `Poincare4D.ActualUnitUniformIntegerInsertion.actual_unit_uniform_insertion]
  let targets : Array Name := #[
    `Poincare4D.ActualUnitUniformIntegerInsertion.unitUniformPhysicalTarget,
    `Poincare4D.ActualUnitUniformIntegerInsertion.unitUniformInsertionTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed frozen raw"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualUnitUniformIntegerInsertion.unitUniformPhysicalTarget_holds,
    `Poincare4D.ActualUnitUniformIntegerInsertion.unitUniformInsertion_of_physical,
    `Poincare4D.ActualIntegerUniformFitting.uniformCompactFittingTarget_holds,
    `Poincare4D.ActualIntegerUniformFitting.all_integer_value_bound,
    `Poincare4D.ActualIntegerUniformFitting.multiPatch_mem_compactModelValues,
    `Poincare4D.ActualUnitPolarTwistPatch.physical_patch_rank,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_prescribed_normal,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_patch_embedding,
    `Poincare4D.ActualUnitSourcePolarCoordinates.actual_unit_source_polar,
    `Poincare4D.ActualUnitSourcePolarCoordinates.actual_unit_source_uniform_fit,
    `Poincare4D.ActualUnitCapIntegerInsertion.actual_extension_domain,
    `Poincare4D.ActualUnitCapIntegerInsertion.paste_smooth,
    `Poincare4D.ActualUnitCapIntegerInsertion.paste_disk_rank,
    `Poincare4D.ActualUnitCapIntegerInsertion.paste_attaching_circle,
    `Poincare4D.ActualUnitCapIntegerInsertion.paste_entire_rectangle]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_UNIT_GLOBAL_CAP_FAMILY_SAME_E_SOURCE_D_BOUND_EPSILON_BEFORE_ALL_INTEGER_FREQUENCIES_NO_ZERO_OR_ORIENTATION_SUCCESS_INPUT"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
