import UnitSourcePolarMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitSourcePolarCoordinatesGate
theorem actual_source : ActualUnitSourcePolarCoordinates.unitSourcePolarTarget :=
  ActualUnitSourcePolarCoordinates.actual_unit_source_polar
theorem actual_scaled : ActualUnitSourcePolarCoordinates.unitSourceScaledFitTarget :=
  ActualUnitSourcePolarCoordinates.actual_unit_source_scaled_fit
theorem actual_uniform : ActualUnitSourcePolarCoordinates.unitSourceUniformFitTarget :=
  ActualUnitSourcePolarCoordinates.actual_unit_source_uniform_fit
end Poincare4D.ActualUnitSourcePolarCoordinatesGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`UnitSourcePolarTarget, `UnitSourcePolarJet,
    `UnitSourcePolarInverse, `UnitSourcePolarFit, `UnitSourcePolarUniformTarget,
    `UnitSourcePolarUniform, `UnitSourcePolarMain, `AuditUnitSourcePolar]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitSourcePolar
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
    `Poincare4D.ActualUnitSourcePolarCoordinates.actual_unit_source_polar,
    `Poincare4D.ActualUnitSourcePolarCoordinates.actual_unit_source_scaled_fit,
    `Poincare4D.ActualUnitSourcePolarCoordinates.actual_unit_source_uniform_fit]
  let targets : Array Name := #[
    `Poincare4D.ActualUnitSourcePolarCoordinates.unitSourcePolarTarget,
    `Poincare4D.ActualUnitSourcePolarCoordinates.unitSourceScaledFitTarget,
    `Poincare4D.ActualUnitSourcePolarCoordinates.unitSourceUniformFitTarget]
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
    `Poincare4D.ActualUnitSourcePolarCoordinates.source_polar_partial,
    `Poincare4D.ActualUnitSourcePolarCoordinates.source_polar_derivative,
    `Poincare4D.ActualUnitSourcePolarCoordinates.source_polar_norm,
    `Poincare4D.ActualUnitSourcePolarCoordinates.sourceCLE,
    `Poincare4D.ActualUnitSourcePolarCoordinates.sourceLinear_left,
    `Poincare4D.ActualUnitSourcePolarCoordinates.sourceLinear_right,
    `Poincare4D.ActualUnitSourcePolarCoordinates.source_scaled_fit,
    `Poincare4D.ActualUnitSourcePolarCoordinates.source_uniform_fit,
    `Poincare4D.ActualUnitSourcePolarCoordinates.source_scale_injective,
    `Poincare4D.ActualUnitSourcePolarCoordinates.source_scale_identity]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_UNIT_SOURCE_POLAR_INVERSE_WHOLE_SCALED_RECTANGLE_UNIFORM_COMMON_BOUND_DISK_SIDE_EXACT_NO_CAP_REPAIR_NO_ZERO_INTEGER"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
