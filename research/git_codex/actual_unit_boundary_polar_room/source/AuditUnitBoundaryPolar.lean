import UnitBoundaryPolarMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitBoundaryPolarRoomGate
theorem actual_operator_raw : Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarJetTarget :=
  Poincare4D.ActualUnitBoundaryPolarRoom.actual_unit_boundary_polar_jet
theorem actual_consequence_raw : Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarRoomTarget :=
  Poincare4D.ActualUnitBoundaryPolarRoom.actual_unit_boundary_polar_room
end Poincare4D.ActualUnitBoundaryPolarRoomGate
#print axioms Poincare4D.ActualUnitBoundaryPolarRoomGate.actual_operator_raw
#print axioms Poincare4D.ActualUnitBoundaryPolarRoomGate.actual_consequence_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitBoundaryPolarTarget,`PolarLinear,`PolarJetCore,
    `PolarLocalIFT,`PolarRoomCore,`UnitBoundaryPolarMain,`AuditUnitBoundaryPolar]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditUnitBoundaryPolar
    if owned.contains m then
      let axs ← collectAxioms name
      unless axs.all allowed.contains do throwError "Nonstandard axioms {name}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unsafe/unproved/partial/implemented owned declaration {name}"
      count := count+1
      if isPrivateName name then priv := priv+1
      if name.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {name} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualUnitBoundaryPolarRoom.actual_unit_boundary_polar_jet,
    `Poincare4D.ActualUnitBoundaryPolarRoom.actual_unit_boundary_polar_room]
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Unknown closure constant {name}"
      if ci.isUnsafe then throwError "Unsafe closure constant {name}"
      let values : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in values.push ci.type do
        for c in e.getUsedConstants do
          unless seen.contains c do stack := stack.push c
  let required : Array Name := #[
    `Poincare4D.ActualUnitBoundaryPolarRoom.polarParam,
    `Poincare4D.ActualUnitBoundaryPolarRoom.polarLinear,
    `Poincare4D.ActualUnitBoundaryPolarRoom.polarLinearInverse,
    `Poincare4D.ActualUnitBoundaryPolarRoom.polarCLE,
    `Poincare4D.ActualUnitBoundaryPolarRoom.polarLinear_left,
    `Poincare4D.ActualUnitBoundaryPolarRoom.polarLinear_right,
    `Poincare4D.ActualUnitBoundaryPolarRoom.polar_center,
    `Poincare4D.ActualUnitBoundaryPolarRoom.polar_smooth,
    `Poincare4D.ActualUnitBoundaryPolarRoom.polar_hasFDerivAt,
    `Poincare4D.ActualUnitBoundaryPolarRoom.polar_partial_room,
    `Poincare4D.ActualUnitBoundaryPolarRoom.baseline_norm,
    `Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarJetTarget_holds,
    `Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarRoomTarget_holds,
    `ContDiffAt.toOpenPartialHomeomorph,
    `OpenPartialHomeomorph.contDiffAt_symm,
    `PartialDiffeomorph.trans,
    `HasFDerivAt.cexp]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarJetTarget_holds,`Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarJetTarget),
    (`Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarRoomTarget_holds,`Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarRoomTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
