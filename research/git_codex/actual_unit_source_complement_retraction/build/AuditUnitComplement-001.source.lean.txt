import UnitComplementMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitSourceComplementRetractionGate
theorem actual_retraction : ActualUnitSourceComplementRetraction.unitSourceComplementRetractionTarget :=
  ActualUnitSourceComplementRetraction.actual_unit_source_complement_retraction
theorem actual_extension : ActualUnitSourceComplementRetraction.unitSourceComparisonExtensionTarget :=
  ActualUnitSourceComplementRetraction.actual_unit_source_comparison_extension
end Poincare4D.ActualUnitSourceComplementRetractionGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`UnitComplementTarget, `UnitComplementGeometry,
    `UnitComplementCore, `UnitComplementCompact, `UnitComplementExtension,
    `UnitComplementMain, `AuditUnitComplement]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitComplement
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
    `Poincare4D.ActualUnitSourceComplementRetraction.actual_unit_source_complement_retraction,
    `Poincare4D.ActualUnitSourceComplementRetraction.actual_unit_source_comparison_extension]
  let targets : Array Name := #[
    `Poincare4D.ActualUnitSourceComplementRetraction.unitSourceComplementRetractionTarget,
    `Poincare4D.ActualUnitSourceComplementRetraction.unitSourceComparisonExtensionTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed frozen raw"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers.push `Poincare4D.ActualUnitSourceComplementRetraction.actual_unit_source_unchanged_compact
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
    `Poincare4D.ActualUnitSourceComplementRetraction.unitSourceComplementRetractionTarget_holds,
    `Poincare4D.ActualUnitSourceComplementRetraction.unitSourceComparisonExtensionTarget_holds,
    `Poincare4D.ActualUnitSourceComplementRetraction.unitRetract,
    `Poincare4D.ActualUnitSourceComplementRetraction.continuous_physicalPoint,
    `Poincare4D.ActualUnitSourceComplementRetraction.continuous_insidePoint,
    `Poincare4D.ActualUnitSourceComplementRetraction.outside_rectangle_fixed,
    `Poincare4D.ActualUnitSourceComplementRetraction.physicalPoint_outside,
    `Poincare4D.ActualUnitSourceComplementRetraction.physicalPoint_fixed,
    `Poincare4D.ActualUnitSourceComplementRetraction.unchanged_compact,
    `Poincare4D.ActualLensSourceComplementRetraction.continuous_halfPoint,
    `Poincare4D.ActualLensSourceComplementRetraction.halfPoint_outside,
    `Poincare4D.ActualLensSourceComplementRetraction.halfPoint_fixed,
    `Poincare4D.ActualThreeSideFrameExtension.retractPoint_mem,
    `Poincare4D.ActualThreeSideFrameExtension.retract_fixed]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_UNIT_SOURCE_PARTIAL_CHART_RETRACTION_COMPACT_UNCHANGED_REGION_AND_COMPARISON_EXTENSION_NO_GLOBAL_INVERSE_ASSUMED_NO_ZERO_INTEGER"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
