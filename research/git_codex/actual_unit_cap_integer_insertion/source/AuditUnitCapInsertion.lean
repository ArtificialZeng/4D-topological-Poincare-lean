import UnitCapInsertionMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapIntegerInsertionGate
theorem actual_paste : ActualUnitCapIntegerInsertion.unitCapIntegerInsertionTarget :=
  ActualUnitCapIntegerInsertion.unitCapIntegerInsertionTarget_holds
end Poincare4D.ActualUnitCapIntegerInsertionGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`UnitCapInsertionTarget,`UnitCapSourceCore,`UnitCapDomainCore,
    `UnitCapPasteCore,`UnitCapRankCore,`UnitCapInsertionCore,`UnitCapInsertionMain,`AuditUnitCapInsertion]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitCapInsertion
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
    `Poincare4D.ActualUnitCapIntegerInsertion.unitCapIntegerInsertionTarget_holds]
  let targets : Array Name := #[
    `Poincare4D.ActualUnitCapIntegerInsertion.unitCapIntegerInsertionTarget]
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
    `Poincare4D.ActualUnitCapIntegerInsertion.unitCapIntegerInsertion_of_physical,
    `Poincare4D.ActualUnitCapIntegerInsertion.scaledSourceChart,
    `Poincare4D.ActualUnitCapIntegerInsertion.scaled_chart_formula,
    `Poincare4D.ActualUnitCapIntegerInsertion.unscale_scale,
    `Poincare4D.ActualUnitCapIntegerInsertion.scale_unscale,
    `Poincare4D.ActualUnitCapIntegerInsertion.actual_negative_strip,
    `Poincare4D.ActualUnitCapIntegerInsertion.actual_extension_domain,
    `Poincare4D.ActualUnitCapIntegerInsertion.pastedCap,
    `Poincare4D.ActualUnitCapIntegerInsertion.paste_smooth,
    `Poincare4D.ActualUnitCapIntegerInsertion.paste_disk_rank,
    `Poincare4D.ActualUnitCapIntegerInsertion.paste_attaching_circle,
    `Poincare4D.ActualUnitCapIntegerInsertion.paste_entire_rectangle,
    `Poincare4D.ActualUnitCapIntegerInsertion.paste_outside_germ,
    `Poincare4D.ActualUnitCapIntegerInsertion.footprint_compact_actual,
    `Poincare4D.ActualUnitCapIntegerInsertion.paste_plateau_germ,
    `Poincare4D.ActualUnitCapIntegerInsertion.paste_changed_in_U,
    `Poincare4D.ActualUnitSourcePolarCoordinates.actual_unit_source_polar,
    `Poincare4D.ActualUnitSourcePolarCoordinates.actual_unit_source_uniform_fit,
    `Poincare4D.ActualUnitSourcePolarCoordinates.source_polar_partial,
    `Poincare4D.ActualUnitSourcePolarCoordinates.source_uniform_fit,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_unit_polar_twist_patch,
    `Poincare4D.ActualUnitPolarTwistPatch.UnitPolarTwistData.patch_rank,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_prescribed_normal,
    `Poincare4D.ActualUnitPolarTwistPatch.physical_patch_derivative,
    `Poincare4D.ActualUnitPolarTwistPatch.scaled_e1_not_tangent,
    `Poincare4D.ActualIntegerGlobalInsertion.multi_cut_smooth,
    `Poincare4D.ActualIntegerGlobalInsertion.multi_cut_plateau,
    `Poincare4D.ActualIntegerGlobalInsertion.multi_cut_off_support,
    `Poincare4D.ActualIntegerGlobalInsertion.multi_cut_bottom,
    `Poincare4D.ActualIntegerGlobalInsertion.multi_interpolate_continuous,
    `IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv,
    `generalized_tube_lemma]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_GLOBAL_UNIT_CAP_SMOOTH_PASTE_DISK_IMMERSION_FULL_CIRCLE_COMPACT_GERMS_SAME_U_NO_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
