import CompactChartTopMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCompactChartTopExtensionGate
theorem actual_raw : ActualCompactChartTopExtension.compactChartTopExtensionTarget :=
  ActualCompactChartTopExtension.compactChartTopExtensionTarget_holds
end Poincare4D.ActualCompactChartTopExtensionGate
#print axioms Poincare4D.ActualCompactChartTopExtensionGate.actual_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CompactChartTopTarget, `CompactChartTopCore,
    `CompactChartTopMain, `AuditCompactChartTop]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditCompactChartTop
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
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualCompactChartTopExtension.inverse_fixed_outside,
    `Poincare4D.ActualCompactChartTopExtension.sourceFamily,
    `Poincare4D.ActualCompactChartTopExtension.sourceFamily_joint_forward,
    `Poincare4D.ActualCompactChartTopExtension.sourceFamily_joint_inverse,
    `Poincare4D.ActualCompactChartTopExtension.sourceFamily_identity,
    `Poincare4D.ActualCompactChartTopExtension.source_compact,
    `Poincare4D.ActualCompactChartTopExtension.source_image,
    `DifferentialGeometry.Topology.exists_homeomorph_extension_family_of_isOpenEmbedding,
    `Poincare4D.ActualCompactChartAmbientExtension.coordinate_preserves_carrier,
    `Homeomorph.subtype,
    `OpenPartialHomeomorph.extendById]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  if seen.contains `PartialDiffeomorph.exists_diffeomorph_family_extension then
    throwError "TOP-only producer improperly depends on hardcoded infinity smooth family theorem"
  liftIO <| IO.println "PURE_TOP_NO_SMOOTH_FAMILY_SUPPLIER"
  let some ci := env.find?
      `Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget_holds
    | throwError "Missing producer"
  unless ci.type == mkConst
      `Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget do
    throwError "Changed exact frozen raw type"
  liftIO <| IO.println "SUPPLIED Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget_holds Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
