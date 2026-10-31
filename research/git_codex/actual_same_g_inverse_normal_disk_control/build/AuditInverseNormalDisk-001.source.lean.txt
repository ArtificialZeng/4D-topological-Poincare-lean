import InverseNormalDiskMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualInverseNormalDiskGate
open ActualSameGInverseNormalDiskControl
theorem actual_inverse_disk : inverseNormalDiskControlTarget := inverseNormalDiskControlTarget_holds
end Poincare4D.ActualInverseNormalDiskGate
#print axioms Poincare4D.ActualInverseNormalDiskGate.actual_inverse_disk

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`InverseNormalDiskTarget, `InverseNormalDiskCore, `InverseNormalDiskMain, `AuditInverseNormalDisk]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditInverseNormalDisk
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale NativeInterior alias imported"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualSameGInverseNormalDiskControl.inverseNormalDiskControlTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualSameGInverseNormalDiskControl.actual_inverse_continuous,
    `Poincare4D.ActualSameGInverseNormalDiskControl.actual_inverse_joint,
    `Poincare4D.ActualSameGInverseNormalDiskControl.actual_normal_left_inverse,
    `Poincare4D.ActualSameGInverseNormalDiskControl.actual_normal_right_inverse,
    `Poincare4D.ActualSameGInverseNormalDiskControl.actual_inverse_uniform_bound,
    `Poincare4D.ActualSameGInverseNormalDiskControl.actual_inverse_disk_control,
    `Poincare4D.ActualSameGNormalDiskRounding.circle_normal_continuous,
    `Poincare4D.ActualSameGNormalDiskRounding.circle_normal_invertible,
    `Poincare4D.ActualContinuousNormalDiskRounding.continuous_inverse_family,
    `ContinuousLinearMap.inverse_equiv,
    `ContinuousLinearMap.le_opNorm,
    `Bornology.IsBounded.exists_pos_norm_le]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let p := `Poincare4D.ActualSameGInverseNormalDiskControl.inverseNormalDiskControlTarget_holds
  let t := `Poincare4D.ActualSameGInverseNormalDiskControl.inverseNormalDiskControlTarget
  let some ci := env.find? p | throwError "Missing actual producer"
  unless ci.type == mkConst t do throwError "Changed exact frozen raw type"
  liftIO <| IO.println s!"SUPPLIED {p} {t}"

  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
