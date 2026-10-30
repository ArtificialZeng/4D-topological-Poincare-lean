import SameGNormalDiskMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGNormalDiskGate
open ActualSameGNormalDiskRounding
theorem actual_same_overlap : sameGNormalDiskRoundingTarget := sameGNormalDiskRoundingTarget_holds
end Poincare4D.ActualSameGNormalDiskGate
#print axioms Poincare4D.ActualSameGNormalDiskGate.actual_same_overlap

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SameGNormalDiskTarget, `SameGNormalDiskCore, `SameGNormalDiskMain, `AuditSameGNormalDisk]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSameGNormalDisk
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
  let mut stack : Array Name := #[`Poincare4D.ActualSameGNormalDiskRounding.sameGNormalDiskRoundingTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualSameGNormalDiskRounding.sameGNormalDiskRounding_of_rounding,
    `Poincare4D.ActualSameGNormalDiskRounding.circle_normal_continuous,
    `Poincare4D.ActualSameGNormalDiskRounding.circle_normal_invertible,
    `Poincare4D.ActualSameGNormalDiskRounding.closed_circle_tube_embedding,
    `Poincare4D.ActualSameGNormalDiskRounding.closed_circle_tube_in_U,
    `Poincare4D.ActualSameGNormalDiskRounding.circleNormalBlock,
    `Poincare4D.ActualSameGAnnularJetRoom.actual_xi_smooth,
    `Poincare4D.ActualSameGAnnularJetRoom.actual_xi_native_invertible,
    `Poincare4D.ActualSameGAnnularJetRoom.actual_circle_in_base,
    `Poincare4D.ActualAnnularNormalJetIsotopy.normal_invertible,
    `Poincare4D.ActualContinuousNormalDiskRounding.continuousNormalDiskRoundingTarget_holds,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.image_in,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.open_embedding,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.zero]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let p := `Poincare4D.ActualSameGNormalDiskRounding.sameGNormalDiskRoundingTarget_holds
  let t := `Poincare4D.ActualSameGNormalDiskRounding.sameGNormalDiskRoundingTarget
  let some ci := env.find? p | throwError "Missing actual producer"
  unless ci.type == mkConst t do throwError "Changed exact frozen raw type"
  liftIO <| IO.println s!"SUPPLIED {p} {t}"

  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
