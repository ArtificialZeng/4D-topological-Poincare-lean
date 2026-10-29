import ZeroFamilyRoomCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUniformZeroFamilyRoomGate
open Poincare4D.ActualUniformZeroFamilyRoom
theorem gate_uniform_zero : uniformZeroFamilyRoomTarget := uniformZeroFamilyRoomTarget_holds
end Poincare4D.ActualUniformZeroFamilyRoomGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ZeroFamilyRoomTarget, `ZeroFamilyJetCore, `ZeroFamilyRoomCore, `AuditZeroFamilyRoom]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditZeroFamilyRoom
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count+1
      if isPrivateName n then privateCount := privateCount+1
      if n.isInternalDetail then generated := generated+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe in transitive closure: {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualUniformZeroFamilyRoom.zero_family_joint_zero_fderiv,
    `Poincare4D.ActualUniformZeroFamilyRoom.zero_family_slice_derivative_eq,
    `Poincare4D.ActualUniformZeroFamilyRoom.zero_family_slice_derivative_continuous,
    `Poincare4D.ActualUniformZeroFamilyRoom.zero_family_augmented_smooth,
    `Poincare4D.ActualUniformZeroFamilyRoom.zero_family_augmented_zero_hasFDeriv,
    `Poincare4D.ActualUniformZeroFamilyRoom.zeroFamilySliceDerivative,
    `Poincare4D.ActualUniformZeroFamilyRoom.augmentedZeroFamily,
    `Poincare4D.ActualNativeNormalLinearization.smooth_local_homeomorph,
    `Poincare4D.ActualEmbeddedNormalNeighborhood.compact_injection_room,
    `Poincare4D.ActualEmbeddedNormalNeighborhood.open_embedding_of_local_homeomorph_on,
    `generalized_tube_lemma,
    `ContDiffAt.toOpenPartialHomeomorph,
    `ContinuousLinearMap.isOpen_setOfPred_isInvertible]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for n in #[
      `Poincare4D.ActualNativeNormalLinearization.uniformNativeLinearizationTarget_holds,
      `Poincare4D.ActualNativeNormalLinearization.nativeInterpolation,
      `Poincare4D.ActualNativeNormalLinearization.nativeSliceDerivative] do
    if seen.contains n then throwError "Special interpolation leaked into generic proof: {n}"
    liftIO <| IO.println s!"EXCLUDES {n}"
  let producer := `Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds
  let raw := `Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
