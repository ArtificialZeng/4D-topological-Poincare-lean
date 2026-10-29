import FootSourceTimeJetConsumer
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualZeroFixedSourceTimeJetGate
open Poincare4D.ActualZeroFixedSourceTimeJet
theorem gate_source_time : sourceTimeZeroJetTarget := sourceTimeZeroJetTarget_holds
end Poincare4D.ActualZeroFixedSourceTimeJetGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SourceTimeJetTarget, `OpenTimeZeroJetCore, `SourceTimeJetMain, `FootSourceTimeJetConsumer, `AuditSourceTimeJet]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSourceTimeJet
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
  let mut stack : Array Name := #[
    `Poincare4D.ActualZeroFixedSourceTimeJet.sourceTimeZeroJetTarget_holds,
    `Poincare4D.ActualZeroFixedSourceTimeJet.foot_source_time_zero_invertible,
    `Poincare4D.ActualZeroFixedSourceTimeJet.foot_source_time_horizontal]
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
    `Poincare4D.ActualZeroFixedSourceTimeJet.open_time_zero_time_hasFDeriv,
    `Poincare4D.ActualZeroFixedSourceTimeJet.open_time_slice_derivative_eq,
    `Poincare4D.ActualZeroFixedSourceTimeJet.open_time_joint_zero_fderiv,
    `Poincare4D.ActualZeroFixedSourceTimeJet.sourceTimeSubstitution,
    `Poincare4D.ActualZeroFixedSourceTimeJet.source_time_joint_smooth,
    `Poincare4D.ActualZeroFixedSourceTimeJet.source_time_zero,
    `Poincare4D.ActualZeroFixedSourceTimeJet.source_time_complete_zero_jet,
    `Poincare4D.ActualZeroFixedSourceTimeJet.SourceTimeZeroJet.derivative_invertible,
    `Poincare4D.ActualZeroFixedSourceTimeJet.SourceTimeZeroJet.horizontal,
    `Poincare4D.ActualZeroFixedSourceTimeJet.foot_source_time_zero_jet,
    `Poincare4D.ActualFootProductIsotopy.FootProductIsotopy.time_open,
    `Poincare4D.ActualFootProductIsotopy.FootProductIsotopy.base_open,
    `Poincare4D.ActualFootProductIsotopy.FootProductIsotopy.radius_pos,
    `Poincare4D.ActualFootProductIsotopy.FootProductIsotopy.joint_smooth,
    `Poincare4D.ActualFootProductIsotopy.FootProductIsotopy.zero,
    `Poincare4D.ActualFootProductIsotopy.FootProductIsotopy.invertible,
    `Poincare4D.ActualFootProductIsotopy.FootProductIsotopy.horizontal,
    `Poincare4D.ActualFootProductIsotopy.kIsotopy,
    `IsOpen.mem_nhds,
    `HasFDerivAt.congr_of_eventuallyEq,
    `HasFDerivAt.unique,
    `HasFDerivAt.comp]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for n in #[
      `Poincare4D.ActualUniformZeroFamilyRoom.zero_family_joint_zero_fderiv,
      `Poincare4D.ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds] do
    if seen.contains n then throwError "Univ-time theorem leaked into open-time proof: {n}"
    liftIO <| IO.println s!"EXCLUDES {n}"
  let producer := `Poincare4D.ActualZeroFixedSourceTimeJet.sourceTimeZeroJetTarget_holds
  let raw := `Poincare4D.ActualZeroFixedSourceTimeJet.sourceTimeZeroJetTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
