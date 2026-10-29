import OuterOnlyInvariantRoomMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOuterOnlySourceClipGate
open Poincare4D.ActualOuterOnlySourceClip
theorem gate_outer_clip : outerOnlyClipTarget := outerOnlyClipTarget_holds
theorem gate_invariant_room : outerOnlyInvariantRoomTarget := outerOnlyInvariantRoomTarget_holds
end Poincare4D.ActualOuterOnlySourceClipGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OuterOnlyClipTarget, `OuterOnlyRadialCore, `OuterOnlyInvariantRoomMain, `AuditOuterOnlySourceClip]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOuterOnlySourceClip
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
    `Poincare4D.ActualOuterOnlySourceClip.outerOnlyClipTarget_holds,
    `Poincare4D.ActualOuterOnlySourceClip.outerOnlyInvariantRoomTarget_holds]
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
    `Poincare4D.ActualOuterOnlySourceClip.outerOnlyClip,
    `Poincare4D.ActualOuterOnlySourceClip.outerOnlyHomotopy,
    `Poincare4D.ActualOuterOnlySourceClip.forwardCaller,
    `Poincare4D.ActualOuterOnlySourceClip.outer_clip_continuous,
    `Poincare4D.ActualOuterOnlySourceClip.outer_homotopy_continuous,
    `Poincare4D.ActualOuterOnlySourceClip.outer_homotopy_start,
    `Poincare4D.ActualOuterOnlySourceClip.outer_homotopy_finish,
    `Poincare4D.ActualOuterOnlySourceClip.outer_clip_fixed,
    `Poincare4D.ActualOuterOnlySourceClip.outer_clip_mem,
    `Poincare4D.ActualOuterOnlySourceClip.outer_homotopy_fixed,
    `Poincare4D.ActualOuterOnlySourceClip.outer_clip_along_homotopy,
    `Poincare4D.ActualOuterOnlySourceClip.composed_time_mem,
    `Poincare4D.ActualOuterOnlySourceClip.outer_homotopy_semigroup,
    `Poincare4D.ActualOuterOnlySourceClip.forward_caller_open,
    `Poincare4D.ActualOuterOnlySourceClip.forward_caller_subset,
    `Poincare4D.ActualOuterOnlySourceClip.disk_caller_in_forward,
    `Poincare4D.ActualOuterOnlySourceClip.forward_caller_invariant,
    `Poincare4D.ActualOuterOnlySourceClip.forward_caller_endpoint,
    `generalized_tube_lemma,
    `CompactIccSpace.isCompact_Icc,
    `isCompact_singleton,
    `IsOpen.mem_nhds,
    `Real.norm_eq_abs,
    `div_mul_cancel₀]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for n in #[
      `Poincare4D.ActualCanonicalResidualTubes.holeProjection,
      `Poincare4D.ActualCanonicalResidualTubes.radialRetraction,
      `Poincare4D.ActualCanonicalResidualTubes.radialRetractionV2] do
    if seen.contains n then throwError "Old residual-hole map leaked into outer-only proof: {n}"
    liftIO <| IO.println s!"EXCLUDES {n}"
  for (producer,raw) in #[
      (`Poincare4D.ActualOuterOnlySourceClip.outerOnlyClipTarget_holds,
        `Poincare4D.ActualOuterOnlySourceClip.outerOnlyClipTarget),
      (`Poincare4D.ActualOuterOnlySourceClip.outerOnlyInvariantRoomTarget_holds,
        `Poincare4D.ActualOuterOnlySourceClip.outerOnlyInvariantRoomTarget)] do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
