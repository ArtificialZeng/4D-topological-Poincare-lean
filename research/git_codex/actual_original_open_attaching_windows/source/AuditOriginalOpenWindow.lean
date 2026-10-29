import OriginalOpenWindowForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenWindowsGate
open Poincare4D.ActualOriginalOpenWindows
theorem gate_actual_original_inputs : originalOpenWindowPairTarget := originalOpenWindowPairTarget_holds
example : attachingWindowRecognitionTarget := attachingWindowRecognitionTarget_holds
example : finiteAttachingWindowsTarget := finiteAttachingWindowsTarget_holds
example : originalOpenWindowFromReadyTarget := originalOpenWindowFromReadyTarget_holds
example := originalOpenWindowCapReady_forget
example := originalOpenWindowCapPair_forget
end Poincare4D.ActualOriginalOpenWindowsGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OpenAttachingWindowTarget, `FiniteAttachingWindowTarget, `OriginalOpenWindowTarget, `WindowParameterCore, `WindowCoordinateCore, `WindowHomeomorphCore, `WindowClosureCore, `AttachingWindowRecognitionCore, `FiniteAttachingWindowCore, `OriginalOpenWindowCore, `OriginalOpenWindowMain, `OriginalOpenWindowForget, `AuditOriginalOpenWindow]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalOpenWindow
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalOpenWindows.originalOpenWindowPairTarget_holds]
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
    `Poincare4D.ActualOriginalFiniteCollars.originalFiniteCollarPairTarget_holds,
    `Poincare4D.ActualOriginalOpenWindows.strictToClosed_embedding,
    `Poincare4D.ActualOriginalOpenWindows.closedParameterValues_embedding,
    `Poincare4D.ActualOriginalOpenWindows.strictToClosed_range,
    `Poincare4D.ActualOriginalOpenWindows.strictClosedParameters_values,
    `Poincare4D.ActualOriginalOpenWindows.closure_strictClosedParameters,
    `Poincare4D.ActualOriginalOpenWindows.closed_window_map_source,
    `Poincare4D.ActualOriginalOpenWindows.closed_window_normalized,
    `Poincare4D.ActualOriginalOpenWindows.closed_window_map_mem,
    `Poincare4D.ActualOriginalOpenWindows.window_tangent_pos,
    `Poincare4D.ActualOriginalOpenWindows.closedWindowParameter,
    `Poincare4D.ActualOriginalOpenWindows.closedWindowParameter_right,
    `Poincare4D.ActualOriginalOpenWindows.actual_closed_window_range,
    `Poincare4D.ActualOriginalOpenWindows.open_window_subset_closed,
    `Poincare4D.ActualOriginalOpenWindows.openWindowParameter,
    `Poincare4D.ActualOriginalOpenWindows.strict_window_map_mem,
    `Poincare4D.ActualOriginalOpenWindows.openWindowParameter_right,
    `Poincare4D.ActualOriginalOpenWindows.actual_strict_window_range,
    `Poincare4D.ActualOriginalOpenWindows.normalized_window_continuous,
    `Poincare4D.ActualOriginalOpenWindows.actual_window_ambient_open,
    `Poincare4D.ActualOriginalOpenWindows.strict_window_embedding,
    `Poincare4D.ActualOriginalOpenWindows.openWindowParameter_left,
    `Poincare4D.ActualOriginalOpenWindows.actualWindowHomeomorph,
    `Poincare4D.ActualOriginalOpenWindows.actual_strict_window_open_embedding,
    `Poincare4D.ActualOriginalOpenWindows.original_core_inside_window,
    `Poincare4D.ActualOriginalOpenWindows.strict_window_range_image,
    `Poincare4D.ActualOriginalOpenWindows.actual_window_closure,
    `Poincare4D.ActualOriginalOpenWindows.actual_closed_window_compact,
    `Poincare4D.ActualOriginalOpenWindows.attachingWindowRecognitionTarget_holds,
    `Poincare4D.ActualOriginalOpenWindows.finiteAttachingWindowsTarget_holds,
    `Poincare4D.ActualOriginalOpenWindows.originalOpenWindowFromReadyTarget_holds,
    `Topology.IsEmbedding.closure_eq_preimage_closure_image,
    `Topology.IsClosedEmbedding.closure_image_eq,
    `ContinuousOn.isOpen_inter_preimage,
    `Topology.IsEmbedding.continuous_iff,
    `Poincare4D.ActualOriginalAttachingCollar.TwoSidedAttachingCollar.circle_recovery,
    `Poincare4D.ActualOriginalAttachingCollar.TwoSidedAttachingCollar.radial_recovery,
    `Poincare4D.ActualOriginalAttachingCollar.TwoSidedAttachingCollar.normal_recovery,
    `Poincare4D.ActualOriginalFiniteCollars.SeparatedOriginalCollars.images_disjoint,
    `Poincare4D.ActualOriginalFiniteCollars.SeparatedOriginalCollars.compact_support,
    `Poincare4D.ActualOriginalFiniteCollars.ControlledCollarShrink.image_in]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalOpenWindows.attachingWindowRecognitionTarget_holds,
        `Poincare4D.ActualOriginalOpenWindows.attachingWindowRecognitionTarget),
      (`Poincare4D.ActualOriginalOpenWindows.finiteAttachingWindowsTarget_holds,
        `Poincare4D.ActualOriginalOpenWindows.finiteAttachingWindowsTarget),
      (`Poincare4D.ActualOriginalOpenWindows.originalOpenWindowFromReadyTarget_holds,
        `Poincare4D.ActualOriginalOpenWindows.originalOpenWindowFromReadyTarget),
      (`Poincare4D.ActualOriginalOpenWindows.originalOpenWindowPairTarget_holds,
        `Poincare4D.ActualOriginalOpenWindows.originalOpenWindowPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
