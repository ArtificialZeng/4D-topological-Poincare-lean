import OriginalRoundMarkerConsumer
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalRoundMarkerPullbackGate
theorem actual_fromReady : ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackFromReadyTarget :=
  ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackFromReadyTarget_holds
theorem actual_pair : ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairTarget :=
  ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairTarget_holds
theorem actual_forget : ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackForgetTarget :=
  ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackForgetTarget_holds
theorem actual_pair_forget : ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairForgetTarget :=
  ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairForgetTarget_holds
end Poincare4D.ActualOriginalRoundMarkerPullbackGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalRoundMarkerTarget, `OriginalRoundMarkerCore,
    `OriginalRoundMarkerMain, `OriginalRoundMarkerConsumer, `AuditOriginalRoundMarker]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalRoundMarker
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
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackFromReadyTarget_holds,
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairTarget_holds,
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackForgetTarget_holds,
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairForgetTarget_holds]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackFromReadyTarget,
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairTarget,
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackForgetTarget,
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairForgetTarget]
  for i in [:producers.size] do
    let n := producers[i]!
    let some ci := env.find? n | throwError "Missing producer {n}"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed exact frozen raw type {n}"
    liftIO <| IO.println s!"SUPPLIED {n} {targets[i]!}"
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalRoundMarkerPullback.original_round_marker_ready_literal,
    `Poincare4D.ActualOriginalRoundMarkerPullback.original_round_marker_pair_literal]
  for i in [:literals.size] do
    let some ci := env.find? literals[i]! | throwError "Missing literal consumer"
    let some ti := env.find? targets[i]! | throwError "Missing frozen target"
    let .defnInfo td := ti | throwError "Raw target is not a definition"
    unless (← liftTermElabM <| Meta.isDefEq ci.type td.value) do
      throwError "Literal consumer changed exact expanded raw type"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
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
    `Poincare4D.ActualOriginalRoundMarkerPullback.normalizedRealizedWithRoundMarkerPullback_of_marker,
    `Poincare4D.ActualOriginalRoundMarkerPullback.normalizedRealizedWithRoundMarkerPullback_forget,
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackFromReady_of_marker,
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPair_of_marker,
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackForget,
    `Poincare4D.ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairForget,
    `Poincare4D.ActualOriginalProtectedRoundMarkedWholeCut.originalProtectedRoundMarkedWholeCutPairTarget_holds,
    `Poincare4D.ActualRoundMarkerPullback.roundMarkerPullbackTarget_holds,
    `Poincare4D.ActualRoundMarkerPullback.actual_parameter_inverse_base,
    `Poincare4D.ActualRoundMarkerPullback.actual_parameter_inverse_normal,
    `Poincare4D.ActualRoundMarkerPullback.actual_pointwise_physical,
    `Poincare4D.ActualRoundMarkerPullback.actual_unit_pullback,
    `Poincare4D.ActualRoundMarkerPullback.actual_source_marker_base,
    `Poincare4D.ActualRoundMarkerPullback.actual_source_marker_normal,
    `Poincare4D.ActualSameGNormalInverseComparison.actual_radial_reading,
    `Poincare4D.ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutTarget_holds]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
