import OriginalProtectedAmbientConsumer
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalProtectedAmbientCollarGate
theorem actual_fromReady : ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarFromReadyTarget :=
  ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarFromReadyTarget_holds
theorem actual_pair : ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPairTarget :=
  ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPairTarget_holds
theorem actual_forget : ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarForgetTarget :=
  ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarForgetTarget_holds
theorem actual_pair_forget : ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPairForgetTarget :=
  ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPairForgetTarget_holds
end Poincare4D.ActualOriginalProtectedAmbientCollarGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalProtectedAmbientTarget, `OriginalProtectedAmbientCore,
    `OriginalProtectedAmbientMain, `OriginalProtectedAmbientConsumer, `AuditOriginalProtectedAmbient]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalProtectedAmbient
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
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarFromReadyTarget_holds,
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPairTarget_holds,
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarForgetTarget_holds,
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPairForgetTarget_holds]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarFromReadyTarget,
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPairTarget,
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarForgetTarget,
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPairForgetTarget]
  for i in [:producers.size] do
    let n := producers[i]!
    let some ci := env.find? n | throwError "Missing producer {n}"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed exact frozen raw type {n}"
    liftIO <| IO.println s!"SUPPLIED {n} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers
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
    `Poincare4D.ActualOriginalProtectedAmbientCollar.normalizedRealizedWithProtectedAmbientCollar_of_protected,
    `Poincare4D.ActualOriginalProtectedAmbientCollar.normalizedRealizedWithProtectedAmbientCollar_forget,
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarFromReady_of_protected,
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPair_of_protected,
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarForget,
    `Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPairForget,
    `Poincare4D.ActualSameGProtectedAmbientCollar.protectedAmbientCollarTarget_holds,
    `Poincare4D.ActualOriginalAnnularMarkedCollar.originalAnnularMarkedCollarPairTarget_holds,
    `Poincare4D.ActualSameGAnnularJetRoom.sameGAnnularJetRoomTarget_holds,
    `PartialDiffeomorph.exists_diffeomorph_family_extension]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
