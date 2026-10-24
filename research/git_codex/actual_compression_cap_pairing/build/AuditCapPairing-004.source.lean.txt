import CapPairingCompletionCharts
import CapPairingIncidence
import Lean
set_option autoImplicit false
namespace Poincare4D.ActualCompressionCapPairing
example : actualCapPairingTarget := exact_consumer
#print axioms actualCapPairingTarget_holds
#print axioms exact_consumer
#print axioms capIncidenceHomeomorph
#print axioms capIncidenceHomeomorph_parameters
#print axioms original_cap_incidence_pairing
end Poincare4D.ActualCompressionCapPairing

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`CapPairingCompletionCharts, `CapPairingTarget, `CapPairingRaw, `CapPairingCore, `CapPairingIncidence, `AuditCapPairing]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut stack : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditCapPairing
    if owned.contains m then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      stack := stack.push n
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"OWNED\t{m}\t{n}"
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | none => throwError "Unknown proof dependency: {n}"
      | some ci =>
        if ci.isUnsafe then throwError "Unsafe dependency: {n}"
        if ci.isAxiom then
          unless allowed.contains n do throwError "Nonstandard transitive axiom: {n}"
          axs := axs.insert n
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
        for e in vals.push ci.type do
          for dep in e.getUsedConstants do
            unless seen.contains dep do stack := stack.push dep
  for required in #[`Poincare4D.ActualIncomingJointCollar.actualRoundedCompressionSphereTarget_holds,
      `Poincare4D.ActualIncomingJointCollar.jointCap_fixed,
      `Poincare4D.ActualCompressionCapPairing.reflect_involutive,
      `Poincare4D.ActualCompressionCapPairing.original_cap_incidence_pairing] do
    unless seen.contains required do throwError "Missing actual supplier: {required}"
  for m in owned do
    if m != `AuditCapPairing && counts.getD m 0 == 0 then
      throwError "Missing owned mathematical module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println s!"UNION_CLOSURE\t{seen.size}\tAXIOMS\t{axs.toArray}"
  liftIO <| IO.println "ACTUAL_COMPRESSION_CAP_PAIRING_STD3_SAFETY_RAW_PASS; ORIENTATION_COLLAR_LEDGER_GEOMETRIC_DUAL_NOT_CLAIMED"
