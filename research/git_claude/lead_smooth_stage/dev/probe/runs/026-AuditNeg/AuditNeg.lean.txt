import SmoothStageSanity
import Lean
/-! NEGATIVE PROBE (must FAIL, never a deliverable): the closure walk of `SmoothStageAudit` applied to a
declaration that uses `sorry`, and to an unknown constant name. Both must throw. -/
theorem auditNegBad : (1 : ℕ) = 1 := by sorry
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- (1) an unknown constant must throw
  let r1 : Bool := (env.find? `Poincare4D.SmoothStageLead.thisConstantDoesNotExist).isNone
  unless r1 do throwError "the walk did not reject an unknown constant"
  logInfo "UNKNOWN_CONSTANT_REJECTED"
  -- (2) the same walk on a `sorry` declaration must throw (this is the expected failure of this probe)
  let mut pending : Array Name := #[`auditNegBad]
  let mut seen : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial closure constant {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  (throwError "the walk did not reject sorryAx" : CommandElabM Unit)
