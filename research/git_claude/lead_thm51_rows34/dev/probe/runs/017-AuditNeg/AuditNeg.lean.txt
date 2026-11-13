import R34Transfer
import Lean
theorem negSorry : (1 : Nat) = 2 := sorry
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for roots in #[#[`negSorry], #[`This.Constant.Does.Not.Exist]] do
    let mut pending : Array Name := roots
    let mut seen : Std.HashSet Name := {}
    let mut verdict := "PASS"
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        match env.find? n with
        | none => verdict := s!"THROW UNKNOWN_CONSTANT_IN_CLOSURE {n}"; pending := #[]
        | some ci =>
          if ci.isAxiom && !allowed.contains n then verdict := s!"THROW Nonstandard closure axiom {n}"; pending := #[]
          else
            pending := pending ++ ci.type.getUsedConstants
            if let some value := ci.value? (allowOpaque := true) then pending := pending ++ value.getUsedConstants
    logInfo m!"NEGATIVE_TEST {roots} => {verdict}"
