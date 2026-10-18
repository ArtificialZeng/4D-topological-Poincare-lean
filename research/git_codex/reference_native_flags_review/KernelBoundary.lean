import Lean
open Lean Elab Command in
run_cmd do
  liftIO <| IO.println "REPRO_BEGIN"
def ordinaryStructural : Nat → Nat
  | 0 => 0
  | n + 1 => ordinaryStructural n + 1
example : ordinaryStructural 4 = 4 := rfl
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in #[`ordinaryStructural, `ordinaryStructural._unsafe_rec] do
    let some ci := env.checked.get.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    liftIO <| IO.println s!"CALIBRATION\t{n}\t{ci.isAxiom}\t{ci.isUnsafe}\t{ci.isPartial}\t{axs.toList}"
  liftCoreM <| addDecl <| Declaration.defnDecl {
    name := `forbiddenSafeUse
    levelParams := []
    type := mkForall `n .default (mkConst `Nat) (mkConst `Nat)
    value := mkConst `ordinaryStructural._unsafe_rec
    hints := .abbrev
    safety := .safe
  }
