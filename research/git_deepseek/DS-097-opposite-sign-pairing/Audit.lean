import OppositeSignPairing
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OppositeSignPairing]
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.OppositeSignPairing.exists_opposite_sign_pairing
#print axioms Poincare4D.OppositeSignPairing.exists_opposite_sign_pairing

/-- The empty type is admitted: the theorem uses no `Nonempty I` hypothesis. -/
example :
    ∃ σ : Empty ≃ Empty,
      Function.Involutive σ ∧
        (∀ i, σ i ≠ i) ∧
        (∀ i, (Empty.elim : Empty → ℤ) (σ i) = -(Empty.elim : Empty → ℤ) i) :=
  Poincare4D.OppositeSignPairing.exists_opposite_sign_pairing
    (Empty.elim : Empty → ℤ)
    (by intro i; exact i.elim)
    (by simp)
