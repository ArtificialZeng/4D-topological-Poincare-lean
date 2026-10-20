/-
DS-089 all-owned/private/generated audit.

This file imports the actual compiled module and, at elaboration time, enumerates
every constant owned by module `PairedDerivativeEquiv` (including private and
internal generated details), rejects axioms, unsafe/partial definitions and
`implemented_by` substitutions, and requires the transitive axiom set of every
owned declaration to be contained in `{propext, Classical.choice, Quot.sound}`.
-/
import PairedDerivativeEquiv
import Lean

#check @Poincare4D.TransverseSphereIntersections.pairedDerivative
#check @Poincare4D.TransverseSphereIntersections.pairedDerivative_bijective
#check @Poincare4D.TransverseSphereIntersections.pairedDerivativeEquiv
#check @Poincare4D.TransverseSphereIntersections.pairedDerivativeEquiv_apply

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`PairedDerivativeEquiv]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let owner := env.header.moduleNames[i.toNat]!
      if targets.contains owner then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
            (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Rejected declaration {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Bad axioms for {n}: {axs}"
        count := count + 1
        liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
  unless count > 0 do
    throwError "No owned declarations were audited"
  liftIO <| IO.println s!"AUDIT_OK\towned_declarations={count}\tallowed={allowed.toList}"
