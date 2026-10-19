import ProtectedCriticalBoundaryProducer
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let modules := env.header.moduleNames
  let targets : Array Name := #[`ProtectedCriticalBoundaryQuotients,
    `ProtectedCriticalBoundaryFixing, `ProtectedCriticalBoundaryProducer]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := modules[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected owned mathematical axiom: {n}"
        count := count+1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing owned mathematical module"
  if count<18 then throwError "Unexpectedly small declaration set {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ProtectedCriticalBoundaryQuotients.exists_protected_critical_boundary_quotients
#check @Poincare4D.ProtectedCriticalBoundaryQuotients.BoundaryComparison.bottomMap
#check @Poincare4D.ProtectedCriticalBoundaryQuotients.BoundaryComparison.topMap
#check @Poincare4D.ProtectedCriticalBoundaryQuotients.bottom_inverse_fixes
#check @Poincare4D.ProtectedCriticalBoundaryQuotients.top_inverse_fixes
#print axioms Poincare4D.ProtectedCriticalBoundaryQuotients.exists_protected_critical_boundary_quotients
#print axioms Poincare4D.ProtectedCriticalBoundaryQuotients.bottom_inverse_fixes
#print axioms Poincare4D.ProtectedCriticalBoundaryQuotients.top_inverse_fixes
