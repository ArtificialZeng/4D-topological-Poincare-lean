import Pair4AuditCore
import Lean

/-! The full requested acceptance gate. It must fail while the targets are absent. -/
open Lean Elab Command in
run_cmd do
  let triadName := `Poincare4D.TriadContractR4.OnePair4.triad
  let boundaryName := `Poincare4D.TriadContractR4.OnePair4.triad_boundary
  let env ← getEnv
  let missing := #[triadName,boundaryName] |>.filter (fun n => (env.find? n).isNone)
  unless missing.isEmpty do throwError "REQUIRED_TARGETS_MISSING: {missing}"
  liftTermElabM do
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR4.OneTriad4
      Poincare4D.TriadContractR4.OnePair4.A Poincare4D.TriadContractR4.OnePair4.B
      Poincare4D.TriadContractR4.OnePair4.X Poincare4D.Sphere4 Poincare4D.Sphere4)) none
    let ci ← getConstInfo triadName
    unless ← Meta.isDefEq ci.type expected do throwError "triad exact type mismatch"
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR4.OnePair4.triad.boundary =
      (LinearMap.id : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ)))) none
    let ci ← getConstInfo boundaryName
    unless ← Meta.isDefEq ci.type expected do throwError "triad_boundary exact positive coefficient type mismatch"
  liftIO <| IO.println "PAIR4_REQUESTED_TARGETS_EXACT_TYPES PASS"
