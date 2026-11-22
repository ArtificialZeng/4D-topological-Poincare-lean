import I4DAsm
open Lean Meta Elab Command
#print axioms Poincare4D.H1.Handle.I4C.i4GeometryWR22_of_stage2_R23
run_cmd liftTermElabM do
  let env ← getEnv
  let some ci := env.find? `Poincare4D.H1.Handle.I4C.i4GeometryWR22_of_stage2_R23 | throwError "missing"
  let some s2 := env.find? `Poincare4D.H1.Handle.I4C.I4Stage2ArchFreeR23 | throwError "missing"
  let some g := env.find? `Poincare4D.H1.Handle.I4C.i4GeometryWR22 | throwError "missing"
  let exp ← forallTelescope s2.type fun xs _ => do
    mkForallFVars xs (← mkArrow (mkAppN (mkConst s2.name) xs) (mkAppN (mkConst g.name) xs))
  unless ← isDefEq ci.type exp do throwError "type mismatch"
  logInfo m!"syntactic-equal: {ci.type == exp}"
