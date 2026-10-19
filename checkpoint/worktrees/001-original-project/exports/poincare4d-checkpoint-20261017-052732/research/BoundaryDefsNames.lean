import Poincare4D.GlobalPlumbingBoundaryDefs
run_cmd do
  for (n, _) in (← Lean.getEnv).constants.toList do
    if `Poincare4D.GlobalPlumbingBoundaryDefs |>.isPrefixOf n then
      Lean.logInfo m!"{n}"
