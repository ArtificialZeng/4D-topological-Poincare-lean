import IdealTheorem81
import ActualIdealRootComparison
import CollarEndpoint
import CommonQuotientTarget
import OriginalRealizationTerminal
import Lean.Util.FoldConsts

#check Poincare4D.IdealWholeModel.quotient_comparison
#print axioms Poincare4D.IdealHandleModel.idealTheorem81_holds
#print axioms Poincare4D.TopChainTerminal.originalRealizationTerminal_holds

-- Compatibility check, not a new proof: every name referenced in the loaded
-- constant types and values must be supplied by this same environment.
run_cmd do
  let env ← Lean.getEnv
  let mut count : Nat := 0
  let mut missing : Lean.NameSet := {}
  for (_, info) in env.constants.toList do
    count := count + 1
    for name in info.getUsedConstantsAsSet do
      if !env.contains name then
        missing := missing.insert name
  if !missing.isEmpty then
    throwError "Unresolved constant references: {missing.toList}"
  Lean.logInfo m!"REFERENCE_CLOSURE_PASS constants={count}"
