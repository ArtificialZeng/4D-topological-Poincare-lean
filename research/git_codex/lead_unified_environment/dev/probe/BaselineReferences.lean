import OriginalRealizationTerminal
import Lean.Util.FoldConsts

run_cmd do
  let env ← Lean.getEnv
  let mut missing : Lean.NameSet := {}
  for (decl, info) in env.constants.toList do
    for name in info.getUsedConstantsAsSet do
      if !env.contains name then
        let owner := (env.getModuleIdxFor? decl).map fun idx => env.header.moduleNames[idx.toNat]!
        Lean.logInfo m!"INHERITED_REFERENCE owner={owner} declaration={decl} missing={name}"
        missing := missing.insert name
  if !missing.isEmpty then
    throwError "Baseline unresolved constant references: {missing.toList}"
  Lean.logInfo "BASELINE_REFERENCE_CLOSURE_PASS"
