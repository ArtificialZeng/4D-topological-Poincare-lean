import B7FullRimPlacement
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if "Real.smoothTransition".isPrefixOf name.toString then
      logInfo m!"{name}"
#check monotone_id
#check Monotone.sub_const
#check Monotone.div_const
#check ContDiff.contDiffAt
