import NormalizedHandleExtension
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 liftIO do
  for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
#check @LashofNormalizedHandleExtension.exists_normalized_sample_handle_extension
#print axioms LashofNormalizedHandleExtension.exists_normalized_sample_handle_extension
