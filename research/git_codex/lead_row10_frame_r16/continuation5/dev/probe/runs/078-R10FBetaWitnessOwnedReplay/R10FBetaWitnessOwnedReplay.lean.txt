import R10FGeometryAudit5
import Lean

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let some id := env.getModuleIdx? `R10FBetaWitnessR42 | throwError "Missing audit module"
  let some data := env.header.moduleData[id.toNat]? | throwError "Missing audit declarations"
  for n in data.constNames do
    let some c := env.find? n | throwError "Unresolved {n}"
    if c.isUnsafe || c.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome ||
        n.toString.endsWith "_unsafe_rec" then
      throwError "Unsafe/partial/implementedBy: {n}"
  logInfo m!"R10F_AUDIT5_OWNED_PASS declarations={data.constNames.size}"
