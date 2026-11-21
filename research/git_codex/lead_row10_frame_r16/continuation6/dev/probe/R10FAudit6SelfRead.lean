import R10FAudit6

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? `R10FAudit6 | throwError "Missing audit module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing audit module data"
  for n in data.constNames do
    let some ci := env.find? n | throwError "Missing audit constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || n.toString.endsWith "_unsafe_rec" ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden audit constant {n}"
  logInfo "R10F_AUDIT6_SELF_READ_PASS ownedAuditConstants={data.constNames.size}"
