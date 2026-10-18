from pathlib import Path
import hashlib,json,os,subprocess
R=Path(__file__).resolve().parent;EV=R/'evidence';cfg=json.loads((EV/'environment.json').read_text())
src='''import NativeBoundaryFlowAuditCheck
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`NativeBoundaryFlowAxiomAudit, `NativeBoundaryFlowAuditCheck]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
          throwError "Nonstandard auxiliary declaration {n}: {axs}"
        if ci.isUnsafe || ci.isAxiom then throwError "Invalid auxiliary declaration {n}"
        count := count + 1
        liftIO <| IO.println s!"AUX_DECL\\t{m}\\t{n}\\t{axs}"
  liftIO <| IO.println s!"AUXILIARY_COMPILED_DECLARATIONS\\t{count}"
'''
(EV/'auxiliary-audit.input').write_text(src)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=cfg['LEAN_PATH']
cmd=[cfg['tool'],'--stdin']
p=subprocess.run(cmd,input=src,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
log=p.stdout+p.stderr;(EV/'auxiliary-audit.log').write_text(log)
assert p.returncode==0,log
assert log.strip()=='AUXILIARY_COMPILED_DECLARATIONS\t0',log
record=dict(command=cmd,source_sha256=hashlib.sha256(src.encode()).hexdigest(),exit_code=p.returncode,compiled_auxiliary_modules=['NativeBoundaryFlowAxiomAudit','NativeBoundaryFlowAuditCheck'],compiled_auxiliary_declarations=0,allowed_axioms=['propext','Classical.choice','Quot.sound'],reader_emits_no_object=True)
(EV/'auxiliary-audit.json').write_text(json.dumps(record,indent=2)+'\n')
v=json.loads((R/'verification.json').read_text());v['compiled_audit_and_checker_modules_both_audited']=True;v['compiled_auxiliary_declaration_count']=0;v['auxiliary_native_audit']=record;(R/'verification.json').write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
print(log)
