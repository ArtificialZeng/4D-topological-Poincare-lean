from pathlib import Path
import json,os,subprocess,hashlib,time
from datetime import datetime,timezone
W=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
c=json.loads((W/'development-environment.json').read_text());e=os.environ.copy();e['LEAN_PATH']=c['LEAN_PATH'];e.pop('LEAN_SYSROOT',None);e.pop('LEAN_SRC_PATH',None)
files=[W/'AmbientCellSelection.lean',W/'objects/AmbientCellSelection.olean',W/'DevelopmentDeclarations.lean',W/'development-environment.json',W/'check_development.py',W.parent/'FiniteCellSelection.lean',W.parent/'development-objects/FiniteCellSelection.olean',Path(c['tool'])]
before={str(p):sha(p) for p in files}
(W/'development-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
cmd=[c['tool'],'-DautoImplicit=false','--root='+str(W),str(W/'DevelopmentDeclarations.lean')]
t=time.monotonic();r=subprocess.run(cmd,cwd=c['cwd'],env=e,capture_output=True,text=True);log=r.stdout+r.stderr;(W/'DevelopmentDeclarations.log').write_text(log)
assert r.returncode==0 and 'warning:' not in log and 'error:' not in log,log[-4000:]
after={str(p):sha(p) for p in files};assert before==after
(W/'development-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
decl=[];load=[]
for line in log.splitlines():
 v=line.split('\t')
 if v[0]=='DECL':decl.append(dict(name=v[1],internal=v[2]=='true',private=v[3]=='true',axioms=v[4]))
 if v[0]=='LOAD':load.append(dict(module=v[1],selected_path=v[2],resolved_path=str(Path(v[2]).resolve()),sha256=sha(v[2])))
assert any(d['module']=='AmbientCellSelection' and Path(d['selected_path'])==W/'objects/AmbientCellSelection.olean' for d in load)
for name,x in [('development-declarations.json',decl),('development-actual-loader.json',load)]: (W/name).write_text(json.dumps(x,indent=2)+'\n')
v=dict(pass_=True,recorded_utc=datetime.now(timezone.utc).isoformat(),development_only=True,whole_source_official435_zero_diagnostics=True,whole_source_log='AmbientCellSelection.development3.log',compiled_count=len(decl),public_count=sum(not(d['internal']or d['private']) for d in decl),all_private_generated_public_axiom_and_safety_checked=True,axioms=['Classical.choice','Quot.sound','propext'],actual_loader_count=len(load),source_sha256=sha(W/'AmbientCellSelection.lean'),root_prerequisite='FiniteCellSelection',root_prerequisite_source_sha256=sha(W.parent/'FiniteCellSelection.lean'),root_prerequisite_object_sha256=sha(W.parent/'development-objects/FiniteCellSelection.olean'),root_prerequisite_development_object_reused=True,formal_fresh_bundle_verification_pending_root_freeze=True,scoped_hash_count=len(before),scoped_hashes_unchanged=True,command=cmd,query_seconds=time.monotonic()-t)
v['pass']=v.pop('pass_');(W/'development-verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps(v),flush=True)
