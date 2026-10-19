from pathlib import Path
import sys,json,hashlib,os,subprocess,datetime,time
W=Path(__file__).resolve().parent;ROOT=W.parents[2];OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir();PEER=W.parent/'two_handle_geometry_peer'
sys.path.insert(0,str(ROOT/'tools'))
from proof_orchestrator.validation import _audit_source,_parse_audit
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
for name,row in json.loads((PEER/'FINAL_FREEZE.json').read_text())['files'].items():assert H(PEER/name)==row['sha256']
cfg=json.loads((PEER/'evidence/environment.json').read_text());paths=cfg['LEAN_PATH'].split(':');module='TwoHandleCollarCompression';source=W/(module+'.lean');assert all(not (Path(p)/(module+'.olean')).exists() for p in paths)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='AUTHOR fresh1 actual p2 source compression; genuine two-handle geometry from independent peer prefix. No full p2/B/S2 proof.')
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n');env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=cfg['LEAN_PATH'];tool=cfg['tool'];runs=[]
controls={str(p):H(p) for p in [source,W/'verify.py',W/'TARGET.md',PEER/'FINAL_FREEZE.json',PEER/'evidence/verification.json',ROOT/'tools/proof_orchestrator/validation.py',Path(tool)]}
def run(argv,name,body=None):
 t=time.monotonic();p=subprocess.run(argv,input=body,cwd=W,env=env,text=True,capture_output=True,timeout=300);s=p.stdout+p.stderr;(OUT/name).write_text(s);runs.append({'argv':argv,'exit_code':p.returncode,'seconds':time.monotonic()-t,'log':name,'sha256':H(OUT/name)});assert p.returncode==0,s[-3000:];return s
priorbody='''import TwoHandleGeometry
import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
log=run([tool,'--stdin'],'prior.txt',priorbody);prior=dict(l.split('\t',2)[1:] for l in log.splitlines() if l.startswith('LOAD\t'))
assert prior['TwoHandleGeometry']==str(PEER/'evidence/objects/TwoHandleGeometry.olean');assert module not in prior
bank=json.loads((ROOT/'research/git_codex/original_cubical_handle_binding/evidence/old-object-lock.json').read_text());before={m:{'path':p,'sha256':H(p)} for m,p in prior.items()}
for m,row in before.items():
 if m=='TwoHandleGeometry':continue
 assert m in bank and row['sha256']==bank[m]['sha256_before'],m
s=run([tool,'-DautoImplicit=false','-DmaxHeartbeats=2000000','--root='+str(W),str(source),'-o',str(OBJ/(module+'.olean'))],module+'.txt');assert not s
body=_audit_source([module]);(OUT/'AllOwned.lean').write_text(body);log=run([tool,'--stdin'],'audit.txt',body);decls,loaded=_parse_audit(log,[module]);loads=dict(loaded)
assert set(loads)==set(prior)|{module};assert loads[module]==str(OBJ/(module+'.olean'))
for m,row in before.items():assert loads[m]==row['path'] and H(row['path'])==row['sha256'],m
for p,h in controls.items():assert H(p)==h,p
for name,row in json.loads((PEER/'FINAL_FREEZE.json').read_text())['files'].items():assert H(PEER/name)==row['sha256']
(OUT/'actual-loader.json').write_text(json.dumps(loads,indent=2)+'\n');(OUT/'all-owned.json').write_text(json.dumps(decls,indent=2)+'\n');(OUT/'old-object-lock.json').write_text(json.dumps(before,indent=2)+'\n');(OUT/'controls.json').write_text(json.dumps(controls,indent=2)+'\n')
v={'status':'AUTHOR_FRESH1_ALL_OWNED_PASS_PENDING_PEER','at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'tool_version':subprocess.check_output([tool,'--version'],text=True).strip(),'source':str(source),'source_sha256':H(source),'runs':runs,'all_owned':len(decls),'all_private_generated':True,'std3_safety':True,'source_diagnostics':0,'object_sha256':H(OBJ/(module+'.olean')),'actual_loader_count':len(loads),'inherited_main_objects_rehashed':len(prior),'p2geometry_from_independent_peer':True,'old_closure_rebuilt':False,'reciprocal_acceptance':False,'full_p2_extension':False,'original_poincare_complete':False}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','all_owned','actual_loader_count']}))
