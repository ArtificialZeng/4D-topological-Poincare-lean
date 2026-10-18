from pathlib import Path
import sys,json,hashlib,os,subprocess,datetime,time,re
W=Path(__file__).resolve().parent;ROOT=W.parents[2];OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
sys.path.insert(0,str(ROOT/'tools'))
from proof_orchestrator.validation import _audit_source,_parse_audit
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
mods=['TwoHandleSeamGoodPosition','TwoHandleTwoStageExtension','TwoHandleNormalizedExtension']
peers=[W.parent/'two_handle_geometry_peer',W.parent/'two_handle_initial_patch_peer']
def freeze_check():
 for folder in peers:
  for p,v in json.loads((folder/'FINAL_FREEZE.json').read_text())['files'].items():
   assert H(Path(p) if Path(p).is_absolute() else folder/p)==(v['sha256'] if isinstance(v,dict) else v),p
freeze_check()
cfg=json.loads((W/'development/environment.json').read_text())
paths=[p for p in cfg['LEAN_PATH'].split(':') if not p.startswith(str(W))]
paths=[p.replace(str(W.parent/'two_handle_initial_patch/development/objects'),str(peers[1]/'evidence/objects')).replace(str(W.parent/'two_handle_geometry/evidence/objects'),str(peers[0]/'evidence/objects')) for p in paths]
native=str(Path(cfg['tool']).parents[1]/'lib/lean')
paths=[native]+[p for p in paths if p!=native]
assert all(not (Path(p)/(m+'.olean')).exists() for p in paths for m in mods)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='AUTHOR fresh3 actual p2 seam/two-stage/normalized extension; explicit special-data hypotheses, actual p2 peer prefixes, old C and time-pasting caches. No full p2/B/S2.')
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n');env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=cfg['LEAN_PATH'];tool=cfg['tool'];runs=[]
sources=[W/(m+'.lean') for m in mods]
controls={str(p):H(p) for p in [*sources,W/'verify.py',W/'TARGET.md',ROOT/'tools/proof_orchestrator/validation.py',Path(tool),*[p/'FINAL_FREEZE.json' for p in peers]]}
def run(argv,name,body=None):
 t=time.monotonic();p=subprocess.run(argv,input=body,cwd=W,env=env,text=True,capture_output=True,timeout=300);s=p.stdout+p.stderr;(OUT/name).write_text(s);runs.append({'argv':argv,'exit_code':p.returncode,'seconds':time.monotonic()-t,'log':name,'sha256':H(OUT/name)});assert p.returncode==0,s[-3000:];return s
imports=list(dict.fromkeys(m for p in sources for m in re.findall(r'^import (\S+)',p.read_text(),re.M) if m not in mods))
priorbody=''.join('import '+m+'\n' for m in imports)+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
(OUT/'PriorLoader.lean').write_text(priorbody)
log=run([tool,'--stdin'],'prior.txt',priorbody);prior=dict(l.split('\t',2)[1:] for l in log.splitlines() if l.startswith('LOAD\t'))
assert not any(m in prior for m in mods)
banks=[json.loads((W.parent/p).read_text()) for p in ['two_handle_initial_patch/evidence/old-object-lock.json','original_cubical_handle_binding/evidence/old-object-lock.json']]
before={m:{'selected_object':p,'physical_object':str(Path(p).resolve()),'sha256_before':H(p)} for m,p in prior.items()}
for m,v in before.items():
 if m in ['TwoHandleCollarRegions','TwoHandleInitialPatch']:
  assert v['selected_object']==str(peers[1]/'evidence/objects'/(m+'.olean'));v['bank']='root-independent-initial-patch'
 elif m in ['TwoHandleGeometry','TwoHandleCollarDisplacement']:
  assert v['selected_object']==str(peers[0]/'evidence/objects'/(m+'.olean'));v['bank']='root-independent-geometry'
 else:
  matching=[i for i,b in enumerate(banks) if m in b and b[m]['sha256_before']==v['sha256_before']]
  assert matching,m;v['bank']='frozen-prerequisite-bank-'+str(matching[0])
for m,p in zip(mods,sources):
 s=run([tool,'-DautoImplicit=false','-DmaxHeartbeats=3000000','--root='+str(W),str(p),'-o',str(OBJ/(m+'.olean'))],m+'.txt');assert not s
body=_audit_source(mods);(OUT/'AllOwned.lean').write_text(body);log=run([tool,'--stdin'],'audit.txt',body);decls,loaded=_parse_audit(log,mods);loads=dict(loaded)
assert set(loads)==set(prior)|set(mods)
for m in mods:assert loads[m]==str(OBJ/(m+'.olean'))
for m,row in before.items():
 row['sha256_after']=H(row['physical_object']);assert loads[m]==row['selected_object'] and row['sha256_after']==row['sha256_before'],m
for p,h in controls.items():assert H(p)==h,p
freeze_check()
for name,value in [('actual-loader.json',loads),('all-owned.json',decls),('old-object-lock.json',before),('controls.json',controls)]: (OUT/name).write_text(json.dumps(value,indent=2)+'\n')
v={'status':'AUTHOR_FRESH3_ALL_OWNED_PASS_PENDING_PEER','at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'tool_version':subprocess.check_output([tool,'--version'],text=True).strip(),'sources':{str(p):H(p) for p in sources},'source_order':mods,'runs':runs,'all_owned':len(decls),'all_private_generated':True,'std3_safety':True,'source_diagnostics':0,'objects':{m:H(OBJ/(m+'.olean')) for m in mods},'actual_loader_count':len(loads),'inherited_main_objects_rehashed':len(prior),'p2_prerequisites_from_independent_peer':True,'old_closure_rebuilt':False,'reciprocal_acceptance':False,'full_p2_extension':False,'original_poincare_complete':False}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','all_owned','actual_loader_count','inherited_main_objects_rehashed']}))
