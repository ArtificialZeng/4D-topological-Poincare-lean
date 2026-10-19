from pathlib import Path
import sys,json,hashlib,os,subprocess,datetime,time
W=Path(__file__).resolve().parent;ROOT=W.parents[2];AUTHOR=W.parent/'two_handle_initial_patch';OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
sys.path.insert(0,str(ROOT/'tools'))
from proof_orchestrator.validation import _audit_source,_parse_audit
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
freeze=json.loads((AUTHOR/'FINAL_FREEZE.json').read_text())['files']
for p,h in freeze.items():assert H(p)==h,p
mods=['TwoHandleCollarRegions','TwoHandleInitialPatch'];src={m:AUTHOR/(m+'.lean') for m in mods}
old=json.loads((AUTHOR/'evidence/old-object-lock.json').read_text())
for m,v in old.items():assert H(v['physical_object'])==v['sha256_after']==v['sha256_before'],m
cfg=json.loads((AUTHOR/'evidence/environment.json').read_text())
geometry_author=W.parent/'two_handle_geometry/evidence/objects'
geometry_peer=W.parent/'two_handle_geometry_peer/evidence/objects'
peer_freeze=json.loads((W.parent/'two_handle_geometry_peer/FINAL_FREEZE.json').read_text())['files']
for p,h in peer_freeze.items(): assert H(Path(p) if Path(p).is_absolute() else W.parent/'two_handle_geometry_peer'/p)==(h['sha256'] if isinstance(h,dict) else h),p
for m in ['TwoHandleGeometry','TwoHandleCollarDisplacement']:
 assert H(geometry_author/(m+'.olean'))==H(geometry_peer/(m+'.olean'))
paths=[p.replace(str(geometry_author),str(geometry_peer)) for p in cfg['LEAN_PATH'].split(':') if not str(Path(p)).startswith(str(AUTHOR))]
for v in old.values():
 v['selected_object']=v['selected_object'].replace(str(geometry_author),str(geometry_peer))
 v['physical_object']=v['physical_object'].replace(str(geometry_author),str(geometry_peer))
assert all(not (Path(p)/(m+'.olean')).exists() for p in paths for m in mods)
cfg.update(LEAN_PATH=':'.join([str(OBJ),*paths]),cwd=str(W),scope='Independent root fresh2/all38 peer; exact frozen source; old main-object closure rehashed; no reciprocal acceptance.')
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n');env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=cfg['LEAN_PATH'];tool=cfg['tool'];runs=[]
controls={str(p):H(p) for p in [*src.values(),AUTHOR/'FINAL_FREEZE.json',AUTHOR/'evidence/verification.json',W/'verify.py',ROOT/'tools/proof_orchestrator/validation.py',Path(tool)]}
def run(argv,name,body=None):
 t=time.monotonic();p=subprocess.run(argv,input=body,cwd=W,env=env,text=True,capture_output=True,timeout=300);s=p.stdout+p.stderr;(OUT/name).write_text(s);runs.append({'argv':argv,'exit_code':p.returncode,'seconds':time.monotonic()-t,'log':name,'sha256':H(OUT/name)});assert p.returncode==0,s[-3000:];return s
for m,p in src.items():
 s=run([tool,'-DautoImplicit=false','-DmaxHeartbeats=2000000','--root='+str(AUTHOR),str(p),'-o',str(OBJ/(m+'.olean'))],m+'.txt');assert not s
body=_audit_source(mods);(OUT/'AllOwned.lean').write_text(body);log=run([tool,'--stdin'],'audit.txt',body);decls,loaded=_parse_audit(log,mods);loads=dict(loaded)
assert set(loads)==set(old)|set(mods)
for m in mods:assert loads[m]==str(OBJ/(m+'.olean'))
for m,v in old.items():assert loads[m]==v['selected_object'] and H(v['physical_object'])==v['sha256_before'],m
for p,h in controls.items():assert H(p)==h,p
for p,h in freeze.items():assert H(p)==h,p
assert len(decls)==38
(OUT/'actual-loader.json').write_text(json.dumps(loads,indent=2)+'\n');(OUT/'all-owned.json').write_text(json.dumps(decls,indent=2)+'\n');(OUT/'controls.json').write_text(json.dumps(controls,indent=2)+'\n')
v={'status':'ROOT_NONAUTHOR_FRESH2_ALL38_PASS','at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'tool_version':subprocess.check_output([tool,'--version'],text=True).strip(),'sources':{str(p):H(p) for p in src.values()},'runs':runs,'all_owned':len(decls),'all_private_generated':True,'std3_safety':True,'source_diagnostics':0,'objects':{m:H(OBJ/(m+'.olean')) for m in mods},'actual_loader_count':len(loads),'old_main_objects_rehashed':len(old),'author_frozen_artifacts_reconfirmed':len(freeze),'formal_full_p2_proved':False,'reciprocal_acceptance':False,'original_poincare_complete':False}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','all_owned','actual_loader_count','old_main_objects_rehashed']}))
