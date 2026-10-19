"""Author fresh3/all-owned gate. Reuse old proofs read-only; sample chain remains provisional."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent;BASE=W.parent
LOCAL=json.loads((W.parents[2]/'coord/LOCAL_ENVIRONMENT.json').read_text())
OLD=Path(LOCAL['legacy_root']);EV=W/'evidence';OBJ=EV/'objects'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
mods=['GridProcessing','GridStage','FiniteGridHandleAssembly']
assert not EV.exists(),'Preserve earlier evidence; target prefix must start absent.'
freeze=read(W/'SOURCE_FREEZE.json')
for p,h in freeze['files'].items():assert sha(p)==h,p
cfg=read(W/'environment.json');tool=Path(cfg['tool'])
paths=list(dict.fromkeys(map(Path,cfg['LEAN_PATH'].split(os.pathsep))))
assert all(p.is_dir() for p in paths)
assert all(not (p/(m+'.olean')).exists() for p in paths for m in mods)
# Exact new-prerequisite nonauthor prefixes, never their author/development copies.
expected={
 'FixedChartIncomingExtension':BASE/'fixed_chart_incoming_extension_peer/attempt2/objects/FixedChartIncomingExtension.olean',
 'FiniteFixedFactorizationCover':BASE/'finite_fixed_factorization_cover_peer/evidence/objects/FiniteFixedFactorizationCover.olean',
 'SubordinateCubicalGrid':BASE/'subordinate_cubical_grid_peer/evidence/objects/SubordinateCubicalGrid.olean',
 'CubicalGridIncoming':BASE/'cubical_grid_incoming_peer/evidence/objects/CubicalGridIncoming.olean',
 'GridCellParameterization':BASE/'cubical_grid_incoming_peer/evidence/objects/GridCellParameterization.olean',
 'SquareIncomingFaces':BASE/'cubical_incoming_faces_peer/evidence/objects/SquareIncomingFaces.olean',
 'CubicalIncomingFaces':BASE/'cubical_incoming_faces_peer/evidence/objects/CubicalIncomingFaces.olean',
 'ModelWindowSelfCompression':BASE/'model_window_self_compression_peer/evidence/objects/ModelWindowSelfCompression.olean',
 'FixedFactorizationChartExtension':BASE/'model_window_self_compression_peer/evidence/objects/FixedFactorizationChartExtension.olean',
 'FiniteParameterFamilyPasting':BASE/'finite_parameter_family_pasting_peer/objects/FiniteParameterFamilyPasting.olean'}
controls={Path(__file__),W/'TARGET.md',W/'SOURCE_FREEZE.json',W/'environment.json',tool,W.parents[2]/'coord/LOCAL_ENVIRONMENT.json'}
peer_freezes={}
for directory,name in [('fixed_chart_incoming_extension_peer','FINAL_REVIEW_FREEZE.json'),
 ('finite_fixed_factorization_cover_peer','FINAL_REVIEW_FREEZE.json'),
 ('subordinate_cubical_grid_peer','FINAL_REVIEW_FREEZE.json'),
 ('cubical_grid_incoming_peer','FINAL_REVIEW_FREEZE.json'),
 ('cubical_incoming_faces_peer','FINAL_REVIEW_FREEZE.json'),
 ('model_window_self_compression_peer','FINAL_REVIEW_FREEZE.json'),
 ('finite_parameter_family_pasting_peer','FINAL_REVIEW_FREEZE.json')]:
 p=BASE/directory/name;controls.add(p)
 for raw,v in read(p)['files'].items():
  f=Path(raw) if Path(raw).is_absolute() else p.parent/raw
  h=v['sha256'] if isinstance(v,dict) else v
  assert sha(f)==h,('Peer frozen input drift',f)
  controls.add(f);peer_freezes[str(f)]=h
# Reuse exact recorded mathematical source bindings. No global repository scan.
headers={}
for p in [BASE/'finite_fixed_factorization_cover_peer/evidence/real-headers.json',
 BASE/'subordinate_cubical_grid_peer/evidence/real-headers.json',
 BASE/'finite_parameter_family_pasting/evidence/real-headers.json',
 OLD/'research/parallel_codex/lashof_initial_collar_patch/evidence/real-headers.json']:
 controls.add(p)
 for m,d in read(p).items():
  s=Path(d['source']);headers[m]=s if s.is_absolute() else OLD/s
for m in ['SquareIncomingFaces','CubicalIncomingFaces']:headers[m]=BASE/'cubical_incoming_faces'/(m+'.lean')
for m in ['CubicalGridIncoming','GridCellParameterization']:headers[m]=BASE/'cubical_grid_incoming'/(m+'.lean')
for m in ['ModelWindowSelfCompression','FixedFactorizationChartExtension']:headers[m]=BASE/'model_window_self_compression'/(m+'.lean')
for m,d in read(BASE/'model_window_self_compression_peer/evidence/direct-dependencies.json').items():headers[m]=Path(d['source'])
headers['FixedChartIncomingExtension']=BASE/'fixed_chart_incoming_extension/FixedChartIncomingExtension.lean'
headers['FiniteFixedFactorizationCover']=BASE/'finite_fixed_factorization_cover/FiniteFixedFactorizationCover.lean'
headers['SubordinateCubicalGrid']=BASE/'subordinate_cubical_grid/SubordinateCubicalGrid.lean'
headers['ParameterLocalGermExtension']=BASE/'parameter_local_germ/ParameterLocalGermExtension.lean'
old_parameter_manifest=BASE/'parameter_local_germ/development/local/final/verification.json'
controls.add(old_parameter_manifest)
for m,d in read(old_parameter_manifest)['direct_reused_dependencies'].items():headers[m]=Path(d['source'])
good_position_manifest=OLD/'research/terminal_codex_wave_20261018/periodic_lift/resume-016/source-sha256.json'
controls.add(good_position_manifest)
for raw,h in read(good_position_manifest).items():
 if raw.endswith('.lean'):
  p=OLD/raw;assert sha(p)==h,p;headers[p.stem]=p
headers.update({m:W/(m+'.lean') for m in mods})
formal=OLD/'stable435/formal';native_roots=[tool.parent.parent/'src/lean',formal,OLD/'stable435/differential-geometry']
native_roots += list((formal/'.lake/packages').iterdir())
def source(m):
 if m in headers:return headers[m]
 frag=Path(*m.split('.')).with_suffix('.lean')
 found=[p/frag for p in native_roots if (p/frag).is_file()]
 assert len(found)==1,('Missing/ambiguous recorded source',m,found)
 headers[m]=found[0];return found[0]
def clean(s):
 out=[];i=depth=0
 while i<len(s):
  if s.startswith('/-',i):depth+=1;i+=2
  elif depth and s.startswith('-/',i):depth-=1;i+=2
  elif depth:i+=1
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j;out.append('\n')
  else:out.append(s[i]);i+=1
 return ''.join(out)
def imports(p):
 result=[];prelude=False
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  mat=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not mat:break
  result+=mat[1].split()
 if not prelude and 'Init' not in result:result.insert(0,'Init')
 return result
resolved={};edges={}
def visit(m):
 if m in resolved:return
 p=source(m);assert p.is_file(),p;resolved[m]=p;edges[m]=imports(p)
 for d in edges[m]:visit(d)
for m in mods:
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',clean(source(m).read_text()))
 visit(m)
assert 'LashofHandleContract' in resolved
assert 'Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract' not in resolved
EV.mkdir();OBJ.mkdir();assert not list(OBJ.iterdir())
save=lambda name,d:(EV/name).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ']}
env['LEAN_PATH']=':'.join(map(str,[OBJ,*paths]));cfg['LEAN_PATH']=env['LEAN_PATH'];save('environment.json',cfg)
oldpairs={};tracked=set(resolved.values())|controls|{EV/'environment.json'}
for m,p in resolved.items():
 if m in mods:continue
 frag=Path(*m.split('.')).with_suffix('.olean')
 selected=next((d/frag for d in paths if (d/frag).is_file()),None)
 assert selected is not None,('Missing old object',m)
 if m in expected:assert selected==expected[m],('Wrong peer selection',m,selected,expected[m])
 family=[]
 for q in [selected,selected.with_suffix('.olean.private'),selected.with_suffix('.olean.server'),selected.with_suffix('.ir')]:
  if q.is_file():
   tracked.add(q.resolve());family.append({'selected':str(q),'physical':str(q.resolve()),'sha256':sha(q)})
 oldpairs[m]={'source':str(p),'source_sha256':sha(p),'selected_object':str(selected),'physical_object':str(selected.resolve()),'sha256':sha(selected),'family':family}
save('prerequisite-pairs.json',oldpairs)
save('real-headers.json',{m:{'source':str(p),'imports':edges[m]} for m,p in resolved.items()})
save('peer-freeze-checks.json',peer_freezes)
loader=r'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
prior=EV/'PriorImports.lean';prior.write_text(''.join('import '+m+'\n' for m in expected)+loader)
reader=EV/'AllOwned.lean'
reader.write_text('import FiniteGridHandleAssembly\n'+loader+r'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`GridProcessing,`GridStage,`FiniteGridHandleAssembly]
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected own declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
''')
signature=EV/'Signatures.lean'
signature.write_text('import FiniteGridHandleAssembly\n#check @LashofFiniteGridAssembly.exists_model_family_extension\n#print axioms LashofFiniteGridAssembly.exists_model_family_extension\n')
tracked.update([prior,reader,signature]);before={str(p.resolve()):sha(p) for p in sorted(tracked)};save('hashes-before.json',before)
runs=[]
def run(stage,args,inp=None):
 cmd=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=3000000',*args];t=time.monotonic()
 p=subprocess.run(cmd,cwd=W,env=env,input=inp,text=True,capture_output=True,timeout=600)
 log=p.stdout+p.stderr;(EV/(stage+'.log')).write_text(log)
 runs.append({'stage':stage,'argv':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-t,'output_bytes':len(log.encode())});save('runs.json',runs)
 print(stage,p.returncode,len(log.encode()),flush=True)
 assert p.returncode==0 and not re.search(r'warning:|error:|sorryAx',log),log[-8000:]
 return log
plog=run('prior-loader',['--stdin'],prior.read_text());pl={x.split('\t',2)[1]:x.split('\t',2)[2] for x in plog.splitlines() if x.startswith('LOAD\t')}
assert set(pl)==set(oldpairs),('Prior header mismatch',set(pl)^set(oldpairs))
for m,r in oldpairs.items():assert pl[m]==r['selected_object'],m
for m in mods:
 log=run('fresh-'+m,['--root='+str(W),str(source(m)),'-o',str(OBJ/(m+'.olean'))]);assert not log
log=run('all-owned',['--stdin'],reader.read_text())
actual={};decls=[]
for line in log.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');actual[m]=p
 elif line.startswith('DECL\t'):decls.append(line.split('\t')[1:])
assert set(actual)==set(resolved),('Actual header mismatch',set(actual)^set(resolved))
for m,p in actual.items():assert p==str(OBJ/(m+'.olean')) if m in mods else p==oldpairs[m]['selected_object'],m
run('signatures',['--stdin'],signature.read_text())
after={str(p.resolve()):sha(p) for p in sorted(tracked)};save('hashes-after.json',after);assert before==after
for p,h in freeze['files'].items():assert sha(p)==h,p
save('actual-loader.json',actual);save('all-owned.json',decls)
fresh={str(p):sha(p) for p in OBJ.rglob('*') if p.is_file() and not p.is_symlink()};save('fresh-artifacts.json',fresh)
counts={m:sum(x[0]==m for x in decls) for m in mods}
v={'status':'AUTHOR_FRESH3_ALL_OWNED_PASS_PENDING_PEER_AND_PROVISIONAL_SAMPLE_CHAIN','recorded_utc':datetime.now(timezone.utc).isoformat(),'sources':freeze['files'],'tool_version':subprocess.check_output([str(tool),'--version'],text=True).strip(),'fresh_whole_sources':3,'whole_source_zero_diagnostics':True,'runs':runs,'all_owned_count':len(decls),'per_module_owned':counts,'public_count':sum(x[2]=='false' and x[3]=='false' for x in decls),'private_count':sum(x[3]=='true' for x in decls),'internal_count':sum(x[2]=='true' for x in decls),'native_all_axioms_exit':0,'std3':True,'strict_own_safety':True,'actual_loader_count':len(actual),'mathematical_source_headers_equal_actual_loader':True,'tracked_hash_count':len(before),'hashes_unchanged':True,'no_own_target_fallback':True,'own_prefix_initially_empty':True,'new_prerequisite_peer_prefixes':{m:str(p) for m,p in expected.items()},'old_sample_dependency_chain_all_accepted':False,'old_source_objects_rebuilt':False,'old_declarations_recensused':False,'claude_reciprocal_review':False,'full_CX101_proved':False,'original_U_restoration_done_here':False,'git_operations':False,'model_calls':False}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','per_module_owned','public_count','actual_loader_count','tracked_hash_count']},indent=2),flush=True)
