from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback
W=Path(__file__).resolve().parent
ROOT=W.parents[3]
P=W.parent.parent/'proper_flow_review/resume-006'
CFG=ROOT/'research/parallel_codex/edwards_kirby_periodization/cylinder-strip-development/environment.json'
C=json.loads(CFG.read_text());PE=json.loads((P/'evidence/environment.json').read_text())
MODS=['ClaspMixedPlacement','ClaspAnnularPlacement','ClaspPhysicalPlacement','ClaspCornerPlacement','Audit011']
OBJ=W/'objects-development-fresh';EV=W/'evidence/development-fresh'
OBJ.mkdir(exist_ok=False);EV.mkdir(exist_ok=False)
assert PE['LEAN_PATH'].endswith(C['LEAN_PATH'])
BASE=[W.parent/'resume-010/objects-final']+[Path(p) for p in PE['LEAN_PATH'].split(':')]
assert all(not (p/(m+'.olean')).exists() for p in BASE for m in MODS)
assert C['tool']==str(ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean')
assert C['cwd']==str(ROOT/'stable435/formal')
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=str(OBJ)+':'+':'.join(map(str,BASE))
env['PATH']=str(Path(C['tool']).parent)+':'+env.get('PATH','')
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def save(p,d):Path(p).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def source_record(p):
 p=Path(p);ls=p.read_text().splitlines(keepends=True)
 n=max([i+1 for i,s in enumerate(ls) if s.strip().startswith(('import ','public import '))] or [0])
 return dict(source=str(p),resolved=str(p.resolve()),sha256=sha(p),import_header_lines=n,
  import_header_sha256=hashlib.sha256(''.join(ls[:n]).encode()).hexdigest())
def object_record(p):
 p=Path(p)
 with p.open('rb') as f:h=f.read(4096)
 d=dict(selected=str(p),resolved=str(p.resolve()),bytes=p.stat().st_size,sha256=sha(p),
  binary_header_prefix_bytes=len(h),binary_header_prefix_sha256=hashlib.sha256(h).hexdigest(),present_companions={})
 for q in [Path(str(p)+'.private'),Path(str(p)+'.server'),p.with_suffix('.ir')]:
  if q.exists():d['present_companions'][str(q)]=dict(resolved=str(q.resolve()),bytes=q.stat().st_size,sha256=sha(q))
 return d
runs=[]
def run(stage,args):
 t=time.monotonic();p=subprocess.run(args,cwd=C['cwd'],env=env,capture_output=True,text=True)
 log=p.stdout+p.stderr;(EV/(stage+'.log')).write_text(log)
 runs.append(dict(stage=stage,command=args,exit_code=p.returncode,seconds=time.monotonic()-t,output_bytes=len(log.encode())))
 save(EV/'runs.json',runs);print(stage,p.returncode,len(log.encode()),flush=True)
 assert p.returncode==0,log[-9000:]
 return log
try:
 receipt=json.loads((P/'root-acceptance.json').read_text());assert receipt['status']=='ROOT_ACCEPTED_BOUNDED_SCOPE'
 for f,k in [('verification.json','verification_sha256'),('REPORT.md','report_sha256'),('FINAL_REVIEW_FREEZE.json','final_freeze_sha256')]:
  assert sha(P/f)==receipt[k]
 frozen=json.loads((W/'frozen-before.json').read_text())
 assert all(sha(W.parent/f)==h for f,h in frozen.items())
 accepted=json.loads((P/'evidence/actual-loader-provenance.json').read_text())
 accepted_sources=json.loads((P/'evidence/source-resolution.json').read_text())
 author010path=W.parent/'resume-010/evidence/final/actual-loader-provenance.json'
 author010=json.loads(author010path.read_text())
 tracked={Path(__file__),W/'build.py',W/'frozen-before.json',CFG,Path(C['tool']),P/'root-acceptance.json',P/'verification.json',
  P/'REPORT.md',P/'FINAL_REVIEW_FREEZE.json',P/'evidence/environment.json',
  P/'evidence/actual-loader-provenance.json',P/'evidence/source-resolution.json',author010path}
 tracked.update(W.parent/f for f in frozen);tracked.update(W/(m+'.lean') for m in MODS)
 prior={}
 print('Checking exact accepted009 and frozen author010 prerequisite provenance',flush=True)
 for m,d in accepted.items():
  p=Path(d['selected_path']);r=object_record(p)
  assert r['sha256']==d['sha256'],('accepted object changed',m)
  sr=source_record(d['source']);assert sr['sha256']==d['source_sha256'],('accepted source changed',m)
  prior[m]=dict(object=r,source=sr,imports=accepted_sources[m]['imports'],status='accepted009 peer closure')
 for m,d in author010.items():
  p=Path(d['object']['selected']);r=object_record(p);sr=source_record(d['source']['source'])
  assert r==d['object'],('frozen author010 cache changed',m)
  assert sr==d['source'],('frozen author010 source/header changed',m)
  if m in prior:
   assert prior[m]['object']==r and prior[m]['source']==sr,('prerequisite closures disagree',m)
  else:prior[m]=dict(object=r,source=sr,imports=d['imports'],status='frozen author010 closure; no root acceptance claimed')
 for d in prior.values():
  tracked.add(Path(d['object']['selected']));tracked.add(Path(d['source']['source']))
  tracked.update(Path(q) for q in d['object']['present_companions'])
 def snapshot():return {str(p):sha(p) for p in sorted(tracked)}
 before=snapshot();save(EV/'hashes-before.json',before);save(EV/'prerequisite-provenance.json',prior)
 save(EV/'environment.json',dict(tool=C['tool'],cwd=C['cwd'],LEAN_PATH=env['LEAN_PATH'],own_objects=str(OBJ),
  accepted009_peer_environment=str(P/'evidence/environment.json'),accepted009_peer_environment_sha256=sha(P/'evidence/environment.json'),
  author010_prerequisite_status='FROZEN AUTHOR_COMPLETE, root acceptance pending. This is a DEVELOPMENT gate only.',
  author010_loader=str(author010path),author010_loader_sha256=sha(author010path),
  original_native_environment=str(CFG),original_native_environment_sha256=sha(CFG),
  final_gate_performed=False,final_gate_blocker='User requires independent root acceptance010 before final gate.'))
 run('lean-version',[C['tool'],'--version'])
 for m in MODS:
  src=(W/(m+'.lean')).read_text()
  assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by)\b',src),m
  assert not run(m,[C['tool'],'--root='+str(W),str(W/(m+'.lean')),'-o',str(OBJ/(m+'.olean'))])
 log=run('native-all-owned',[C['tool'],'--root='+str(W),'--run',str(W/'Audit011.lean')])
 loaded={};decl=[]
 for line in log.splitlines():
  if line.startswith('LOAD\t'):
   _,m,p=line.split('\t');loaded[m]=p
  elif line.startswith('DECL\t'):
   _,m,n,internal,private,ax,unsafe,partial,implemented,axioms=line.split('\t')
   decl.append(dict(module=m,name=n,internal=internal=='true',private=private=='true',own_axiom=ax=='true',
    unsafe=unsafe=='true',partial=partial=='true',implemented_by=implemented=='true',
    axioms=[a.strip() for a in axioms.strip('[]').split(',') if a.strip()]))
  else:raise AssertionError('Unexpected native audit output '+line)
 allowed={'propext','Classical.choice','Quot.sound'}
 assert all(set(d['axioms'])<=allowed for d in decl)
 assert all(not any(d[k] for k in ['own_axiom','unsafe','partial','implemented_by']) for d in decl)
 assert any(d['module']=='Audit011' and d['internal'] for d in decl)
 assert any(d['module']=='Audit011' and d['name']=='main' for d in decl)
 for m in MODS:
  assert Path(loaded[m])==OBJ/(m+'.olean')
  assert any(d['module']==m for d in decl)
 provenance={}
 for m,p in loaded.items():
  if m in MODS:
   sr=source_record(W/(m+'.lean'));imps=re.findall(r'^(?:public )?import\s+([^\s]+)',(W/(m+'.lean')).read_text(),re.M)
   status='owned fresh development source/object'
  else:
   assert m in prior,('new unaccounted native dependency',m)
   assert Path(p).resolve()==Path(prior[m]['object']['selected']).resolve(),('wrong selected prerequisite',m,p)
   sr=prior[m]['source'];imps=prior[m]['imports'];status=prior[m]['status']
  provenance[m]=dict(object=object_record(p),source=sr,imports=imps,status=status)
 for m,d in provenance.items():
  if m not in MODS:assert d['object']==prior[m]['object'],('cache changed',m)
 save(EV/'actual-loader-provenance.json',provenance);save(EV/'compiled-declarations.json',decl)
 after=snapshot();save(EV/'hashes-after.json',after);assert before==after,'Read-only source/cache/prerequisite changed during development gate'
 assert all(sha(W.parent/f)==h for f,h in frozen.items())
 counts={m:dict(all_compiled=sum(d['module']==m for d in decl),private_or_generated=sum(d['module']==m and (d['private'] or d['internal']) for d in decl)) for m in MODS}
 sources={m+'.lean':sha(W/(m+'.lean')) for m in MODS};save(W/'source-sha256.json',sources)
 consumers=['original_physical_band_placement','whole_band_recovery','bentPlacement_band',
  'normalizedFootInput_common','bentPlacement_actual_full_foot','no_whole_foot_with_attempted_normal']
 consumers=['Poincare4D.ClaspSimultaneousPlacement.'+n for n in consumers]
 assert all(n in {d['name'] for d in decl} for n in consumers)
 result=dict(status='DEVELOPMENT_FRESH_STD3_PASS_RECOGNITION_OPEN_FINAL_GATE_PENDING_010_ACCEPTANCE',
  development_gate_pass=True,final_gate_performed=False,final_gate_pass=False,
  final_gate_blocker='Explicit user requirement: final gate waits independent root acceptance010; no receipt observed.',
  model='gpt-6-astra',model_reasoning_effort='ultra',independent_review_performed=False,
  exact_original_consumer='Framed ambient relative recognition of unchanged correctedCandidate against parentComparison(originalMark), with full extendable generator seam and same original filling',
  invertible_three_coordinate_and_polar_placement_charts=True,
  exact_original_physical_S3_whole_band_equations=True,
  actual_source_to_target_ambient_boundary_homeomorphism_constructed=False,
  actual_ambient_relative_recognition_proved=False,final_retained_torus_framing_proved=False,
  final_generator_seam_extension_proved=False,recognition_adjunction_consumer_closed=False,
  casson_standardness_proved=False,original_poincare_complete=False,
  frozen007_zero_framing_status='ROOT_ACCEPTED; not a premise gap',
  frozen008_status='ROOT_ACCEPTED exact peer008 via accepted009 closure',
  frozen009_status='ROOT_ACCEPTED_BOUNDED_SCOPE exact proper_flow_review/resume-006 peer',
  frozen010_status='Frozen AUTHOR_COMPLETE fresh6/all203; pending root acceptance; explicitly authorized development use only',
  fresh_whole_sources=MODS,whole_source_zero_diagnostics=True,all_owned_compiled_declarations=len(decl),module_counts=counts,
  mathematical_declarations=sum(d['module']!='Audit011' for d in decl),auditor_declarations=sum(d['module']=='Audit011' for d in decl),
  private_generated_declarations=sum(d['internal'] or d['private'] for d in decl),allowed_axioms=sorted(allowed),
  observed_axioms=sorted({a for d in decl for a in d['axioms']}),
  all_owned_public_private_generated_auditor_native_std3_safety_pass=True,setExporting_false=True,
  own_axiom_unsafe_partial_implemented_by_all_false=True,closed_consumers=consumers,
  source_sha256=sources,object_sha256={m:sha(OBJ/(m+'.olean')) for m in MODS},
  actual_loader_modules=len(loaded),all_actual_loader_source_import_headers_and_cache_objects_hashed=True,
  binary_header_method='First min(4096,size) bytes of each actually selected olean, in addition to full SHA; present companion hashes do not assert companion loading',
  before_after_tracked_files=len(before),before_after_hashes_unchanged=True,prior_frozen_author_files_unchanged=len(frozen),
  cache_scope='No shared or prior module rebuilt. Only the five owned011 sources compiled; exact native and frozen prefixes reused read-only.',
  proof_scope='One local placement construction, its inverse and polar normal chart, matched to both actual physical source bands and existing mixedBand. A second corner construction has a literal inverse and common full-foot normal formula; a proved range obstruction rejects it as a whole-foot map. Neither is a global G.',
  remaining='Change the foot placement while retaining the full band normal disks and rim, construct a single compatible ambient extension and entire finite generator action, prove extendable seam, then original K descent/framing/filling.',
  runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
 save(W/'verification.json',result)
 print('DEVELOPMENT FRESH PASS; NOT FINAL GATE',len(decl),counts,flush=True)
except Exception:
 save(W/'verification.json',dict(status='FAILED_DEVELOPMENT_GATE',development_gate_pass=False,final_gate_performed=False,
  runs=runs,error=traceback.format_exc(),actual_ambient_relative_recognition_proved=False))
 raise
