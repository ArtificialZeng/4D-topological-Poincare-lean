from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback
W=Path(__file__).resolve().parent
ROOT=W.parents[3]
P=W.parent.parent/'proper_flow_review/resume-004'
CFG=ROOT/'research/parallel_codex/edwards_kirby_periodization/cylinder-strip-development/environment.json'
C=json.loads(CFG.read_text());PE=json.loads((P/'evidence/environment.json').read_text())
MODS=['ClaspRayCircle','ClaspSourceAmbient','ClaspSourceBands','ClaspSourceBoundary','ClaspSourceFoot','Audit010']
OBJ=W/'objects-final';EV=W/'evidence/final'
OBJ.mkdir(exist_ok=False);EV.mkdir(exist_ok=False)
assert PE['LEAN_PATH'].endswith(C['LEAN_PATH'])
BASE=[Path(p) for p in PE['LEAN_PATH'].split(':')]
assert all(not (p/(m+'.olean')).exists() for p in BASE for m in MODS)
assert C['tool']==str(ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean')
assert C['cwd']==str(ROOT/'stable435/formal')
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=str(OBJ)+':'+PE['LEAN_PATH']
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
 receipt=json.loads((P/'root-acceptance.json').read_text());assert receipt['status']=='ROOT_ACCEPTED'
 for f,k in [('verification.json','verification_sha256'),('REPORT.md','report_sha256'),('FINAL_REVIEW_FREEZE.json','final_freeze_sha256')]:
  assert sha(P/f)==receipt[k]
 frozen=json.loads((W/'frozen-before.json').read_text())
 assert all(sha(W.parent/f)==h for f,h in frozen.items())
 accepted=json.loads((P/'evidence/actual-loader-provenance.json').read_text())
 accepted_sources=json.loads((P/'evidence/source-resolution.json').read_text())
 tracked={Path(__file__),W/'build.py',W/'frozen-before.json',CFG,Path(C['tool']),P/'root-acceptance.json',P/'verification.json',
  P/'REPORT.md',P/'FINAL_REVIEW_FREEZE.json',P/'evidence/environment.json',P/'evidence/accepted-receipts.json',
  P/'evidence/actual-loader-provenance.json',P/'evidence/source-resolution.json'}
 tracked.update(W.parent/f for f in frozen);tracked.update(W/(m+'.lean') for m in MODS)
 print('Checking accepted prerequisite sources and cache provenance',len(accepted),flush=True)
 prior={}
 for m,d in accepted.items():
  p=Path(d['selected_path']);r=object_record(p)
  assert r['sha256']==d['sha256'],('accepted object changed',m)
  s=source_record(d['source']);assert s['sha256']==d['source_sha256'],('accepted source changed',m)
  prior[m]=dict(object=r,source=s,imports=accepted_sources[m]['imports'])
  tracked.add(p);tracked.add(Path(d['source']));tracked.update(Path(q) for q in r['present_companions'])
 def snapshot():return {str(p):sha(p) for p in sorted(tracked)}
 before=snapshot();save(EV/'hashes-before.json',before);save(EV/'accepted-prerequisite-provenance.json',prior)
 save(EV/'environment.json',dict(tool=C['tool'],cwd=C['cwd'],LEAN_PATH=env['LEAN_PATH'],own_objects=str(OBJ),
  accepted_peer_environment=str(P/'evidence/environment.json'),accepted_peer_environment_sha256=sha(P/'evidence/environment.json'),
  original_native_environment=str(CFG),original_native_environment_sha256=sha(CFG),
  prerequisite_status='Exact accepted008 peer objects and its five accepted prerequisite prefixes, plus unchanged supplied native path',
  resume009_imported=False,resume009_status='Read-only geometric planning reference; independent review pending, not a compiled prerequisite'))
 run('lean-version',[C['tool'],'--version'])
 for m in MODS:
  src=(W/(m+'.lean')).read_text()
  assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by)\b',src),m
  assert not run(m,[C['tool'],'--root='+str(W),str(W/(m+'.lean')),'-o',str(OBJ/(m+'.olean'))])
 log=run('native-all-owned',[C['tool'],'--root='+str(W),'--run',str(W/'Audit010.lean')])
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
 assert any(d['module']=='Audit010' and d['internal'] for d in decl)
 assert any(d['module']=='Audit010' and d['name']=='main' for d in decl)
 for m in MODS:
  assert Path(loaded[m])==OBJ/(m+'.olean')
  assert any(d['module']==m for d in decl)
 provenance={}
 for m,p in loaded.items():
  if m in MODS:
   s=source_record(W/(m+'.lean'));imps=re.findall(r'^(?:public )?import\s+([^\s]+)',(W/(m+'.lean')).read_text(),re.M)
  else:
   assert m in prior,('new unaccounted native dependency',m)
   assert Path(p).resolve()==Path(prior[m]['object']['selected']).resolve(),('wrong selected prerequisite',m,p)
   s=prior[m]['source'];imps=prior[m]['imports']
  provenance[m]=dict(object=object_record(p),source=s,imports=imps)
 for m,d in provenance.items():
  if m not in MODS:assert d['object']==prior[m]['object'],('cache changed',m)
 save(EV/'actual-loader-provenance.json',provenance);save(EV/'compiled-declarations.json',decl)
 after=snapshot();save(EV/'hashes-after.json',after);assert before==after,'Read-only source/cache/prerequisite changed during gate'
 assert all(sha(W.parent/f)==h for f,h in frozen.items())
 counts={m:dict(all_compiled=sum(d['module']==m for d in decl),private_or_generated=sum(d['module']==m and (d['private'] or d['internal']) for d in decl)) for m in MODS}
 sources={m+'.lean':sha(W/(m+'.lean')) for m in MODS};save(W/'source-sha256.json',sources)
 consumers=['boundaryMap_originalBand','ballMap_originalFoot','ballMap_actual_finite_generator','cutMap_local_generator',
  'footCoordinates','normalizedFoot_common_parameters','normalized_band_foot_cover']
 consumers=['Poincare4D.ClaspSourcePlacement.'+n for n in consumers]
 assert all(n in {d['name'] for d in decl} for n in consumers)
 result=dict(status='AUTHOR_PASS_BOUNDED_ACTUAL_SOURCE_BOUNDARY_NORMALIZATION_RECOGNITION_OPEN',pass_=True,
  model='gpt-6-astra',model_reasoning_effort='ultra',independent_review_performed=False,
  exact_original_consumer='Framed ambient relative recognition of unchanged correctedCandidate against parentComparison(originalMark), with full extendable generator seam and same original filling',
  actual_source_boundary_homeomorphism_constructed=True,whole_original_signed_bands_normalized=True,
  both_full_feet_common_coordinates_proved=True,entire_local_plumbing_and_local_generator_fixed=True,
  actual_finite_generator_formula_proved=True,full_signed_axis_torus_coverage_proved=True,
  actual_source_to_target_mixedBand_comparison_proved=False,actual_ambient_relative_recognition_proved=False,
  final_retained_torus_reparameterization_and_framing_proved=False,final_generator_seam_extension_proved=False,
  recognition_adjunction_consumer_closed=False,casson_standardness_proved=False,original_poincare_complete=False,
  frozen007_zero_framing_status='ROOT_ACCEPTED; not a premise gap',frozen008_status='ROOT_ACCEPTED exact peer008 and accepted upstream prefixes',
  frozen009_status='Independent review pending; no compiled import, no old evidence changed',
  fresh_whole_sources=MODS,whole_source_zero_diagnostics=True,all_owned_compiled_declarations=len(decl),module_counts=counts,
  mathematical_declarations=sum(d['module']!='Audit010' for d in decl),auditor_declarations=sum(d['module']=='Audit010' for d in decl),
  private_generated_declarations=sum(d['internal'] or d['private'] for d in decl),allowed_axioms=sorted(allowed),
  observed_axioms=sorted({a for d in decl for a in d['axioms']}),
  all_owned_public_private_generated_auditor_native_std3_safety_pass=True,setExporting_false=True,
  own_axiom_unsafe_partial_implemented_by_all_false=True,closed_consumers=consumers,
  source_sha256=sources,object_sha256={m:sha(OBJ/(m+'.olean')) for m in MODS},
  actual_loader_modules=len(loaded),all_actual_loader_source_import_headers_and_cache_objects_hashed=True,
  binary_header_method='First min(4096,size) bytes of each actually selected olean, in addition to full SHA; present companion hashes do not assert companion loading',
  before_after_tracked_files=len(before),before_after_hashes_unchanged=True,prior_frozen_author_files_unchanged=len(frozen),
  cache_scope='No shared native or frozen module rebuilt; exact accepted peer and native caches reused read-only; no009 fallback',
  proof_scope='One explicit norm-preserving ambient cross map and actual S3 restriction, with proved quadratic inverse; removes original displaced-port phases on every band normal disk and gives one exact common full-foot coordinate homeomorphism. It does not carry this configuration to the independent mixed bands or descend it across the intended foot identification.',
  remaining='Construct a single boundary map from normalizedBand/normalizedFoot and the transformed whole generator to actual mixedBand/target feet/extendable seam, then descend and compose ambient.symm, prove final framing and original filling equations.',
  runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
 result['pass']=result.pop('pass_');save(W/'verification.json',result)
 print('AUTHOR FINAL PASS',len(decl),counts,flush=True)
except Exception:
 save(W/'verification.json',dict(status='FAILED_GATE',pass_=False,runs=runs,error=traceback.format_exc(),actual_ambient_relative_recognition_proved=False))
 raise
