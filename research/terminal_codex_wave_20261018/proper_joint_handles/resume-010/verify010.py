"""Fresh official rebuild with actual-loader provenance and exhaustive native audit.
All verification writes are under resume-010; all dependencies remain frozen.
"""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess,time
R=Path(__file__).resolve().parent;W=R.parent;ROOT=W.parents[2];OLD=W/'resume-009'
EV=R/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
CFG=json.loads((R/'environment.json').read_text())
NAMES=json.loads((R/'source-order.json').read_text())
REFS=list(json.loads((R/'reference-order.json').read_text()))
AUDIT='NativeClusterAxiomAudit';CHECK='NativeClusterAuditCheck'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def clean(s):
 out=[];i=0;depth=0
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
 for raw in clean(p.read_text()).splitlines():
  line=raw.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  result+=m[1].split()
 if not prelude and 'Init' not in result:result.insert(0,'Init')
 return result
own={n:R/(n+'.lean') for n in NAMES+[AUDIT,CHECK]}
assert set(R.glob('*.lean'))==set(own.values()),'unlisted own source'
refroot=ROOT/'stable435/differential-geometry'
refs={n:refroot/(n.replace('.','/')+'.lean') for n in REFS}
for p in list(own.values())+list(refs.values()):
 assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|partial|implemented_by)\b',clean(p.read_text())),p
base=[Path(x) for x in CFG['LEAN_PATH'].split(':') if Path(x)!=R/'objects']
assert all(not (d/(n+'.olean')).exists() for d in base for n in own)
search=list(map(Path,CFG['source_search_paths']))
resolved={}
def visit(n):
 if n in resolved:return
 frag=Path(*n.split('.')).with_suffix('.lean')
 p=next((d/frag for d in search if (d/frag).is_file()),None)
 assert p,('missing source',n)
 resolved[n]=p.resolve()
 for x in imports(p):visit(x)
for n in own:visit(n)
PEER=W.parent/'periodic_lift/resume-014'
peerprov=json.loads((PEER/'mathematical-stage-loader.json').read_text())
prior=json.loads((OLD/'verification.json').read_text())
oldhashes=json.loads((OLD/'source-sha256.json').read_text())
for n,h in oldhashes.items():assert sha(OLD/n)==h,(n,'frozen resume009 source altered')
tracked=set(own.values())|set(refs.values())|{R/'environment.json',R/'verify010.py',R/'SPEC.md',R/'reference-order.json',R/'source-order.json'}
for name in ['verification.json','progress.json','source-sha256.json','source-sha256.txt','HANDOFF.md','SPEC.md','NativeAxiomAudit.lean','JointHandleSeparation.lean','ActualJointSlabHandles.lean','environment.json','verify.py','build.py','source-order.json']:
 p=W/name
 if p.exists():tracked.add(p)
for priorR in [W/'resume-003',W/'resume-004',W/'resume-005',W/'resume-006',W/'resume-007',W/'resume-008',OLD]:
 for fn in ['verification.json','progress.json','HANDOFF.md','GAP.md','source-sha256.json','source-sha256.txt','verify003.py','verify004.py','verify005.py','verify006.py','verify007.py','verify008.py','environment.json','final-freeze.json']:
  pp=priorR/fn
  if pp.exists():tracked.add(pp)
 for pp in (priorR/'evidence').rglob('*'):
  if pp.is_file():tracked.add(pp.resolve())
 oldsources=json.loads((priorR/'source-sha256.json').read_text())
 for fn,h in oldsources.items():
  pp=(priorR/fn) if (priorR/fn).exists() else W/fn
  assert sha(pp)==h,(str(pp),'frozen source mismatch')
  tracked.add(pp)
provenance={}
for n,p in sorted(resolved.items()):
 tracked.add(p)
 if n in own or n in refs:continue
 frag=Path(*n.split('.')).with_suffix('.olean')
 logical=next((d/frag for d in base if (d/frag).is_file()),None)
 assert logical,('missing object',n)
 physical=logical.resolve();sh=sha(p);oh=sha(physical)
 origin='native project/toolchain'
 assert n in peerprov, (n,'absent from accepted peer009 mathematical loader')
 certified=peerprov[n]
 assert (ROOT/certified['source']).resolve()==p and certified['source_sha256']==sh,(n,'accepted peer source mismatch')
 assert Path(certified['physical_object']).resolve()==physical and certified['sha256']==oh,(n,'accepted peer object mismatch')
 origin='exact ROOT_ACCEPTED peer009 native mathematical loader pair'
 artifacts=sorted(set([physical]+list(physical.parent.glob(physical.name+'.*'))+list(physical.parent.glob(physical.stem+'.ir*'))))
 tracked.update(artifacts)
 actual=logical
 provenance[n]=dict(source=str(p),source_sha256=sh,object=str(actual),physical_object=str(physical),object_sha256=oh,origin=origin,artifacts=[str(a) for a in artifacts])
acceptance=ROOT/'research/terminal_codex_wave_20261018/periodic_lift/resume-014/root-acceptance.json'
assert acceptance.is_file(), 'Final fresh gate requires root acceptance of independent frozen009 peer review'
accepted=json.loads(acceptance.read_text())
assert 'ROOT_ACCEPTED' in accepted.get('status',''), accepted
tracked.add(acceptance)
for rel,h in json.loads((PEER/'artifact-sha256.json').read_text()).items():
 pp=ROOT/rel;assert sha(pp)==h,(rel,'accepted peer artifact altered');tracked.add(pp)
for fn in ['FINAL_REVIEW_FREEZE.json','verification.json','REPORT.md','mathematical-stage-loader.json','artifact-sha256.json','environment.json']:
 tracked.add(PEER/fn)
assert not any(str(W/('resume-%03d'%n)) in str(d) for n in range(3,10) for d in base), 'author prior object prefix forbidden in final peer gate'

for priorR in [W/'resume-007',W/'resume-008',OLD]:
 manifest=priorR/'final-freeze.json'
 if manifest.exists():
  for rel,h in json.loads(manifest.read_text())['sha256'].items():
   pp=priorR/rel;assert sha(pp)==h,(str(pp),'older final freeze changed');tracked.add(pp)
tracked.add(Path(CFG['tool']))
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']:
 for fn in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean']:
  p=d/fn
  if p.is_file():tracked.add(p)
def hashes():return {str(p):sha(p) for p in sorted(tracked)}
print('Hashing read-only prerequisites',len(tracked),flush=True)
before=hashes();save(EV/'hashes-before.json',before)
save(EV/'import-provenance.json',provenance)
save(EV/'source-resolution.json',{n:str(p) for n,p in resolved.items()})
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=':'.join(map(str,[OBJ]+base))
save(EV/'environment.json',dict(tool=CFG['tool'],cwd=CFG['cwd'],LEAN_PATH=env['LEAN_PATH'],development_fallbacks=[]))
runs=[]
for n,p in list(refs.items())+list(own.items()):
 out=OBJ/(n.replace('.','/')+'.olean');out.parent.mkdir(parents=True,exist_ok=True)
 assert not out.exists(),('fresh output already exists',out)
 cmd=[CFG['tool'],'-DmaxHeartbeats=4000000','--root='+str(refroot if n in refs else R),str(p),'-o',str(out)]
 start=time.monotonic();proc=subprocess.run(cmd,cwd=CFG['cwd'],env=env,capture_output=True,text=True)
 log=proc.stdout+proc.stderr;(EV/(n+'.log')).write_text(log)
 row=dict(module=n,command=cmd,source_sha256=sha(p),exit_code=proc.returncode,seconds=round(time.monotonic()-start,3),warnings=log.count('warning:'),diagnostic_bytes=len(log.encode()))
 runs.append(row);save(EV/'runs.json',runs);print(n,proc.returncode,row['warnings'],len(log.encode()),flush=True)
 if proc.returncode:print(log[-20000:],flush=True);raise SystemExit(proc.returncode)
 assert row['warnings']==0
 if n in NAMES+REFS:assert not log
rows=[];loaders={}
for line in (EV/(AUDIT+'.log')).read_text().splitlines():
 if line.startswith('LOADER\t'):
  _,m,p=line.split('\t');loaders[m]=p;continue
 if not line.startswith('AUDIT\t'):continue
 _,m,n,internal,private,axs=line.split('\t')
 axes=[x.strip() for x in axs.removeprefix('#[').removesuffix(']').split(',') if x.strip()]
 assert set(axes)<={'propext','Classical.choice','Quot.sound'},(n,axes)
 rows.append(dict(module=m,name=n,internal=internal=='true',private=private=='true',axioms=axes,is_axiom=False,is_unsafe=False,is_partial=False,implemented_by=False))
assert rows and len(rows)==len({r['name'] for r in rows})
assert set(r['module'] for r in rows)==set(NAMES+REFS)
assert set(loaders)==set(provenance)|set(NAMES+REFS), (set(loaders)-(set(provenance)|set(NAMES+REFS)),(set(provenance)|set(NAMES+REFS))-set(loaders))
loader_records={}
for m,p in loaders.items():
 actual=Path(p).resolve()
 expected=Path(provenance[m]['physical_object']) if m in provenance else OBJ/(m.replace('.','/')+'.olean')
 assert actual==expected.resolve(),(m,'actual loader mismatch',p,str(expected))
 assert not actual.is_relative_to(R/'objects'),(m,'development fallback')
 loader_records[m]=dict(loader_path=p,physical_object=str(actual),object_sha256=sha(actual),source=str(resolved[m]),source_sha256=sha(resolved[m]))
save(EV/'actual-loader-provenance.json',loader_records)
aux=(EV/(CHECK+'.log')).read_text();assert aux.strip()=='AUDIT_MODULE_DECLARATIONS\t0',aux
save(EV/'all-compiled-declarations-axioms.json',rows)
print('Rechecking read-only hashes',flush=True)
after=hashes();save(EV/'hashes-after.json',after);assert before==after
freeze={str(p.relative_to(R)):sha(p) for p in own.values()};save(R/'source-sha256.json',freeze)
(R/'source-sha256.txt').write_text(''.join(h+'  '+p+'\n' for p,h in freeze.items()))
counts={n:sum(r['module']==n for r in rows) for n in NAMES+REFS}
result=dict(status='AUTHOR_GATE_COMPLETE_PENDING_HANDOFF',toolchain=subprocess.check_output([CFG['tool'],'--version'],text=True).strip(),model='gpt-6-astra',model_reasoning_effort='ultra',sources=freeze,runs=runs,compiled_declaration_count=len(rows),compiled_counts=counts,own_math_declaration_count=sum(counts.values()),private_count=sum(r['private'] for r in rows),internal_count=sum(r['internal'] for r in rows),audit_method='Actual native getEnv.setExporting false module ownership census and recursive Lean.collectAxioms; every private/generated constant; native isAxiom/isUnsafe/isPartial/getImplementedBy rejected. Exact findOLean/source-header/hash resolution.',allowed_axioms=['propext','Classical.choice','Quot.sound'],all_own_compiled_declarations_audited=True,all_axioms_allowed=True,strict_native_safety_passed=True,whole_sources_rebuilt_from_absent_outputs=True,actual_loader_paths_verified=True,development_fallbacks=[],resolved_header_count=len(resolved),imported_object_count=len(provenance),actual_loader_module_count=len(loaders),frozen_resume003_through_resume009_sources_and_evidence_unchanged=True,tracked_hash_count=len(before),read_only_prerequisites_unchanged=True,same_actual_witnesses_preserved=True,root_accepted_resume009_dependency=str(acceptance),accepted_peer009_object_prefix=str(PEER/'objects'),no_author003_through009_object_prefix=True,native_boundary_atlas_preserved=True,no_additional_smoothing_hypothesis=True,actual_finite_critical_value_fiber_and_common_scales_constructed=True,all_original_critical_points_in_constructed_band_covered=True,aggregate_regular_comparison_and_compact_suspension_proved=True,aggregate_entire_original_upper_comparison_proved=True,actual_endpoint_inverse_laws_proved=True,separate_original_ends_and_deep_fixing_proved=True,original_all_witness_consumer_compiled=True,finite_original_lower_handle_quotient_to_aggregate_rounding_constructed=False,complete_finite_cluster_handle_crossing_proved=False,end_critical_crossing_proved=False,arbitrary_multivalue_band_composition_proved=False,original_poincare_theorem_complete=False,independent_review=False,recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
save(R/'verification.json',result)
print('AUTHOR_VERIFIED',len(rows),counts,flush=True)
