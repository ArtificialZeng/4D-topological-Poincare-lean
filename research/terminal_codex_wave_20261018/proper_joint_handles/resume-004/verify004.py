"""Fresh native whole-source rebuild and exhaustive collectAxioms audit.
Only resume-004/ receives verification writes; all old evidence stays read-only.
"""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess,time
R=Path(__file__).resolve().parent;W=R.parent;ROOT=W.parents[2]
EV=R/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
CFG=json.loads((R/'environment.json').read_text())
NAMES=['NativeFlowUniqueness', 'NativeEndFlow', 'CappedNativeLocalFlow', 'CappedNativeInvariance', 'CappedNativeEndDependence', 'NativeSlabDynamics', 'ActualNativeLocalDynamics']
REFS=[]
AUDIT='NativeDynamicsAxiomAudit';CHECK='NativeDynamicsAuditCheck'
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
refroot=ROOT/'stable435/differential-geometry'
refs={n:refroot/(n.replace('.','/')+'.lean') for n in REFS}
for p in list(own.values())+list(refs.values()):
 assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',clean(p.read_text())),p
base=[Path(x) for x in CFG['LEAN_PATH'].split(':') if Path(x)!=R/'objects']
assert all(not (d/(n+'.olean')).exists() for d in base for n in own)
search=[R,W]+list(map(Path,CFG['source_search_paths']))
resolved={}
def visit(n):
 if n in resolved:return
 frag=Path(*n.split('.')).with_suffix('.lean')
 p=next((d/frag for d in search if (d/frag).is_file()),None)
 assert p,('missing source',n)
 resolved[n]=p.resolve()
 for x in imports(p):visit(x)
for n in own:visit(n)
oldprov=json.loads((W/'resume-003/evidence/import-provenance.json').read_text())
prior=json.loads((W/'resume-003/verification.json').read_text())
oldhashes=json.loads((W/'resume-003/source-sha256.json').read_text())
for n,h in oldhashes.items():assert sha(W/n)==h,(n,'old source altered')
tracked=set(own.values())|set(refs.values())|{R/'environment.json',R/'verify004.py',R/'SPEC.md'}
for name in ['verification.json','progress.json','source-sha256.json','source-sha256.txt','HANDOFF.md','SPEC.md','NativeAxiomAudit.lean','JointHandleSeparation.lean','ActualJointSlabHandles.lean','environment.json','verify.py','build.py','source-order.json']:
 p=W/name
 if p.exists():tracked.add(p)
for priorR in [W/'resume-003']:
 for fn in ['verification.json','progress.json','HANDOFF.md','source-sha256.json','source-sha256.txt','verify003.py','environment.json']:
  pp=priorR/fn
  if pp.exists():tracked.add(pp)
 for pp in (priorR/'evidence').rglob('*'):
  if pp.is_file():tracked.add(pp.resolve())
for fn in oldhashes:tracked.add(W/fn)
provenance={}
for n,p in sorted(resolved.items()):
 tracked.add(p)
 if n in own or n in refs:continue
 frag=Path(*n.split('.')).with_suffix('.olean')
 logical=next((d/frag for d in base if (d/frag).is_file()),None)
 assert logical,('missing object',n)
 physical=logical.resolve();sh=sha(p);oh=sha(physical)
 origin='native project/toolchain'
 if n in oldprov:
  old=oldprov[n]
  assert old['source']==str(p) and old['source_sha256']==sh,(n,'old source mismatch')
  assert Path(old['physical_object']).resolve()==physical and old['object_sha256']==oh,(n,'old object mismatch')
  origin='frozen previous-task imported prerequisite'
 elif p.name in oldhashes:
  assert oldhashes[p.name]==sh and physical.parent==W/'resume-003/evidence/objects'
  origin='frozen completed own result'
 elif str(p) in prior['reference_sources']:
  assert prior['reference_sources'][str(p)]==sh
  assert physical.is_relative_to(W/'resume-003/evidence/objects')
  origin='frozen resume003 rebuilt unchanged reference'
 elif physical.is_relative_to(ROOT/'research'):
  raise AssertionError((n,'unexpected new research prerequisite',str(physical)))
 artifacts=sorted(set([physical]+list(physical.parent.glob(physical.name+'.*'))+list(physical.parent.glob(physical.stem+'.ir*'))))
 tracked.update(artifacts)
 provenance[n]=dict(source=str(p),source_sha256=sh,object=str(logical),physical_object=str(physical),object_sha256=oh,origin=origin,artifacts=[str(a) for a in artifacts])
tracked.add(Path(CFG['tool']))
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']:
 for fn in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean']:
  p=d/fn
  if p.is_file():tracked.add(p)
def hashes():return {str(p):sha(p) for p in sorted(tracked)}
before=hashes();save(EV/'hashes-before.json',before)
save(EV/'import-provenance.json',provenance)
save(EV/'source-resolution.json',{n:str(p) for n,p in resolved.items()})
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=':'.join(map(str,[OBJ]+base))
save(EV/'environment.json',dict(tool=CFG['tool'],cwd=CFG['cwd'],LEAN_PATH=env['LEAN_PATH'],development_fallbacks=[]))
runs=[]
for n,p in list(refs.items())+list(own.items()):
 out=OBJ/(n.replace('.','/')+'.olean');out.parent.mkdir(parents=True,exist_ok=True)
 assert not out.exists(),('fresh output already exists',out)
 cmd=[CFG['tool'],'-DmaxHeartbeats=2000000','--root='+str(refroot if n in refs else R),str(p),'-o',str(out)]
 start=time.monotonic();proc=subprocess.run(cmd,cwd=CFG['cwd'],env=env,capture_output=True,text=True)
 log=proc.stdout+proc.stderr;(EV/(n+'.log')).write_text(log)
 row=dict(module=n,command=cmd,source_sha256=sha(p),exit_code=proc.returncode,seconds=round(time.monotonic()-start,3),warnings=log.count('warning:'),diagnostic_bytes=len(log.encode()))
 runs.append(row);save(EV/'runs.json',runs);print(n,proc.returncode,row['warnings'],len(log.encode()),flush=True)
 if proc.returncode:print(log,flush=True);raise SystemExit(proc.returncode)
 assert row['warnings']==0
 if n in NAMES+REFS:assert not log
rows=[]
for line in (EV/(AUDIT+'.log')).read_text().splitlines():
 if not line.startswith('AUDIT\t'):continue
 _,m,n,internal,private,axs=line.split('\t')
 axes=[x.strip() for x in axs.removeprefix('#[').removesuffix(']').split(',') if x.strip()]
 assert set(axes)<={'propext','Classical.choice','Quot.sound'},(n,axes)
 rows.append(dict(module=m,name=n,internal=internal=='true',private=private=='true',axioms=axes))
assert rows and len(rows)==len({r['name'] for r in rows})
assert set(r['module'] for r in rows)==set(NAMES+REFS)
aux=(EV/(CHECK+'.log')).read_text()
assert aux.strip()=='AUDIT_MODULE_DECLARATIONS\t0',aux
save(EV/'all-compiled-declarations-axioms.json',rows)
after=hashes();save(EV/'hashes-after.json',after);assert before==after
freeze={str(p.relative_to(R)):sha(p) for p in own.values()};save(R/'source-sha256.json',freeze)
(R/'source-sha256.txt').write_text(''.join(h+'  '+p+'\n' for p,h in freeze.items()))
counts={n:sum(r['module']==n for r in rows) for n in NAMES+REFS}
result=dict(pass_=True,status='verified',toolchain=subprocess.check_output([CFG['tool'],'--version'],text=True).strip(),model='gpt-6-astra',model_reasoning_effort='ultra',sources=freeze,reference_sources={str(p):sha(p) for p in refs.values()},runs=runs,compiled_declaration_count=len(rows),compiled_counts=counts,own_math_declaration_count=sum(counts[n] for n in NAMES),private_count=sum(r['private'] for r in rows),internal_count=sum(r['internal'] for r in rows),audit_method='native Lean.collectAxioms for EVERY constant owned by every freshly compiled mathematics/reference module, no declaration-name filtering; audit module exports zero declarations',allowed_axioms=['propext','Classical.choice','Quot.sound'],all_own_compiled_declarations_audited=True,all_axioms_allowed=True,whole_sources_rebuilt_from_absent_outputs=True,development_fallbacks=[],resolved_header_count=len(resolved),imported_object_count=len(provenance),frozen_resume003_sources_and_evidence_unchanged=True,tracked_hash_count=len(before),read_only_prerequisites_unchanged=True,old_completed_sources_and_evidence_unchanged=True,same_actual_witnesses_preserved=True,native_boundary_atlas_preserved=True,entire_original_slab_normalization_proved=True,tangent_to_both_original_ends_proved=True,compact_support_proved=True,nonzero_on_entire_original_slab_proved=True,full_original_controls_and_joint_handles_retained=True,local_integral_curve_existence_every_original_point_proved=True,native_uniqueness_including_boundary_proved=True,original_end_and_interior_invariance_proved=True,joint_smooth_dependence_within_each_original_end_proved=True,original_support_trapping_proved=True,full_neighborhood_joint_dependence_proved=False,uniform_local_time_near_boundary_proved=False,boundary_preserving_flow_completeness_proved=False,regular_slab_homeomorphism_proved=False,whole_slab_crossing_proved=False,original_poincare_theorem_complete=False,independent_review=False,recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
result['pass']=result.pop('pass_');save(R/'verification.json',result)
print('PASS',len(rows),counts,flush=True)
