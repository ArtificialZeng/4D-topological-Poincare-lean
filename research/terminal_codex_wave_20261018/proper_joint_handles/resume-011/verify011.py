"""Fresh official own-source gate against the exact root-accepted nonauthor010 loader.
No previous declaration recensus or library rebuild. Writes only resume-011.
"""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess,time
R=Path(__file__).resolve().parent;W=R.parent;ROOT=R.parents[3];OLD=W/'resume-010';PEER=W.parent/'parametric_compactification/resume-018'
EV=R/'evidence';OBJ=EV/'objects'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
def save(p,x):Path(p).write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
accept=PEER/'root-acceptance.json'
assert accept.is_file(),'Final gate waits for NONAUTHOR ROOT_ACCEPTED010'
a=read(accept);assert a['status']=='ROOT_ACCEPTED'
for key,fn in [('verification_sha256','verification.json'),('report_sha256','REPORT.md')]:assert sha(PEER/fn)==a[key]
freeze=PEER/('FINAL_REVIEW_FREEZE.json' if (PEER/'FINAL_REVIEW_FREEZE.json').exists() else 'FINAL_FREEZE.json')
assert sha(freeze)==a['final_freeze_sha256']
assert not OBJ.exists(),'Fresh own objects prefix must initially be absent'
EV.mkdir(exist_ok=True);OBJ.mkdir()
cfg=read(R/'environment.json');names=read(R/'source-order.json');AUDIT='NativeFiniteAttachmentAxiomAudit';CHECK='NativeFiniteAttachmentAuditCheck';own={n:R/(n+'.lean') for n in names+[AUDIT,CHECK]}
assert set(R.glob('*.lean'))==set(own.values())
base=[Path(x) for x in cfg['LEAN_PATH'].split(':') if Path(x)!=R/'objects']
assert base[0]==PEER/'objects'
assert not any(str(W/('resume-%03d'%i)) in str(p) for i in range(3,11) for p in base)
assert all(not (d/(n+'.olean')).exists() for d in base for n in own)
prior=read(PEER/'evidence/actual-loader-provenance.json')
prior={n:d for n,d in prior.items() if n not in ['NativeClusterAxiomAudit','NativeClusterAuditCheck']}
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
 out=[];prelude=False
 for raw in clean(p.read_text()).splitlines():
  line=raw.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out+=m[1].split()
 if not prelude and 'Init' not in out:out.insert(0,'Init')
 return out
for p in own.values():assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|partial|implemented_by)\b',clean(p.read_text())),p
resolved={};headers={}
def visit(n):
 if n in resolved:return
 if n in own:p=own[n]
 else:
  assert n in prior,('Source absent from accepted native loader',n)
  p=ROOT/prior[n]['source'];assert sha(p)==prior[n]['source_sha256']
 resolved[n]=p.resolve();headers[n]=imports(p)
 for j in headers[n]:visit(j)
for n in own:visit(n)
assert set(resolved)-set(own)==set(prior)
tracked=set(own.values())|{R/'environment.json',R/'verify011.py',R/'SPEC.md',R/'source-order.json',R/'reference-order.json',R/'supplier-signature-comparison.json',accept,freeze,PEER/'verification.json',PEER/'REPORT.md',PEER/'evidence/actual-loader-provenance.json',PEER/'evidence/environment.json',Path(cfg['tool'])}
oldfreeze=read(OLD/'final-freeze.json')['sha256'];tracked.add(OLD/'final-freeze.json')
for fn,h in oldfreeze.items():
 p=OLD/fn;assert sha(p)==h,('Frozen010 changed',fn);tracked.add(p)
provenance={}
for n,d in prior.items():
 p=resolved[n];frag=Path(*n.split('.')).with_suffix('.olean');selected=next((x/frag for x in base if (x/frag).is_file()),None)
 assert selected and str(selected)==d['selected_path'] and str(selected.resolve())==d['physical_object'] and sha(selected)==d['sha256'],('Accepted loader pair differs',n)
 obj=selected.resolve();family=set([obj]+list(obj.parent.glob(obj.name+'.*'))+list(obj.parent.glob(obj.stem+'.ir*')))
 tracked.add(p);tracked.update(family)
 provenance[n]=dict(source=str(p),source_sha256=sha(p),object=str(selected),physical_object=str(obj),object_sha256=sha(obj),origin='exact ROOT_ACCEPTED nonauthor018 native loader pair',artifacts=[str(x) for x in sorted(family)])
for p in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']:
 for fn in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean']:
  if (p/fn).is_file():tracked.add(p/fn)
def hashes():return {str(p):sha(p) for p in sorted(tracked)}
print('Hashing exact reused source/object closure and frozen010',len(tracked),flush=True)
before=hashes();save(EV/'hashes-before.json',before);save(EV/'import-provenance.json',provenance);save(EV/'source-resolution.json',{n:str(p) for n,p in resolved.items()});save(EV/'real-headers.json',headers)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=':'.join(map(str,[OBJ]+base));save(EV/'environment.json',dict(tool=cfg['tool'],cwd=cfg['cwd'],LEAN_PATH=env['LEAN_PATH'],development_fallbacks=[]))
runs=[]
for n,p in own.items():
 out=OBJ/(n+'.olean');assert not out.exists()
 cmd=[cfg['tool'],'-DmaxHeartbeats=4000000','--root='+str(R),str(p),'-o',str(out)]
 start=time.monotonic();q=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True);log=q.stdout+q.stderr;(EV/(n+'.log')).write_text(log)
 row=dict(module=n,command=cmd,source_sha256=sha(p),exit_code=q.returncode,seconds=round(time.monotonic()-start,3),warnings=log.count('warning:'),diagnostic_bytes=len(log.encode()));runs.append(row);save(EV/'runs.json',runs);print(n,q.returncode,row['warnings'],len(log.encode()),flush=True)
 assert q.returncode==0,log
 assert row['warnings']==0
 if n in names:assert not log
rows=[];loaders={}
for line in (EV/(AUDIT+'.log')).read_text().splitlines():
 if line.startswith('LOADER\t'):
  _,n,p=line.split('\t');loaders[n]=p
 if line.startswith('AUDIT\t'):
  _,m,n,internal,private,axes=line.split('\t');axes=[x.strip() for x in axes.removeprefix('#[').removesuffix(']').split(',') if x.strip()];assert set(axes)<={'propext','Classical.choice','Quot.sound'}
  rows.append(dict(module=m,name=n,internal=internal=='true',private=private=='true',axioms=axes,is_axiom=False,is_unsafe=False,is_partial=False,implemented_by=False))
assert rows and len(rows)==len({d['name'] for d in rows}) and set(d['module'] for d in rows)==set(names)
assert set(loaders)==set(prior)|set(names)
loader={}
for n,p in loaders.items():
 actual=Path(p).resolve();expected=Path(prior[n]['physical_object']) if n in prior else OBJ/(n+'.olean');assert actual==expected.resolve() and not actual.is_relative_to(R/'objects')
 loader[n]=dict(loader_path=p,physical_object=str(actual),object_sha256=sha(actual),source=str(resolved[n]),source_sha256=sha(resolved[n]))
save(EV/'actual-loader-provenance.json',loader);save(EV/'all-compiled-declarations-axioms.json',rows)
assert (EV/(CHECK+'.log')).read_text().strip()=='AUDIT_MODULE_DECLARATIONS\t0'
print('Rechecking fixed inputs',flush=True);after=hashes();save(EV/'hashes-after.json',after);assert before==after
sourcehash={p.name:sha(p) for p in own.values()};save(R/'source-sha256.json',sourcehash);(R/'source-sha256.txt').write_text(''.join(h+'  '+n+'\n' for n,h in sourcehash.items()))
counts={n:sum(d['module']==n for d in rows) for n in names}
save(R/'verification.json',dict(status='AUTHOR_GATE_COMPLETE_PENDING_HANDOFF',toolchain=subprocess.check_output([cfg['tool'],'--version'],text=True).strip(),model='gpt-6-astra',model_reasoning_effort='ultra',sources=sourcehash,runs=runs,compiled_declaration_count=len(rows),compiled_counts=counts,own_math_declaration_count=len(rows),private_count=sum(d['private'] for d in rows),internal_count=sum(d['internal'] for d in rows),allowed_axioms=['propext','Classical.choice','Quot.sound'],all_own_compiled_declarations_audited=True,all_axioms_allowed=True,strict_native_safety_passed=True,audit_method='Native getEnv.setExporting false real ownership, every private/generated constant, recursive collectAxioms, isAxiom/isUnsafe/isPartial/getImplementedBy; actual findOLean and source headers',whole_sources_rebuilt_from_absent_outputs=True,actual_loader_paths_verified=True,development_fallbacks=[],resolved_header_count=len(resolved),imported_object_count=len(prior),actual_loader_module_count=len(loaders),tracked_hash_count=len(before),read_only_prerequisites_unchanged=True,frozen010_author_files_unchanged=len(oldfreeze),root_accepted_resume010_dependency=str(accept),accepted_peer010_object_prefix=str(PEER/'objects'),no_author003_through010_object_prefix=True,old_libraries_rebuilt=False,old_declarations_reaudited=False,finite_original_lower_handle_sigma_adjunction_to_aggregate_rounding_constructed=True,complete_shared_value_interior_cluster_handle_crossing_proved=True,entire_original_upper_target=True,actual_simultaneous_lower_full_cell_seam_continuity_bijectivity_and_protected_preimages=True,separate_original_ends_and_deep_fixing_proved=True,original_all_witness_consumer_compiled=True,global_distinct_critical_values_assumed=False,end_critical_crossing_proved=False,arbitrary_multivalue_band_composition_proved=False,original_poincare_theorem_complete=False,independent_review=False,recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat()))
print('AUTHOR_VERIFIED',len(rows),counts,flush=True)
