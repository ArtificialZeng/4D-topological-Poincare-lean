"""Fresh native Lean builds and exhaustive per-module collectAxioms audit.
Read-only imported source/object provenance; writes only this task directory.
"""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent; ROOT=W.parents[2]
EV=W/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
CFG=json.loads((W/'environment.json').read_text())
NAMES=['JointHandleSeparation','ActualJointSlabHandles']; AUDIT='NativeAxiomAudit'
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
own={n:W/(n+'.lean') for n in NAMES+[AUDIT]}
for p in own.values():
 assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',clean(p.read_text())),p
# Remove only the task's development prefix; no development-object fallback.
base=[Path(x) for x in CFG['LEAN_PATH'].split(':') if Path(x)!=W/'objects']
assert all(not (d/(n+'.olean')).exists() for d in base for n in own)
search=[W]+list(map(Path,CFG['source_search_paths']))
resolved={}
def visit(n):
 if n in resolved:return
 frag=Path(*n.split('.')).with_suffix('.lean')
 p=next((d/frag for d in search if (d/frag).is_file()),None)
 assert p,('missing source',n)
 resolved[n]=p.resolve()
 for x in imports(p):visit(x)
# Include the audit's native Lean imports as well as the mathematics imports.
for n in own:visit(n)
prior=ROOT/'research/parallel_codex/proper_morse_slab_crossing/evidence'
old=json.loads((prior/'cache-provenance.json').read_text())
slab=json.loads((prior/'verification.json').read_text())
provenance={};tracked={W/'environment.json',W/'verify.py',W/'SPEC.md'}
for n,p in sorted(resolved.items()):
 tracked.add(p)
 if n in own:continue
 frag=Path(*n.split('.')).with_suffix('.olean')
 logical=next((d/frag for d in base if (d/frag).is_file()),None)
 assert logical,('missing object',n)
 physical=logical.resolve()
 source_hash=sha(p);object_hash=sha(physical)
 origin='native project/toolchain'
 if physical.is_relative_to(ROOT/'research'):
  if n in old:
   expected=old[n]
   assert expected['source']==str(p.relative_to(ROOT)) and expected['source_sha256']==source_hash,(n,'source mismatch')
   assert (ROOT/expected['physical_path']).resolve()==physical and expected['sha256']==object_hash,(n,'object mismatch')
   origin='frozen prerequisite recorded by prior slab-crossing gate'
  else:
   assert str(p.relative_to(ROOT)) in slab['sources'],(n,'unexpected research source')
   assert slab['sources'][str(p.relative_to(ROOT))]==source_hash
   assert logical.parent==prior/'objects'
   origin='frozen slab-crossing source and author-gate object'
 tracked.add(physical)
 # Also track the private/server/native companion files actually associated with each object.
 artifacts=sorted(set([physical]+list(physical.parent.glob(physical.name+'.*'))+list(physical.parent.glob(physical.stem+'.ir*'))))
 tracked.update(artifacts)
 provenance[n]=dict(source=str(p),source_sha256=source_hash,object=str(logical),physical_object=str(physical),object_sha256=object_hash,origin=origin,artifacts=[str(x) for x in artifacts])
save(EV/'import-provenance.json',provenance)
save(EV/'source-resolution.json',{n:str(p) for n,p in resolved.items()})
tracked.add(Path(CFG['tool']));tracked.add(prior/'verification.json');tracked.add(prior/'cache-provenance.json')
# Only explicit native build configuration files, never a recursive repository scan.
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']:
 for fn in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean']:
  p=d/fn
  if p.is_file():tracked.add(p)
def hashes():return {str(p):sha(p) for p in sorted(tracked)}
before=hashes();save(EV/'hashes-before.json',before)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=':'.join(map(str,[OBJ]+base))
save(EV/'environment.json',dict(tool=CFG['tool'],cwd=CFG['cwd'],LEAN_PATH=env['LEAN_PATH'],development_fallbacks=[]))
runs=[]
for n,p in own.items():
 out=OBJ/(n+'.olean')
 assert not out.exists(),('fresh output already exists',out)
 cmd=[CFG['tool'],'-DmaxHeartbeats=2000000','--root='+str(W),str(p),'-o',str(out)]
 start=time.monotonic();proc=subprocess.run(cmd,cwd=CFG['cwd'],env=env,capture_output=True,text=True)
 log=proc.stdout+proc.stderr;(EV/(n+'.log')).write_text(log)
 row=dict(module=n,command=cmd,exit_code=proc.returncode,seconds=round(time.monotonic()-start,3),warnings=log.count('warning:'),diagnostic_bytes=len(log.encode()))
 runs.append(row);save(EV/'runs.json',runs);print(n,proc.returncode,row['warnings'],len(log.encode()),flush=True)
 if proc.returncode:print(log,flush=True);raise SystemExit(proc.returncode)
 assert row['warnings']==0
 if n in NAMES:assert not log
rows=[]
for line in (EV/(AUDIT+'.log')).read_text().splitlines():
 if not line.startswith('AUDIT\t'):continue
 _,m,n,internal,private,axs=line.split('\t')
 axes=[x.strip() for x in axs.removeprefix('#[').removesuffix(']').split(',') if x.strip()]
 assert set(axes)<={'propext','Classical.choice','Quot.sound'},(n,axes)
 rows.append(dict(module=m,name=n,internal=internal=='true',private=private=='true',axioms=axes))
assert rows and len(rows)==len({r['name'] for r in rows})
assert set(r['module'] for r in rows)==set(NAMES)
save(EV/'all-compiled-declarations-axioms.json',rows)
after=hashes();save(EV/'hashes-after.json',after);assert before==after
freeze={str(p.relative_to(W)):sha(p) for p in own.values()};save(W/'source-sha256.json',freeze)
(W/'source-sha256.txt').write_text(''.join(h+'  '+p+'\n' for p,h in freeze.items()))
counts={n:sum(r['module']==n for r in rows) for n in NAMES}
result=dict(pass_=True,status='verified',toolchain=subprocess.check_output([CFG['tool'],'--version'],text=True).strip(),model='gpt-6-astra',model_reasoning_effort='ultra',sources=freeze,runs=runs,compiled_declaration_count=len(rows),compiled_counts=counts,private_count=sum(r['private'] for r in rows),internal_count=sum(r['internal'] for r in rows),audit_method='native Lean.collectAxioms for every imported constant whose owning module is an own mathematics module; no name filtering',allowed_axioms=['propext','Classical.choice','Quot.sound'],all_own_compiled_declarations_audited=True,all_axioms_allowed=True,whole_sources_rebuilt_from_absent_outputs=True,development_fallbacks=[],resolved_header_count=len(resolved),imported_object_count=len(provenance),tracked_hash_count=len(before),read_only_prerequisites_unchanged=True,same_actual_witness_preserved=True,joint_interior_end_separation_proved=True,uniform_scale_proved=True,full_attaching_equations_preserved=True,whole_slab_crossing_proved=False,original_poincare_theorem_complete=False,independent_review=False,recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
result['pass']=result.pop('pass_');save(W/'verification.json',result)
print('PASS',len(rows),counts,flush=True)
