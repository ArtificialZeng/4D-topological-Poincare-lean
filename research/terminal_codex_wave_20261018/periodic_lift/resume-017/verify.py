"""Independent Casson010 fresh6 gate; selective ROOT_ACCEPTED008 proof reuse.
No old proof compilation/axiom recensus and no unselected manifest-tree hashing.
Adapted mechanical receipt/ownership plumbing from resume016 and author verify010.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time,traceback
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
A=R.parent.parent/'casson_whitehead_geometry/resume-010'
P=R.parent.parent/'proper_flow_review/resume-004'
EV=R/'evidence';OBJ=R/'objects'
MODS=['ClaspRayCircle','ClaspSourceAmbient','ClaspSourceBands','ClaspSourceBoundary','ClaspSourceFoot','Audit010']
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
def full(p,base=ROOT):
 p=Path(p)
 return p if p.is_absolute() else ROOT/p if str(p).startswith(('research/','stable435/','toolchains/')) else base/p
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def progress(s,**kw):
 d=load(R/'progress.json');d.update(status='INDEPENDENT_FRESH6_RUNNING',milestone=s,updated_utc=datetime.now(timezone.utc).isoformat(),**kw)
 (R/'progress.json').write_text(json.dumps(d,indent=2)+'\n')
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
 out=[];pre=False
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out.extend(m[1].split())
 if not pre and 'Init' not in out:out.insert(0,'Init')
 return out
def src_record(p):
 ls=p.read_text().splitlines(keepends=True)
 last=max([i+1 for i,s in enumerate(ls) if re.match(r'\s*(?:(?:public|private|meta)\s+)*import\s+',s)] or [0])
 return dict(source=rel(p),physical_source=str(p.resolve()),sha256=sha(p),
  import_header_lines=last,import_header_sha256=hashlib.sha256(''.join(ls[:last]).encode()).hexdigest())
def obj_record(p):
 physical=p.resolve()
 with physical.open('rb') as f:head=f.read(4096)
 return dict(selected_path=str(p),physical_object=str(physical),sha256=sha(physical),bytes=physical.stat().st_size,
  binary_header_prefix_bytes=len(head),binary_header_prefix_sha256=hashlib.sha256(head).hexdigest())
assert not EV.exists() and not OBJ.exists()
sf=load(R/'SOURCE_FREEZE.json');fixed=load(R/'author-before.json');prior=load(R/'prior-receipt-before.json')
assert all(sha(full(n))==h for n,h in (fixed|prior).items())
assert sha(A/'artifact-sha256.json')==sf['author_manifest_sha256']
controls={R/'SOURCE_FREEZE.json',R/'author-before.json',R/'prior-receipt-before.json',R/'prepare.py',Path(__file__).resolve(),R/'prerequisite-authorship.json'}
controls.update(full(n) for n in fixed|prior)
receipt=load(P/'root-acceptance.json');assert receipt['status']=='ROOT_ACCEPTED'
for n,k in [('verification.json','verification_sha256'),('REPORT.md','report_sha256'),('FINAL_REVIEW_FREEZE.json','final_freeze_sha256')]:
 assert sha(P/n)==receipt[k];controls.add(P/n)
controls.add(P/'root-acceptance.json')
inventory=load(P/'FINAL_REVIEW_FREEZE.json')['artifacts']
def accepted_control(p):
 hits=[h['sha256'] if isinstance(h,dict) else h for n,h in inventory.items() if full(n,P).resolve()==p.resolve()]
 assert sha(p) in hits,('Unbound accepted control',str(p));controls.add(p)
for n in ['evidence/actual-loader-provenance.json','evidence/source-resolution.json','evidence/hashes-before.json','evidence/hashes-after.json','evidence/environment.json','evidence/accepted-receipts.json']:
 accepted_control(P/n)
assert load(P/'evidence/hashes-before.json')==load(P/'evidence/hashes-after.json')
old_loader=load(P/'evidence/actual-loader-provenance.json');old_headers=load(P/'evidence/source-resolution.json')
assert set(old_loader)==set(old_headers)
bank={str(full(n).resolve()):h for n,h in load(P/'evidence/hashes-after.json').items()}
for n,h in inventory.items():bank[str(full(n,P).resolve())]=h['sha256'] if isinstance(h,dict) else h
sources={m:Path(d['source']).resolve() for m,d in old_headers.items()}
for m in MODS:
 p=A/(m+'.lean');assert sha(p)==sf['sources'][m]['sha256'];sources[m]=p
 assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',clean(p.read_text()))
assert set(A.glob('*.lean'))=={sources[m] for m in MODS}
resolved={};edges={}
def visit(m):
 if m in resolved:return
 p=sources[m];resolved[m]=p;edges[m]=imports(p)
 if m not in MODS:assert edges[m]==old_headers[m]['imports'],('Real accepted header mismatch',m,edges[m],old_headers[m]['imports'])
 for d in edges[m]:visit(d)
for m in MODS:visit(m)
cfg=load(P/'evidence/environment.json');TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
assert TOOL==ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
assert CWD==ROOT/'stable435/formal'
base=list(map(Path,cfg['LEAN_PATH'].split(':')))
assert all(not p.is_relative_to(A) for p in base)
assert all('casson_whitehead_geometry' not in str(p) for p in base)
assert all(not (p/(m+'.olean')).exists() for p in base for m in MODS)
assert not any('resume-006' in str(p) and 'proper_flow_review' in str(p) for p in base)
matched={};tracked=controls|set(resolved.values())|{TOOL}
for m,p in resolved.items():
 if m in MODS:continue
 frag=Path(*m.split('.')).with_suffix('.olean');selected=next((d/frag for d in base if (d/frag).is_file()),None)
 assert selected,('Missing selected prerequisite',m)
 record=obj_record(selected);old=old_loader[m];s=src_record(p)
 assert record['physical_object']==old['physical_object'] and record['sha256']==old['sha256'],('Accepted object changed',m)
 assert s['sha256']==old['source_sha256']==old_headers[m]['sha256']==bank.get(str(p)),('Accepted source changed',m)
 assert bank.get(record['physical_object'])==record['sha256'],('Unbound accepted olean',m)
 family={selected,*selected.parent.glob(selected.name+'.*'),*selected.parent.glob(selected.stem+'.ir*'),*selected.parent.glob(selected.stem+'.ilean')}
 artifacts={}
 for q in family:
  if not q.is_file():continue
  physical=q.resolve();h=sha(physical)
  assert bank.get(str(physical))==h,('Unaccepted selected artifact',m,str(q))
  artifacts[rel(physical)]=h;tracked.add(physical)
 record.update(source=s,imports=edges[m],artifacts=artifacts,accepted_by=rel(P))
 matched[m]=record
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',*[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]]:
 for n in ['lean-toolchain','lakefile.lean','lakefile.toml','lake-manifest.json']:
  if (d/n).is_file():tracked.add((d/n).resolve())
EV.mkdir();OBJ.mkdir();assert not list(OBJ.iterdir())
env=os.environ.copy()
for n in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(n,None)
env['LEAN_PATH']=':'.join(map(str,[OBJ,*base]))
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=env['LEAN_PATH'],own_prefix_initially_absent_and_empty=True,
 accepted_peer_environment_sha256=sha(P/'evidence/environment.json'),author_target_fallback=False,resume009_imported=False,
 prior_libraries_rebuilt=False,prior_declarations_recensused=False,unselected_artifacts_rehashed=False))
save('real-headers.json',{m:dict(**src_record(p),imports=edges[m]) for m,p in resolved.items()})
save('accepted-prerequisite-pairs.json',matched)
save('accepted-receipt.json',dict(peer=rel(P),status=receipt['status'],root_receipt_sha256=sha(P/'root-acceptance.json'),
 verification_sha256=receipt['verification_sha256'],report_sha256=receipt['report_sha256'],final_freeze_sha256=receipt['final_freeze_sha256'],
 unselected_accepted_modules=sorted(set(old_headers)-set(matched))))
tracked.add(EV/'environment.json')
loader='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
deps=list(dict.fromkeys(d for m in MODS for d in edges[m] if d not in MODS))
loader_input=EV/'prior-loader.input';loader_input.write_text(''.join('import '+m+'\n' for m in deps)+loader)
audit=EV/'all-owned.input';audit.write_text(''.join('import '+m+'\n' for m in MODS)+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`ClaspRayCircle, `ClaspSourceAmbient, `ClaspSourceBands, `ClaspSourceBoundary, `ClaspSourceFoot, `Audit010]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts := targets.map (fun _ => 0)
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let owner := env.header.moduleNames[idx.toNat]!
      if let some slot := targets.idxOf? owner then
        let impl := (Lean.Compiler.getImplementedBy? env n).isSome
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || impl then throwError "Rejected {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Disallowed axioms {n}: {axs}"
        counts := counts.modify slot (·+1)
        liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ci.isAxiom}\t{ci.isUnsafe}\t{ci.isPartial}\t{impl}\t{axs.toList}"
  for i in [:targets.size] do liftIO <| IO.println s!"OWNER\t{targets[i]!}\t{counts[i]!}"
''')
consumers=['boundaryMap','boundaryMap_originalBand','ballMap_originalFoot','ballMap_actual_finite_generator','cutMap_local_generator','footCoordinates','normalizedFoot_common_parameters','normalized_band_foot_cover']
sig=EV/'signature.input';sig.write_text('import ClaspSourceFoot\n'+''.join('#check @Poincare4D.ClaspSourcePlacement.'+m+'\n' for m in consumers))
tracked.update([loader_input,audit,sig]);snapshot=lambda:{rel(p):sha(p) for p in sorted(tracked)}
print('Selected exact accepted pairs',len(matched),'fixed input files',len(tracked),flush=True)
before=snapshot();save('hashes-before.json',before)
progress('Selected ROOT_ACCEPTED008 physical source/object closure locked. Fresh six whole sources and independent module census starting.',fresh_compile_started=True)
runs=[]
def run(stage,p,output=None,native_main=False):
 cmd=[str(TOOL),'-DautoImplicit=false']
 if output:
  assert not output.exists();cmd+=['--root='+str(A),str(p),'-o',str(output)];data=None
 elif native_main:cmd+=['--root='+str(A),'--run',str(p)];data=None
 else:cmd+=['--stdin'];data=p.read_text()
 t=time.monotonic();q=subprocess.run(cmd,input=data,cwd=CWD,env=env,capture_output=True,text=True)
 log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
 d=dict(stage=stage,command=cmd,exit_code=q.returncode,warning_count=log.count('warning:'),output_bytes=len(log.encode()),seconds=time.monotonic()-t)
 if output and output.exists():d.update(source=rel(p),source_sha256=sha(p),object=rel(output),object_sha256=sha(output),initially_absent=True)
 else:d.update(input_sha256=sha(p),reader_emits_no_object=True)
 runs.append(d);save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
 assert q.returncode==0 and not d['warning_count'] and 'error:' not in log,log[-14000:]
 if output:assert log==''
 return log
def loads(log):
 out={}
 for line in log.splitlines():
  if line.startswith('LOAD\t'):
   _,m,p=line.split('\t');assert m not in out;out[m]=obj_record(Path(p))
 return out
try:
 old=loads(run('prior-loader',loader_input));assert set(old)==set(matched)
 for m,d in old.items():assert all(d[k]==matched[m][k] for k in d)
 save('prior-loader.json',old)
 fresh={};am=load(A/'artifact-sha256.json')
 for m in MODS:
  out=OBJ/(m+'.olean');run(m,resolved[m],out);assert not out.is_symlink()
  assert sha(out)==sha(A/'objects-final'/(m+'.olean'))==am['objects-final/'+m+'.olean']
  artifacts={rel(q):sha(q) for q in OBJ.glob(m+'.*') if q.is_file()}
  fresh[m]=dict(source=src_record(resolved[m]),object=obj_record(out),artifacts=artifacts,equals_author_final_object=True)
  progress('Whole source freshly compiled without diagnostics: '+m,compiled_source_count=len(fresh))
 save('fresh-object-identities.json',fresh)
 log=run('all-owned',audit);actual=loads(log);assert set(actual)==set(resolved)
 for m,d in old.items():assert actual[m]==d
 for m in MODS:assert actual[m]['selected_path']==actual[m]['physical_object']==str(OBJ/(m+'.olean'))
 rows=[];owners={}
 for line in log.splitlines():
  if line.startswith('DECL\t'):
   _,m,n,internal,private,ax,u,partial,impl,a=line.split('\t');assert ax==u==partial==impl=='false'
   axs=[s.strip() for s in a.strip('[]').split(',') if s.strip()];assert set(axs)<={'propext','Classical.choice','Quot.sound'}
   rows.append(dict(module=m,name=n,internal=internal=='true',private=private=='true',own_axiom=False,unsafe=False,partial=False,implemented_by=False,axioms=axs))
  elif line.startswith('OWNER\t'):
   _,m,c=line.split('\t');owners[m]=int(c)
 assert len(rows)==len({d['name'] for d in rows})==sum(owners.values()) and set(owners)==set(MODS)
 assert all(owners[m]==sum(d['module']==m for d in rows) for m in MODS)
 author_rows=load(A/'evidence/final/compiled-declarations.json')
 key=lambda d:(d['module'],d['name'],d['internal'],d['private'],tuple(sorted(d['axioms'])))
 assert sorted(map(key,rows))==sorted(map(key,author_rows))
 assert any(d['module']=='Audit010' and d['name']=='main' for d in rows)
 save('compiled-declarations.json',rows);save('module-census.json',owners);save('actual-loader.json',actual)
 native=run('author-auditor-independent-run',A/'Audit010.lean',native_main=True)
 assert loads(native)==actual
 nrows=[x for x in native.splitlines() if x.startswith('DECL\t')]
 assert sorted(nrows)==sorted(x for x in log.splitlines() if x.startswith('DECL\t'))
 run('signature',sig)
 after=snapshot();save('hashes-after.json',after);assert before==after
 for label,items in [('author',fixed),('prior-receipt',prior)]:
  current={n:sha(full(n)) for n in items};assert current==items
  (R/(label+'-after.json')).write_text(json.dumps(current,indent=2)+'\n')
 version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
 assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
 save('native-verification.json',dict(status='INDEPENDENT_FRESH6_NATIVE_PASS_REPORT_PENDING',model='gpt-6.1-sol',model_reasoning_effort='max',
  toolchain=version,fresh_whole_sources=6,source_order=MODS,all_owned=len(rows),mathematical=sum(d['module']!='Audit010' for d in rows),auditor=sum(d['module']=='Audit010' for d in rows),
  module_census=owners,private_count=sum(d['private'] for d in rows),internal_count=sum(d['internal'] for d in rows),private_or_internal_count=sum(d['private'] or d['internal'] for d in rows),
  actual_axioms=sorted({a for d in rows for a in d['axioms']}),std3=True,strict_native_safety=True,setExporting_false=True,
  all_owned_private_generated_public_auditor_checked=True,all_native_names_match_author=True,author_auditor_reexecuted_against_fresh_objects=True,
  actual_loader_count=len(actual),real_source_headers=len(resolved),accepted_prerequisite_pairs=len(matched),
  excluded_old_accepted_modules=sorted(set(old_headers)-set(matched)),all_selected_physical_source_object_pairs_matched=True,
  binary_header_method='First min(4096,size) bytes plus full SHA for each selected olean; companion presence/hash does not assert loading',
  tracked_hash_count=len(before),before_after_unchanged=True,author_fixed_files_preserved=len(fixed),prior_receipt_controls_preserved=len(prior),
  author_target_fallback=False,resume009_imported=False,old_proofs_rebuilt=False,old_declarations_recensused=False,unselected_manifest_trees_rehashed=False,
  reviewer_compiled_helper_objects=0,reader_only_scripts_no_declaration_definitions=True,whole_sources_zero_diagnostics=True,
  all_fresh_objects_equal_author_final=True,runs=runs,root_acceptance_claimed=False,original_poincare_complete=False))
 progress('Fresh6/all-owned independent census/std3/safety passed; final semantic report and immutable envelope next.',all_owned=len(rows),actual_loader_count=len(actual))
 print('INDEPENDENT FRESH6 PASS',len(rows),len(actual),len(before),flush=True)
except Exception:
 save('failed-gate.json',dict(status='FAILED',runs=runs,error=traceback.format_exc()));raise
