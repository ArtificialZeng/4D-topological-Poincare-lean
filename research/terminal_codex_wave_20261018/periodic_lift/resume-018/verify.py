"""Independent fresh2 actual initial collar patch gate.
Reuse exact ROOT_ACCEPTED J/q/016 physical proof closure; no old rebuild/recensus.
No copied native cache or author-controlled target fallback; existing prefixes reused.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time,traceback
R=Path(__file__).resolve().parent;ROOT=R.parents[3];A=ROOT/'research/parallel_codex/lashof_initial_collar_patch'
EV=R/'evidence';OBJ=R/'objects';MODS=['SampleCollarRegions','InitialCollarPatch']
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text());rel=lambda p:str(Path(p).relative_to(ROOT))
def full(p,base=ROOT):
 p=Path(p)
 return p if p.is_absolute() else ROOT/p if str(p).startswith(('research/','stable435/','toolchains/')) else base/p

def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def progress(s,**kw):
 p=load(R/'progress.json');p.update(status='INDEPENDENT_FRESH2_RUNNING',milestone=s,updated_utc=datetime.now(timezone.utc).isoformat(),**kw);(R/'progress.json').write_text(json.dumps(p,indent=2)+'\n')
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

def object_record(p):
 p=Path(p);q=p.resolve()
 with q.open('rb') as f:header=f.read(4096)
 return dict(selected_path=str(p),physical_object=str(q),sha256=sha(q),bytes=q.stat().st_size,
  binary_header_prefix_bytes=len(header),binary_header_prefix_sha256=hashlib.sha256(header).hexdigest())
assert not EV.exists() and not OBJ.exists()
sf=load(R/'SOURCE_FREEZE.json');assert sha(A/'FINAL_FREEZE.json')==sf['author_final_freeze_sha256']
fixed=load(R/'author-before.json');prior=load(R/'prior-receipt-before.json');assert all(sha(full(n))==h for n,h in (fixed|prior).items())
controls={R/'SOURCE_FREEZE.json',R/'author-before.json',R/'prior-receipt-before.json',R/'prepare.py',R/'prepare-first.py',R/'prepare-first-failure.json',R/'MATHEMATICAL_REVIEW.json',R/'prerequisite-authorship.json',R/'semantic-reference-lock.json',Path(__file__).resolve()}
controls.update(full(n) for n in fixed|prior)
def pack(peer):
 receipt=load(peer/'root-acceptance.json');assert receipt['status']=='ROOT_ACCEPTED'
 vf=next(peer/n for n in ['verification.json','evidence/verification.json'] if (peer/n).is_file() and sha(peer/n)==receipt['verification_sha256'])
 ff=next(peer/n for n in ['FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json'] if (peer/n).is_file() and sha(peer/n)==receipt['final_freeze_sha256'])
 assert sha(peer/'REPORT.md')==receipt['report_sha256'];f=load(ff);inventory=f.get('files',f.get('artifacts'))
 def bind(p):
  matches=[h['sha256'] if isinstance(h,dict) else h for n,h in inventory.items() if full(n,peer).resolve()==p.resolve()]
  assert sha(p) in matches,('Unbound root-accepted metadata',str(p));controls.add(p)
 lp=peer/'evidence/actual-loader.json';hp=next(peer/'evidence'/n for n in ['real-headers.json','headers.json'] if (peer/'evidence'/n).is_file())
 bp=peer/'evidence/hashes-before.json';ap=peer/'evidence/hashes-after.json'
 for p in [lp,hp,bp,ap]:bind(p)
 assert load(bp)==load(ap)
 bank={str(full(n).resolve()):h for n,h in load(ap).items()}
 for n,h in inventory.items():bank[str(full(n,peer).resolve())]=h['sha256'] if isinstance(h,dict) else h
 lock=peer/'INPUT_LOCK.json'
 if lock.is_file():
  bind(lock)
  for d in load(lock).get('approved_modules',{}).values():
   for n,h in d.get('artifacts',d.get('accepted_artifacts',{})).items():
    key=str(full(n).resolve());assert key not in bank or bank[key]==h;bank[key]=h
 controls.update([peer/'root-acceptance.json',peer/'REPORT.md',vf,ff])
 return dict(path=peer,receipt=receipt,loader=load(lp),headers=load(hp),bank=bank,freeze_sha256=sha(ff),receipt_sha256=sha(peer/'root-acceptance.json'))
peers=[pack(ROOT/'research/parallel_codex/lashof_initial_collar_extension/independent-review'),pack(ROOT/'research/parallel_codex/lashof_vertical_coordinates/independent-review'),pack(R.parent/'resume-016')]
sources={};candidates={}
for peer in peers:
 for m,d in peer['headers'].items():
  s=full(d['source'] if isinstance(d,dict) else d).resolve()
  assert m not in sources or sources[m]==s,('Conflicting accepted source',m);sources[m]=s
  old=peer['loader'][m];q=Path(old.get('physical_object',old.get('resolved_path',old['selected_path']))).resolve()
  candidates.setdefault(m,[]).append((peer,q,old['sha256']))
for m in MODS:
 p=A/(m+'.lean');assert sha(p)==sf['sources'][m]['sha256'];sources[m]=p
 assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',clean(p.read_text()))
assert set(A.glob('*.lean'))=={sources[m] for m in MODS}
resolved={};edges={}
def visit(m):
 if m in resolved:return
 p=sources[m];resolved[m]=p;edges[m]=imports(p)
 if m not in MODS:
  for peer,_,_ in candidates[m]:
   d=peer['headers'][m]
   if isinstance(d,dict) and 'imports' in d:assert edges[m]==d['imports'],('Accepted real header mismatch',m,str(peer['path']))
 for d in edges[m]:visit(d)
for m in MODS:visit(m)
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';CWD=ROOT/'stable435/formal'
# Explicit accepted producers first, then reuse accepted J's existing namespace overlay.
J=peers[0]['path'];Q=peers[1]['path'];cfg=load(J/'evidence/environment.json');controls.add(J/'evidence/environment.json')
assert str(TOOL)==cfg['tool'] and str(CWD)==cfg['cwd']
base=[J/'evidence/objects',Q/'evidence/objects',R.parent/'resume-016/objects',*map(Path,cfg['LEAN_PATH'].split(':'))]
# Add existing physical prefixes only when the J closure did not already supply a module.
for m in resolved:
 if m in MODS:continue
 q=candidates[m][0][1];prefix=q
 for _ in m.split('.'):prefix=prefix.parent
 base.append(prefix)
base=list(dict.fromkeys(base))
assert all(p.is_dir() and not p.is_relative_to(A) and 'development' not in str(p) for p in base)
assert all(not (p/(m+'.olean')).exists() for p in base for m in MODS)
matched={};tracked=controls|set(resolved.values())|{TOOL}
for m,p in resolved.items():
 if m in MODS:continue
 frag=Path(*m.split('.')).with_suffix('.olean');selected=next((d/frag for d in base if (d/frag).is_file()),None);assert selected,('No accepted object',m)
 record=object_record(selected);sh=sha(p)
 valid=[peer for peer,q,h in candidates[m] if str(q)==record['physical_object'] and h==record['sha256'] and peer['bank'].get(str(p))==sh]
 assert valid,('No exact accepted physical source/object pair',m,record['physical_object'])
 family={selected.resolve(),*selected.resolve().parent.glob(selected.name+'.*'),*selected.resolve().parent.glob(selected.stem+'.ir*'),*selected.resolve().parent.glob(selected.stem+'.ilean')}
 artifacts={}
 for q in family:
  if not q.is_file():continue
  q=q.resolve();h=sha(q);assert any(peer['bank'].get(str(q))==h for peer in valid),('Unaccepted selected artifact',m,str(q));artifacts[rel(q)]=h;tracked.add(q)
 record.update(source=rel(p),source_sha256=sh,imports=edges[m],artifacts=artifacts,accepted_by=[rel(peer['path']) for peer in valid]);matched[m]=record
for m,peer in [('InitialCollarExtension',peers[0]),('CollarDisplacement',peers[1]),('RegularFamilyOperations',peers[2])]:
 assert matched[m]['physical_object']==str((peer['path']/('objects' if peer==peers[2] else 'evidence/objects')/(m+'.olean')).resolve())
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',*[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]]:
 for n in ['lean-toolchain','lakefile.lean','lakefile.toml','lake-manifest.json']:
  if (d/n).is_file():tracked.add((d/n).resolve())
EV.mkdir();OBJ.mkdir();assert not list(OBJ.iterdir())
env=os.environ.copy()
for n in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(n,None)
env['LEAN_PATH']=':'.join(map(str,[OBJ,*base]));env['PATH']=str(TOOL.parent)+':'+env.get('PATH','')
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=env['LEAN_PATH'],own_prefix_initially_absent_and_empty=True,target_fallbacks=[],author_target_objects_excluded=True,
 old_batch_rebuild_or_recensus=False,old_unselected_artifacts_rehashed=False,cache_copy_or_new_namespace_overlay=False,reused_existing_prefixes=[str(p) for p in base]))
save('real-headers.json',{m:dict(source=rel(p),source_sha256=sha(p),imports=edges[m]) for m,p in resolved.items()})
save('accepted-prerequisite-pairs.json',matched)
save('accepted-receipts.json',{rel(p['path']):dict(status=p['receipt']['status'],receipt_sha256=p['receipt_sha256'],freeze_sha256=p['freeze_sha256']) for p in peers})
tracked.add(EV/'environment.json')
loader='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
deps=list(dict.fromkeys(d for m in MODS for d in edges[m] if d not in MODS))
prior_input=EV/'prior-loader.input';prior_input.write_text(''.join('import '+m+'\n' for m in deps)+loader)
audit=EV/'all-owned.input';audit.write_text(''.join('import '+m+'\n' for m in MODS)+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`SampleCollarRegions, `InitialCollarPatch]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts := targets.map (fun _ => 0)
  for (n,ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let owner := env.header.moduleNames[i.toNat]!
      if let some slot := targets.idxOf? owner then
        let impl := (Lean.Compiler.getImplementedBy? env n).isSome
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || impl then throwError "Rejected flags {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Disallowed axioms {n}: {axs}"
        counts := counts.modify slot (·+1)
        liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ci.isAxiom}\t{ci.isUnsafe}\t{ci.isPartial}\t{impl}\t{axs.toList}"
  for i in [:targets.size] do liftIO <| IO.println s!"OWNER\t{targets[i]!}\t{counts[i]!}"
  let localNames := env.constants.map₂.toList.map (·.1)
  unless localNames.isEmpty do throwError "Unexpected reviewer declarations: {localNames}"
  liftIO <| IO.println s!"REVIEWER_LOCAL_DECLARATIONS\t{localNames.length}"
''')
sig=EV/'signature.input';sig.write_text('import InitialCollarPatch\n'+''.join('#check @LashofInitialPatch.'+m+'\n' for m in ['M₁','D₂','Qband','innerAnnulus','isCompact_closure_D₂','closure_D₂_subset_collar','isCompact_attaching','attaching_subset_D₂','exists_initial_collar_patch']))
tracked.update([prior_input,audit,sig]);snapshot=lambda:{rel(p):sha(p) for p in sorted(tracked)}
print('Selected accepted physical pairs',len(matched),'existing prefixes',len(base),'tracked files',len(tracked),flush=True)
before=snapshot();save('hashes-before.json',before);progress('Exact selected J/q/016 physical closure locked; fresh whole2 and native all-owned gate starting.',fresh_compile_started=True)
runs=[]
def run(stage,p,out=None):
 cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 if out:
  assert not out.exists();cmd+=['--root='+str(A),str(p),'-o',str(out)];data=None
 else:cmd+=['--stdin'];data=p.read_text()
 t=time.monotonic();q=subprocess.run(cmd,input=data,cwd=CWD,env=env,capture_output=True,text=True);log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
 row=dict(stage=stage,command=cmd,exit_code=q.returncode,warning_count=log.count('warning:'),output_bytes=len(log.encode()),seconds=time.monotonic()-t)
 if out and out.exists():row.update(source=rel(p),source_sha256=sha(p),object=rel(out),object_sha256=sha(out),initially_absent=True)
 else:row.update(input_sha256=sha(p),reader_emits_no_object=True)
 runs.append(row);save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
 assert q.returncode==0 and row['warning_count']==0 and 'error:' not in log,log[-16000:]
 if out:assert log==''
 return log

def loads(log):
 out={}
 for line in log.splitlines():
  if line.startswith('LOAD\t'):
   _,m,p=line.split('\t');assert m not in out;out[m]=object_record(p)
 return out
try:
 old=loads(run('prior-loader',prior_input));assert set(old)==set(matched)
 for m,d in old.items():assert all(d[k]==matched[m][k] for k in d)
 save('prior-loader.json',old)
 fresh={};af=load(A/'FINAL_FREEZE.json')
 for m in MODS:
  out=OBJ/(m+'.olean');run(m,resolved[m],out);assert not out.is_symlink()
  assert sha(out)==sha(A/'evidence/objects'/(m+'.olean'))==af['files']['evidence/objects/'+m+'.olean']
  fresh[m]=dict(source=rel(resolved[m]),source_sha256=sha(resolved[m]),object=rel(out),object_sha256=sha(out),equals_author_final=True)
  progress('Complete fresh source compiled without diagnostics: '+m,compiled_source_count=len(fresh))
 save('fresh-object-identities.json',fresh)
 log=run('all-owned',audit);actual=loads(log);assert set(actual)==set(resolved)
 for m,d in old.items():assert actual[m]==d
 for m in MODS:assert actual[m]['selected_path']==actual[m]['physical_object']==str(OBJ/(m+'.olean'))
 rows=[];owners={}
 for line in log.splitlines():
  if line.startswith('DECL\t'):
   _,m,n,internal,private,ax,u,partial,impl,a=line.split('\t');assert ax==u==partial==impl=='false'
   axs=[x.strip() for x in a.strip('[]').split(',') if x.strip()];assert set(axs)<={'propext','Classical.choice','Quot.sound'}
   rows.append(dict(module=m,name=n,internal=internal=='true',private=private=='true',own_axiom=False,unsafe=False,partial=False,implemented_by=False,axioms=axs))
  elif line.startswith('OWNER\t'):
   _,m,c=line.split('\t');owners[m]=int(c)
 assert 'REVIEWER_LOCAL_DECLARATIONS\t0' in log.splitlines()
 assert len(rows)==len({d['name'] for d in rows})==sum(owners.values()) and set(owners)==set(MODS)
 assert all(owners[m]==sum(d['module']==m for d in rows) for m in MODS)
 ar=load(A/'evidence/all-compiled-declarations.json');key=lambda d:(d['module'],d['name'],d['internal'],d['private'],tuple(sorted(d['axioms'])))
 authored=[dict(module=d[0],name=d[1],internal=d[2]=='true',private=d[3]=='true',axioms=[s.strip() for s in d[4].strip('[]').split(',') if s.strip()]) for d in ar]
 assert sorted(map(key,rows))==sorted(map(key,authored))
 save('compiled-declarations.json',rows);save('module-census.json',owners);save('actual-loader.json',actual)
 run('signature',sig)
 after=snapshot();save('hashes-after.json',after);assert before==after
 for label,items in [('author',fixed),('prior-receipt',prior)]:
  current={n:sha(full(n)) for n in items};assert current==items;(R/(label+'-after.json')).write_text(json.dumps(current,indent=2)+'\n')
 version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
 assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
 save('native-verification.json',dict(status='INDEPENDENT_FRESH2_NATIVE_PASS_REPORT_PENDING',model='gpt-6.1-sol',model_reasoning_effort='max',toolchain=version,
  fresh_whole_sources=2,whole_source_zero_diagnostics=True,source_order=MODS,all_owned=len(rows),module_census=owners,
  private_count=sum(d['private'] for d in rows),internal_count=sum(d['internal'] for d in rows),private_or_internal_count=sum(d['private'] or d['internal'] for d in rows),
  generated_nonprivate_count=sum(d['internal'] and not d['private'] for d in rows),noninternal_nonprivate_count=sum(not d['internal'] and not d['private'] for d in rows),
  actual_axioms=sorted({a for d in rows for a in d['axioms']}),std3=True,strict_native_safety=True,native_setExporting_false=True,all_owned_including_private_generated=True,
  own_axiom_unsafe_partial_implemented_by_all_false=True,all_census_names_match_author=True,reviewer_helper_objects=0,reviewer_local_declarations_measured_in_actual_all_owned_reader=0,
  actual_loader_count=len(actual),real_source_headers=len(resolved),accepted_prerequisite_pairs=len(matched),all_selected_physical_source_object_pairs_checked=True,
  accepted_research_objects=sum('/research/' in d['physical_object'] for d in old.values()),existing_prefixes_reused=len(base),native_cache_copies=0,new_namespace_overlay=False,
  author_target_fallback=False,all_fresh_objects_equal_author_final=True,tracked_hash_count=len(before),before_after_unchanged=True,author_fixed_files_preserved=len(fixed),prior_review_controls_preserved=len(prior),
  old_proofs_rebuilt=False,old_declarations_recensused=False,unselected_old_manifest_artifacts_rehashed=False,root_acceptance_claimed=False,original_poincare_complete=False,runs=runs))
 progress('Independent fresh2/all-owned/std3/safety passed; full source review and final freeze next.',all_owned=len(rows),actual_loader_count=len(actual))
 print('INDEPENDENT FRESH2 PASS',len(rows),len(actual),len(before),flush=True)
except Exception:
 save('failed-gate.json',dict(status='FAILED',runs=runs,error=traceback.format_exc()));raise
