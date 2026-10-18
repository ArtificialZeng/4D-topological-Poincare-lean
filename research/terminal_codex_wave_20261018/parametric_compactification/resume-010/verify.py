"""Independent exact five-source original-map raw-entry native gate.
All target bodies are read-only. Only resume-010 receives objects and evidence.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
A=ROOT/'research/parallel_codex/edwards_kirby_finite_gluing';AE=A/'raw-entry-evidence'
EV=R/'evidence';EV.mkdir(exist_ok=False);OBJ=R/'objects';OBJ.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def abs_path(p):return Path(p) if Path(p).is_absolute() else ROOT/p
def progress(m,**kw):
 (R/'progress.json').write_text(json.dumps(dict(status='in_progress',milestone=m,model='gpt-6.1-sol',reasoning_effort='max',reviewer_authored_targets=[],write_scope='resume-010 only',original_poincare_theorem_complete=False,updated_utc=datetime.now(timezone.utc).isoformat(),**kw),indent=2)+'\n')
freeze=load(R/'SOURCE_FREEZE.json');TARGETS={n:Path(d['source']) for n,d in freeze['sources'].items()}
OLD=R.parent/'resume-009';oa=load(OLD/'root-acceptance.json');of=load(OLD/'FINAL_FREEZE.json');oc=load(OLD/'evidence/cache-reuse.json')
assert sha(OLD/'verification.json')==oa['verification_sha256'] and sha(OLD/'REPORT.md')==oa['report_sha256'] and sha(OLD/'FINAL_FREEZE.json')==oa['final_freeze_sha256']
for p,d in of['artifacts'].items():assert sha(OLD/p)==d['sha256'],('prior accepted review artifact drift',p)
for n,d in load(OLD/'SOURCE_FREEZE.json')['sources'].items():assert freeze['sources'][n]==d,('prior four source changed',n)
assert sha(A/'RAW_ENTRY_FINAL_FREEZE.json')==freeze['author_final_freeze_sha256']
for p,h in load(A/'RAW_ENTRY_FINAL_FREEZE.json')['files'].items():assert sha(ROOT/p)==h,('author final freeze artifact drift',p)

av=load(AE/'verification.json');assert av['pass'] and av['status']=='AUTHOR_FINAL_PASS'
assert sha(A/'RAW_ENTRY_SOURCE_FREEZE.json')==freeze['author_manifest_sha256']
assert sha(A/'RAW_ENTRY_HANDOFF.md')==freeze['author_handoff_sha256']
assert sha(AE/'verification.json')==freeze['author_verification_sha256']
cfg_path=A/'raw-entry-environment.json';cfg=load(cfg_path);TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
assert sha(cfg_path)==freeze['author_environment_sha256']
paths=list(map(Path,cfg['LEAN_PATH'].split(':')));assert paths[0]==AE/'objects';base=paths[1:]
assert all(not p.is_relative_to(AE) and 'development' not in str(p) for p in base)
peer_dirs=[p.parent for p in base if p.is_relative_to(ROOT/'research')]
assert all(p.name=='objects' for p in base if p.is_relative_to(ROOT/'research'))
closed=load(A/'closed-extension-root-acceptance.json')
assert sha(A/'ClosedExtensionFamily.lean')==closed['source_sha256']
assert sha(abs_path(closed['verification']))==closed['verification_sha256']
assert load(abs_path(closed['verification']))['pass']
parser_path=ROOT/'research/build435stable/verify-current.py';sp=importlib.util.spec_from_file_location('parser',parser_path);parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
def imports(p):
 out=[];pre=False
 for raw in parser.without_comments(p.read_text()).splitlines():
  s=raw.strip()
  if not s or s=='module':continue
  if s=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',s)
  if not m:break
  out+=m[1].split()
 if not pre and 'Init' not in out:out.insert(0,'Init')
 return out
search=list(map(Path,cfg['source_search_paths']));resolved={};order=[]
def visit(n):
 if n in resolved:return
 frag=Path(*n.split('.')).with_suffix('.lean');p=TARGETS.get(n) or next((d/frag for d in search if (d/frag).is_file()),None)
 assert p,('missing source',n)
 resolved[n]=p.resolve()
 for d in imports(p):visit(d)
 order.append(n)
for n,p in TARGETS.items():
 assert sha(p)==freeze['sources'][n]['sha256']==av['source_sha256'][n]
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(p.read_text())),n
 assert all(not (d/(n+'.olean')).exists() for d in base),('author target fallback',n)
 visit(n)
assert not any(p.parent==A and n not in TARGETS and n!='ClosedExtensionFamily' for n,p in resolved.items()),('new unfrozen finite-gluing source imported')
author_cache=load(AE/'cache-reuse.json');author_hashes={str(abs_path(p)):h for p,h in load(AE/'hashes-after.json').items()}
# Pair tables combine actual native loaders, actual source headers, and immutable source locks
# from exactly the accepted independent peers named in the author environment.
independent_pairs={};receipt_files=[];peer_records=[]
for d in peer_dirs:
 vpath=d/'verification.json';v=load(vpath);assert v['pass'],('peer not PASS',d)
 headers=load(d/'real-headers.json');hashes={str(abs_path(p)):h for p,h in load(d/'hashes-after.json').items()}
 loaders=load(d/'actual-loader.json');receipt_files += [vpath,d/'real-headers.json',d/'hashes-after.json',d/'actual-loader.json']
 peer_records.append(dict(directory=str(d),verification_sha256=sha(vpath),status=v.get('status','PASS'),recorded_utc=v.get('recorded_utc')))
 for n,item in loaders.items():
  if n not in headers:continue
  source=abs_path(headers[n]);sh=hashes.get(str(source))
  if not sh:continue
  if isinstance(item,str):physical=abs_path(item).resolve();oh=hashes.get(str(physical))
  else:
   physical=abs_path(item.get('resolved_path',item.get('physical_path',item.get('selected_path')))).resolve();oh=item['sha256']
  if oh:independent_pairs.setdefault(n,[]).append(dict(source=str(source),source_sha256=sh,physical_object=str(physical),object_sha256=oh,receipt=str(d)))
CAN=ROOT/'research/parallel_codex/edwards_kirby_relative_handle/integration-handle-deformation'
cv=load(CAN/'verification.json');ca=load(CAN/'root-acceptance.json');assert cv['pass'] and sha(CAN/'verification.json')==ca['verification_sha256']
cheaders=load(CAN/'fresh-source-headers.json');chashes=load(CAN/'hashes-after-default.json');cloader=load(CAN/'default-native-loader.json')
receipt_files += [CAN/'verification.json',CAN/'root-acceptance.json',CAN/'fresh-source-headers.json',CAN/'hashes-after-default.json',CAN/'default-native-loader.json']
for n,op in cloader.items():
 if n in cheaders:
  s=abs_path(cheaders[n]);o=abs_path(op).resolve()
  if str(s) in chashes and str(o) in chashes:
   independent_pairs.setdefault(n,[]).append(dict(source=str(s),source_sha256=chashes[str(s)],physical_object=str(o),object_sha256=chashes[str(o)],receipt=str(CAN)))
tracked=set(resolved.values())|{TOOL,parser_path,cfg_path,Path(__file__).resolve(),R/'SOURCE_FREEZE.json',A/'RAW_ENTRY_SOURCE_FREEZE.json',A/'RAW_ENTRY_HANDOFF.md',AE/'verification.json',AE/'cache-reuse.json',AE/'hashes-after.json',A/'closed-extension-root-acceptance.json'}|set(receipt_files)
tracked.update([OLD/'root-acceptance.json',OLD/'FINAL_FREEZE.json',A/'RAW_ENTRY_FINAL_FREEZE.json'])
tracked.update(OLD/p for p in of['artifacts'])
tracked.update(ROOT/p for p in load(A/'RAW_ENTRY_FINAL_FREEZE.json')['files'])
provenance={};matched_pairs={}
for n,p in sorted(resolved.items()):
 if n in TARGETS:continue
 f=Path(*n.split('.')).with_suffix('.olean');logical=next((d/f for d in base if (d/f).is_file()),None)
 assert logical,('missing native object; no automatic fresh reference authorized in this exact five-source gate',n)
 physical=logical.resolve();sh=sha(p);oh=sha(physical)
 q=author_cache[n]
 prior=oc[n]
 assert prior['source']==str(p) and prior['source_sha256']==sh and prior['physical_object']==str(physical) and prior['object_sha256']==oh,('prior ROOT_ACCEPTED review source/object provenance mismatch',n)
 assert abs_path(q['source'])==p and q['source_sha256']==sh and Path(q['resolved_path']).resolve()==physical and q['sha256']==oh,('author prerequisite source/object mismatch',n)
 matches=[x for x in independent_pairs.get(n,[]) if x['source']==str(p) and x['source_sha256']==sh and x['physical_object']==str(physical) and x['object_sha256']==oh]
 assert matches,('no exact frozen independent source/object pair',n,str(p),str(physical))
 family=sorted(set([physical]+list(physical.parent.glob(physical.name+'.*'))+list(physical.parent.glob(physical.stem+'.ir*'))+list(physical.parent.glob(physical.stem+'.ilean'))))
 for f in [p]+family:
  assert str(f.resolve()) in author_hashes and author_hashes[str(f.resolve())]==sha(f),('whole artifact/source differs from author frozen lock',n,str(f))
  tracked.add(f.resolve())
 provenance[n]=dict(source=str(p),source_sha256=sh,logical_object=str(logical),physical_object=str(physical),object_sha256=oh,artifacts=[str(x) for x in family],matching_independent_receipts=[x['receipt'] for x in matches])
 matched_pairs[n]=matches
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for fn in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean']:
  p=d/fn
  if p.is_file():assert author_hashes[str(p)]==sha(p);tracked.add(p)
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None);E['LEAN_PATH']=':'.join(map(str,[OBJ]+base))
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),author_target_prefix_excluded=str(AE/'objects'),target_fallbacks=[],scope='Exact accepted peer/native prefixes from raw-entry author environment after only new independent empty output prefix. Prior four are freshly recompiled; no later uniform-handle source imports.'))
tracked.add(EV/'environment.json');save('source-resolution.json',{n:str(p) for n,p in resolved.items()});save('fresh-build-order.json',[n for n in order if n in TARGETS]);save('cache-reuse.json',provenance)
save('independent-prerequisite-pair-match.json',dict(result='PASS',all_reused_source_object_pairs_matched=True,reused_modules=len(provenance),accepted_peer_verifications=peer_records,matches=matched_pairs))
loader_code='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
external=sorted({d for p in TARGETS.values() for d in imports(p) if d not in TARGETS})
prior=R/'PriorLoader.lean';prior.write_text(''.join('import '+n+'\n' for n in external)+loader_code)
names='#['+', '.join('`'+n for n in TARGETS)+']'
audit=R/'AllDeclarations.lean';audit.write_text(''.join('import '+n+'\n' for n in TARGETS)+loader_code+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if '''+names+'''.contains env.header.moduleNames[i.toNat]! then
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by declaration {n}"
        if ci matches .axiomInfo _ then throwError "New axiomatic declaration {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        count := count + 1
        liftIO <| IO.println s!"DECL\t{env.header.moduleNames[i.toNat]!}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
  if count == 0 then throwError "Empty declaration census"
''')
tracked.update([prior,audit]);hashes=lambda:{str(p):sha(p) for p in sorted(tracked)}
progress('five_sources_frozen_new_597_lines_read_prior_accepted_pairs_matched_native_gate_running',semantic_blockers=[],source_header_count=len(resolved),reused_modules=len(provenance))
before=hashes();save('hashes-before.json',before);runs=[]
def run(stage,p,out=None):
 cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(A if p in TARGETS.values() else R),str(p)]
 if out:assert not out.exists() and not out.is_symlink();cmd+=['-o',str(out)]
 start=time.monotonic();q=subprocess.run(cmd,cwd=CWD,env=E,capture_output=True,text=True);log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
 row=dict(stage=stage,command=cmd,exit_code=q.returncode,output_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=round(time.monotonic()-start,3))
 if out:row.update(source_sha256=sha(p),output=str(out),object_sha256=sha(out) if q.returncode==0 else None)
 runs.append(row);save('runs.json',runs);print(stage,q.returncode,row['warnings'],row['output_bytes'],flush=True)
 if q.returncode:print(log,flush=True)
 assert q.returncode==0 and row['warnings']==0 and 'error:' not in log,(stage,log)
 if out:assert not log,(stage,log)
 return log
def loaders(log):
 result={}
 for line in log.splitlines():
  v=line.split('\t')
  if v[0]=='LOAD':assert len(v)==3 and v[1] not in result;result[v[1]]=dict(selected_path=v[2],physical_path=str(Path(v[2]).resolve()),sha256=sha(v[2]))
 return result
old=loaders(run('prior-loader',prior));assert set(old)==set(resolved)-set(TARGETS)
for n,d in old.items():assert d['physical_path']==provenance[n]['physical_object'] and d['sha256']==provenance[n]['object_sha256'],n
save('prior-loader.json',old)
for n in order:
 if n in TARGETS:
  run(n,TARGETS[n],OBJ/(n+'.olean'))
  progress('fresh_whole_source_compiled',last_compiled_module=n,compiled_modules=[x['stage'] for x in runs if 'output' in x])
log=run('all-declarations',audit);loaded=loaders(log);assert set(loaded)==set(resolved)
for n,d in loaded.items():
 if n in TARGETS:
  p=OBJ/(n+'.olean');assert Path(d['selected_path'])==p and Path(d['physical_path'])==p and not p.is_symlink();assert d['sha256']==next(x['object_sha256'] for x in runs if x['stage']==n)
 else:assert d==old[n],n
rows=[]
for line in log.splitlines():
 if line.startswith('DECL\t'):
  _,m,n,i,p,a=line.split('\t');axs=[x.strip() for x in a.strip('[]').split(',') if x.strip()];assert set(axs)<={'propext','Classical.choice','Quot.sound'};rows.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=axs))
assert rows and len(rows)==len({r['name'] for r in rows}) and set(r['module'] for r in rows)==set(TARGETS)
after=hashes();save('hashes-after.json',after);assert before==after,('readonly drift',[p for p in before if before[p]!=after[p]])
save('actual-loader.json',loaded);save('all-compiled-declarations.json',rows);save('compiled-owner-census.json',{n:[r for r in rows if r['module']==n] for n in TARGETS})
outputs={}
for n in TARGETS:
 p=OBJ/(n+'.olean');family=sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))));outputs[n]={str(f):sha(f) for f in family}
save('fresh-object-artifacts.json',outputs)
v=dict(pass_=True,status='PASS',independent_mathematical_review=True,reviewer_authored_targets=[],model='gpt-6.1-sol',model_reasoning_effort='max',toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),fresh_modules=list(TARGETS),fresh_source_count=len(TARGETS),fresh_reference_modules=[],source_sha256={n:sha(p) for n,p in TARGETS.items()},whole_sources_zero_diagnostics=True,all_compiled_declaration_count=len(rows),compiled_counts={n:sum(r['module']==n for r in rows) for n in TARGETS},private_count=sum(r['private'] for r in rows),internal_count=sum(r['internal'] for r in rows),public_noninternal_count=sum(not(r['private'] or r['internal']) for r in rows),all_owned_public_private_generated_declarations_audited=True,allowed_axioms=['propext','Classical.choice','Quot.sound'],observed_axioms=sorted({a for r in rows for a in r['axioms']}),unsafe_partial_implemented_by_new_axiom_rejected=True,audit_method='Native collectAxioms for every owned constant, setExporting false, no declaration-name filtering; auxiliary commands emit no object modules.',actual_loader_count=len(loaded),reused_old_object_count=len(old),tracked_hash_count=len(before),hashes_unchanged=True,target_fallbacks=[],exact_author_peer_native_prefixes_retained=True,all_reused_source_object_pairs_match_frozen_independent_receipts=True,source_header_inventory_equals_actual_loader=True,source_freeze_sha256=sha(R/'SOURCE_FREEZE.json'),warning_count=0,runs=runs,original_poincare_theorem_complete=False,recorded_utc=datetime.now(timezone.utc).isoformat())
v['pass']=v.pop('pass_');save('native-verification.json',v)
progress('five_fresh_whole_sources_and_native_all_declarations_pass',native_pass=True,all_compiled_declaration_count=len(rows),actual_loader_count=len(loaded),tracked_hash_count=len(before))
print('NATIVE PASS',len(rows),'declarations;',len(loaded),'headers;',len(before),'unchanged hashes',flush=True)
