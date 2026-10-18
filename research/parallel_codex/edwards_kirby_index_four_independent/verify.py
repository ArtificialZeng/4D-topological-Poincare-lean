"""Nonauthor root fresh official gate for the actual index-four cube deformation.
Gate mechanics adapted from author verify.py; mathematical review separate.
Only new objects are compiled; every reused input matches a root-accepted receipt.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent;ROOT=R.parents[2]
AUTHOR=ROOT/'research/terminal_codex_wave_20261018/parametric_compactification/resume-008'
EK=ROOT/'research/parallel_codex/edwards_kirby_periodization'
MC=EK/'multi-coordinate-independent'
CAN=ROOT/'research/parallel_codex/edwards_kirby_relative_handle/integration-handle-deformation'
EV=R/'fresh';EV.mkdir(exist_ok=False);OBJ=EV/'objects';OBJ.mkdir()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def progress(m,**kw):
 (R/'progress.json').write_text(json.dumps(dict(status='in_progress',milestone=m,reviewer='root',write_scope='edwards_kirby_index_four_independent only',original_poincare_theorem_complete=False,updated_utc=datetime.now(timezone.utc).isoformat(),**kw),indent=2)+'\n')
freeze=json.loads((R/'SOURCE_FREEZE.json').read_text());TARGETS={n:Path(d['source']) for n,d in freeze['sources'].items()}
assert len(TARGETS)==1
for receipt in freeze['accepted_prerequisites']:
 assert sha(receipt['acceptance'])==receipt['acceptance_sha256'] and sha(receipt['verification'])==receipt['verification_sha256']
 assert json.loads(Path(receipt['verification']).read_text())['pass']
cfg_path=MC/'environment.json';cfg=json.loads(cfg_path.read_text());TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
base=list(map(Path,cfg['LEAN_PATH'].split(':')))
assert [p for p in base if p.is_relative_to(ROOT/'research')]==[MC/'objects',EK/'radial-fixed-independent/objects']
assert all('development' not in str(p) and not p.is_relative_to(R) for p in base)
parser_path=ROOT/'research/build435stable/verify-current.py'
spec=importlib.util.spec_from_file_location('header_parser',parser_path);parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
def imports(p):
 result=[];pre=False
 for raw in parser.without_comments(p.read_text()).splitlines():
  s=raw.strip()
  if not s or s=='module':continue
  if s=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',s)
  if not m:break
  result+=m[1].split()
 if not pre and 'Init' not in result:result.insert(0,'Init')
 return result
search=[AUTHOR]+list(map(Path,cfg['source_search_paths']));resolved={};order=[]
def visit(n):
 if n in resolved:return
 frag=Path(*n.split('.')).with_suffix('.lean');p=TARGETS.get(n) or next((d/frag for d in search if (d/frag).is_file()),None)
 assert p,('missing source',n)
 resolved[n]=p.resolve()
 for dep in imports(p):visit(dep)
 order.append(n)
for n in TARGETS:visit(n)
def object_at(n):
 f=Path(*n.split('.')).with_suffix('.olean')
 return next((d/f for d in base if (d/f).is_file()),None)
REFROOT=ROOT/'stable435/differential-geometry';REFS={}
for n,p in resolved.items():
 if n in TARGETS:
  assert sha(p)==freeze['sources'][n]['sha256'] and object_at(n) is None
 elif object_at(n) is None:
  assert p.is_relative_to(REFROOT),('missing accepted nonreference object',n)
  REFS[n]=p
FRESH=dict(TARGETS);FRESH.update(REFS)
for n,p in FRESH.items():assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(p.read_text())),('forbidden token',n)
receipt_files=[CAN/'hashes-after-default.json',CAN/'default-native-new-object-hashes.json',MC/'hashes-after.json',MC/'FINAL_REVIEW_FREEZE.json']
receipt_hashes={};receipt_members={}
for file in receipt_files:
 raw=json.loads(file.read_text())
 if file.name=='FINAL_REVIEW_FREEZE.json':raw=raw['files']
 norm={str(Path(k) if Path(k).is_absolute() else ROOT/k):v for k,v in raw.items()}
 receipt_members[str(file)]=norm
 for p,h in norm.items():
  if p in receipt_hashes:assert receipt_hashes[p]==h,('conflicting accepted receipts',p)
  receipt_hashes[p]=h
# Explicit root source/object provenance for the accepted research block operator.
mcaccept=json.loads((EK/'multi-coordinate-root-acceptance.json').read_text())
for n,d in mcaccept['sources'].items():assert sha(ROOT/d['source'])==d['sha256']
tracked=set(resolved.values())|{TOOL,parser_path,cfg_path,Path(__file__).resolve(),R/'SOURCE_FREEZE.json',R/'SPEC.md'}|set(receipt_files)
for d in freeze['accepted_prerequisites']:tracked.update([Path(d['acceptance']),Path(d['verification'])])
provenance={};old_receipt_paths={}
for n,p in sorted(resolved.items()):
 if n in FRESH:continue
 logical=object_at(n);physical=logical.resolve()
 family=sorted(set([physical]+list(physical.parent.glob(physical.name+'.*'))+list(physical.parent.glob(physical.stem+'.ir*'))+list(physical.parent.glob(physical.stem+'.ilean'))))
 for f in [p]+family:
  actual=sha(f);key=str(f.resolve())
  assert key in receipt_hashes,('no root-accepted source/artifact receipt',n,key)
  assert receipt_hashes[key]==actual,('root-accepted source/artifact hash mismatch',n,key)
  tracked.add(f.resolve());old_receipt_paths[key]=actual
 provenance[n]=dict(source=str(p),source_sha256=sha(p),logical_object=str(logical),physical_object=str(physical),object_sha256=sha(physical),artifacts=[str(f) for f in family],provenance='Exact root-accepted canonical759 native cache or exact independently reviewed multi-coordinate/radial prerequisite source and full artifact family; reused read-only.')
 # When a new reference prefix is needed, expose the entire exact used namespace.
 if REFS and n.startswith('DifferentialGeometry.'):
  dest=OBJ/(n.replace('.','/')+'.olean');dest.parent.mkdir(parents=True,exist_ok=True)
  for f in family:(dest.parent/f.name).symlink_to(f)
for d in [ROOT/'stable435/formal',REFROOT]+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for fn in ['lean-toolchain','lake-manifest.json','lakefile.lean','lakefile.toml']:
  p=d/fn
  if p.is_file():
   assert str(p) in receipt_hashes and sha(p)==receipt_hashes[str(p)],('configuration differs from accepted receipt',p)
   tracked.add(p)
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None);E['LEAN_PATH']=':'.join(map(str,[OBJ]+base))
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),fresh_modules=list(FRESH),development_fallbacks=[],scope='Own empty fresh output prefix, exact root-accepted multi-coordinate/radial peers and native canonical/package/reference/toolchain prefixes.'))
tracked.add(EV/'environment.json')
save('source-resolution.json',{n:str(p) for n,p in resolved.items()});save('fresh-build-order.json',[n for n in order if n in FRESH]);save('cache-reuse.json',provenance)
save('accepted-receipt-coverage.json',dict(reused_modules=len(provenance),unique_reused_source_artifact_paths=len(old_receipt_paths),all_source_and_whole_artifact_families_match_root_accepted_receipts=True,receipt_files={str(p):sha(p) for p in receipt_files},fresh_reference_modules={n:dict(source=str(p),sha256=sha(p)) for n,p in REFS.items()},canonical_baseline='Root-accepted integration-handle-deformation: 759 canonical modules / 17975 compiled names; only actually imported prior inputs reused here, not rebuilding that library.'))
loader_code='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
external=sorted({d for n,p in FRESH.items() for d in imports(p) if d not in FRESH})
prior=EV/'PriorLoader.lean';prior.write_text(''.join('import '+n+'\n' for n in external)+loader_code)
names='#['+', '.join('`'+n for n in FRESH)+']'
audit=EV/'AllDeclarations.lean';audit.write_text(''.join('import '+n+'\n' for n in FRESH)+loader_code+'''open Lean Elab Command in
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
progress('frozen_actual_index4_source_accepted_prior_receipts_checked_native_gate_running',fresh_modules=list(FRESH),resolved_headers=len(resolved),reused_modules=len(provenance))
before=hashes();save('hashes-before.json',before);runs=[]
def run(stage,p,out=None):
 cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(REFROOT if p in REFS.values() else AUTHOR if p in TARGETS.values() else EV),str(p)]
 if out:
  out.parent.mkdir(parents=True,exist_ok=True);assert not out.exists() and not out.is_symlink();cmd+=['-o',str(out)]
 t=time.monotonic();q=subprocess.run(cmd,cwd=CWD,env=E,capture_output=True,text=True);log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
 row=dict(stage=stage,command=cmd,exit_code=q.returncode,output_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=round(time.monotonic()-t,3))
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
  if v[0]=='LOAD':
   assert len(v)==3 and v[1] not in result
   result[v[1]]=dict(selected_path=v[2],physical_path=str(Path(v[2]).resolve()),sha256=sha(v[2]))
 return result
old=loaders(run('prior-loader',prior));assert set(old)==set(resolved)-set(FRESH),('recursive headers/native loader differ',set(old)^(set(resolved)-set(FRESH)))
for n,d in old.items():assert d['physical_path']==provenance[n]['physical_object'] and d['sha256']==provenance[n]['object_sha256'],n
save('prior-loader.json',old)
for n in order:
 if n in FRESH:run(n,resolved[n],OBJ/(n.replace('.','/')+'.olean'))
log=run('all-declarations',audit);loaded=loaders(log);assert set(loaded)==set(resolved)
for n,d in loaded.items():
 if n in FRESH:
  p=OBJ/(n.replace('.','/')+'.olean');assert Path(d['selected_path'])==p and Path(d['physical_path'])==p and not p.is_symlink()
  assert d['sha256']==next(r['object_sha256'] for r in runs if r['stage']==n)
 else:assert d==old[n]
rows=[]
for line in log.splitlines():
 if line.startswith('DECL\t'):
  _,m,n,i,p,a=line.split('\t');axs=[x.strip() for x in a.strip('[]').split(',') if x.strip()];assert set(axs)<={'propext','Classical.choice','Quot.sound'}
  rows.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=axs))
assert rows and len(rows)==len({r['name'] for r in rows}) and set(r['module'] for r in rows)==set(FRESH)
after=hashes();save('hashes-after.json',after);assert before==after,('readonly input drift',[p for p in before if before[p]!=after[p]])
save('actual-loader.json',loaded);save('all-compiled-declarations.json',rows);save('compiled-owner-census.json',{n:[r for r in rows if r['module']==n] for n in FRESH})
outputs={}
for n in FRESH:
 p=OBJ/(n.replace('.','/')+'.olean');family=sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))));outputs[n]={str(f):sha(f) for f in family}
save('fresh-object-artifacts.json',outputs)
v=dict(pass_=True,status='PASS',author_verification=False,independent_mathematical_review=True,reviewer='root',reviewer_authored_targets=[],toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),source_freeze_sha256=sha(R/'SOURCE_FREEZE.json'),fresh_target_modules=list(TARGETS),fresh_reference_modules=list(REFS),fresh_module_count=len(FRESH),all_compiled_declaration_count=len(rows),compiled_counts={n:sum(r['module']==n for r in rows) for n in FRESH},private_count=sum(r['private'] for r in rows),internal_count=sum(r['internal'] for r in rows),public_noninternal_count=sum(not(r['private'] or r['internal']) for r in rows),every_owned_private_generated_public_declaration_audited=True,allowed_axioms=['propext','Classical.choice','Quot.sound'],observed_axioms=sorted({a for r in rows for a in r['axioms']}),axiom_audit_method='Native collectAxioms by all actual owned constants with setExporting false, rejecting axiomInfo, unsafe, partial, implemented_by and nonstandard axioms.',actual_header_count=len(loaded),reused_old_object_count=len(old),tracked_hash_count=len(before),input_hashes_unchanged=True,all_reused_sources_and_artifact_families_match_rootaccepted_receipts=True,whole_fresh_sources_zero_diagnostics=True,warning_count=0,actual_loader_all_fresh_modules_verified=True,development_fallbacks=[],original_poincare_theorem_complete=False,root_integration_claimed=False,runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
v['pass']=v.pop('pass_');save('native-verification.json',v)
progress('fresh_whole_source_native_loader_and_all_declarations_pass',native_pass=True,all_compiled_declarations=len(rows),actual_header_count=len(loaded),tracked_hash_count=len(before))
print('NATIVE PASS',len(rows),'declarations;',len(loaded),'headers;',len(before),'locked hashes',flush=True)
