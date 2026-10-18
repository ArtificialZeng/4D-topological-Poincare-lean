"""Author fresh3/all-owned cubical/nested-open adapters; no research target fallback."""
from pathlib import Path
import json,hashlib,datetime,importlib.util,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;ROOT=W.parents[2];EV=W/'evidence';EV.mkdir(exist_ok=False)
OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel=lambda p:str(Path(p).relative_to(ROOT))
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2)+'\n')
freeze=json.loads((W/'SOURCE_FREEZE.json').read_text());MODS=freeze['source_order']
assert MODS==['CubeParameters','CubicalExtensionInput','TheoremCAdapter']
peer=ROOT/'research/parallel_codex/lashof_handle_contract_independent'
rc=json.loads((peer/'root-acceptance.json').read_text());assert rc['status']=='ROOT_ACCEPTED_BOUNDED_CONTRACT_AND_PROVED_OPERATIONS'
for n,k in [('verification.json','verification_sha256'),('REPORT.md','report_sha256'),('FINAL_REVIEW_FREEZE.json','freeze_sha256')]:assert sha(peer/n)==rc[k],n
peer_files={rel(peer/'root-acceptance.json'):sha(peer/'root-acceptance.json'),rel(peer/'FINAL_REVIEW_FREEZE.json'):sha(peer/'FINAL_REVIEW_FREEZE.json')}
for n,h in json.loads((peer/'FINAL_REVIEW_FREEZE.json').read_text())['files'].items():
 p=Path(n) if Path(n).is_absolute() else peer/n
 assert sha(p)==h,n
 peer_files[rel(p)]=h
save('accepted-prerequisite-locks.json',peer_files)
approved=json.loads((peer/'evidence/cache-provenance.json').read_text())
accepted_loader=json.loads((peer/'evidence/actual-loader-provenance.json').read_text())
accepted_sources=json.loads((peer/'evidence/source-resolution.json').read_text())
peer_family=json.loads((peer/'evidence/fresh-object-artifacts.json').read_text())['LashofHandleContract']
base=json.loads((W/'environment.json').read_text())
paths=[OBJ,peer/'evidence/objects',*[Path(p) for p in base['LEAN_PATH'].split(':') if '/research/' not in p and Path(p).is_dir()]]
assert all(not (p/(m+'.olean')).exists() for p in paths for m in MODS)
cfg=dict(tool=base['tool'],cwd=base['cwd'],LEAN_PATH=':'.join(map(str,paths)),source_search_paths=base['source_search_paths'],scope='Author fresh3 exact adapters. Only accepted nonauthor LashofHandleContract79 research prerequisite reused, plus its exact selected native closure; no own/development target fallback. CubicalExtensionInput remains an explicit unproved input here.')
save('environment.json',cfg);env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=cfg['LEAN_PATH']
version=subprocess.run([cfg['tool'],'--version'],env=env,capture_output=True,text=True);vlog=version.stdout+version.stderr;(EV/'compiler-version.log').write_text(vlog);assert version.returncode==0 and 'version 4.35.0,' in vlog
spec=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
search=list(map(Path,cfg['source_search_paths']));resolved={}
def imports(p):
 out=[];pre=False
 for l in parser.without_comments(p.read_text()).splitlines():
  l=l.strip()
  if not l or l=='module':continue
  if l=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  out.extend(m[1].split())
 if not pre and 'Init'not in out:out.insert(0,'Init')
 return out
def resolve(n):
 if n in resolved:return
 f=Path(*n.split('.')).with_suffix('.lean');p=next((d/f for d in search if(d/f).is_file()),None);assert p,('missing source',n);resolved[n]=p.resolve()
 for d in imports(p):resolve(d)
for m in MODS:
 source=ROOT/freeze['sources'][m]['source'];assert sha(source)==freeze['sources'][m]['sha256'];assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(source.read_text()));resolve(m);assert resolved[m]==source.resolve()
assert all('/research/'not in str(p) for n,p in resolved.items() if n not in MODS+['LashofHandleContract'])
save('real-headers.json',{n:rel(p) for n,p in resolved.items()})
runs=[]
def run(stage,p,output=None):
 cmd=[cfg['tool'],'-DautoImplicit=false','--root='+str(p.parent),str(p)]
 if output:cmd+=['-o',str(output)]
 t=time.monotonic();q=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True);log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log);row=dict(stage=stage,command=cmd,exit_code=q.returncode,output_bytes=len(log.encode()),seconds=time.monotonic()-t)
 if output and q.returncode==0:row.update(output=rel(output),object_sha256=sha(output))
 runs.append(row);save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True);assert q.returncode==0 and 'warning:'not in log and 'error:'not in log,log[-6000:]
 if output:assert not log
 return log
loader='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
def loadmap(log):
 d={}
 for l in log.splitlines():
  v=l.split('\t')
  if v[0]=='LOAD':
   assert len(v)==3 and v[1]not in d;d[v[1]]=dict(selected_path=v[2],resolved_path=str(Path(v[2]).resolve()),sha256=sha(v[2]))
 return d
p=EV/'PriorLoader.lean';prior=list(dict.fromkeys(n for m in MODS for n in imports(resolved[m]) if n not in MODS));p.write_text(''.join('import '+n+'\n'for n in prior)+loader)
old=loadmap(run('prior-loader',p));assert set(old)==set(resolved)-set(MODS)
tracked=set(resolved.values())|{Path(cfg['tool']),Path(__file__).resolve(),W/'SOURCE_FREEZE.json',W/'CUBE_PARAMETERS_SOURCE_FREEZE.json',W/'environment.json',EV/'environment.json',EV/'compiler-version.log',p,ROOT/'research/build435stable/verify-current.py'}
tracked.update(ROOT/n for n in peer_files)
tracked.update(peer/'evidence'/n for n in ['cache-provenance.json','actual-loader-provenance.json','source-resolution.json','fresh-object-artifacts.json'])
cache={}
for n,d in old.items():
 q=Path(d['resolved_path']);s=resolved[n]
 assert n in accepted_loader and n in accepted_sources,n
 a=accepted_loader[n];assert Path(a['physical_object']).resolve()==q and a['sha256']==sha(q),('actual old primary differs',n);assert Path(a['source']).resolve()==s and a['source_sha256']==sha(s),('actual old source differs',n)
 family={q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean*')};family={x.resolve()for x in family if x.is_file()}
 if n=='LashofHandleContract':
  assert q==(peer/'evidence/objects/LashofHandleContract.olean').resolve()
  for x in family:assert str(x)in peer_family and sha(x)==peer_family[str(x)],('old contract artifact changed',x)
 else:
  assert n in approved,n
  for x in family:assert str(x)in approved[n]['artifacts'] and sha(x)==approved[n]['artifacts'][str(x)],('old native family changed',x)
  assert '/research/'not in str(q),('unaccepted research primary',n,q)
 tracked.update(family);cache[n]=dict(source=rel(s),source_sha256=sha(s),**d,artifacts={rel(x):sha(x)for x in sorted(family)},provenance=('ROOT_ACCEPTED independent Lashof contract79 object reused'if n=='LashofHandleContract'else'Exact previously reviewed native canonical/reference/package/toolchain source/object family; reused read-only, not rebuilt'))
save('cache-reuse.json',cache);save('prior-loader.json',old)
p=EV/'AllDeclarations.lean';p.write_text(''.join('import '+m+'\n'for m in MODS)+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[`CubeParameters, `CubicalExtensionInput, `TheoremCAdapter]
  for (n, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if targets.contains env.header.moduleNames[i.toNat]! then
        if info.isAxiom then throwError "Own axiom {n}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\\t{env.header.moduleNames[i.toNat]!}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
''');tracked.add(p)
hashes=lambda:{rel(p):sha(p)for p in sorted(tracked)};before=hashes();save('hashes-before.json',before)
for m in MODS:run(m,resolved[m],OBJ/(m+'.olean'))
log=run('all-declarations',p);loaded=loadmap(log);assert set(loaded)==set(resolved) and all(loaded[n]==d for n,d in old.items())
for m in MODS:assert Path(loaded[m]['selected_path'])==OBJ/(m+'.olean') and Path(loaded[m]['resolved_path'])==OBJ/(m+'.olean') and not(OBJ/(m+'.olean')).is_symlink()
rows=[l.split('\t')[1:]for l in log.splitlines()if l.startswith('DECL\t')];assert rows and all(r[0]in MODS for r in rows);assert len({r[1]for r in rows})==len(rows)
save('all-compiled-declarations.json',rows);save('actual-loader.json',loaded);after=hashes();save('hashes-after.json',after);assert before==after
v=dict(status='AUTHOR_FINAL_PASS',pass_=True,recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),fresh_sources=3,whole_source_zero_diagnostics=True,all_owned=len(rows),public_count=sum(r[2]=='false'and r[3]=='false'for r in rows),internal_count=sum(r[2]=='true'for r in rows),private_count=sum(r[3]=='true'for r in rows),all_owned_generated_private_safety_checked=True,allowed_axioms=['propext','Classical.choice','Quot.sound'],actual_loader_count=len(loaded),native_prerequisites_reused=len(old)-1,accepted_research_prerequisites_reused=1,accepted_old_artifacts_checked=len(peer_files),actual_loader_headers_match=True,tracked_hash_count=len(before),hashes_unchanged=True,target_fallback_excluded=True,source_sha256={m:sha(resolved[m])for m in MODS},runs=runs,author_verification=True,independent_verification=False,conditional_exact_TheoremC_adapter_proved=True,cubical_extension_input_proved=False,full_TheoremC_proved_here=False,default_lake_or_canonical_promotion_performed=False,old_closure_rebuilt=False,original_poincare_complete=False)
v['pass']=v.pop('pass_');save('verification.json',v);print('PASS',len(rows),len(loaded),len(before),flush=True)
