"""NONAUTHOR fresh2/all-owned audit of the frozen vertical displacement targets; native prerequisite caches are read-only."""
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
from pathlib import Path
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
A=W.parent
ROOT=W.parents[3]
EV=W/'evidence'
CFG=W/'environment.json'
lock=json.loads((W/'AUTHOR_INPUT_LOCK.json').read_text());assert lock['status']=='AUTHOR_FINAL_FROZEN_AND_CHECKED'
for n,h in lock['files'].items():assert hashlib.sha256(Path(n).read_bytes()).hexdigest()==h,('author freeze drift',n)
MODS=['CompactTranslationEscape','VerticalDisplacement']
EV.mkdir(exist_ok=False)
OBJ=EV/'objects';OBJ.mkdir()
cfg=json.loads(CFG.read_text())
basepaths=[Path(s) for s in cfg['LEAN_PATH'].split(':')]
# The development prefix of the new targets is never an admissible fallback.
paths=[OBJ]+[p for p in basepaths if p not in [A/'development-objects',A/'evidence/objects']]
assert all(p.is_dir()for p in paths)
cfg['LEAN_PATH']=':'.join(map(str,paths));(EV/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
assert all(not(p/(m+'.olean')).exists() for p in paths[1:] for m in MODS)
e={**os.environ,'LEAN_PATH':':'.join(map(str,paths))}
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:e.pop(k,None)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,d:(EV/n).write_text(json.dumps(d,indent=2)+'\n')
vq=subprocess.run([cfg['tool'],'--version'],env=e,capture_output=True,text=True);version=vq.stdout+vq.stderr
(EV/'compiler-version.log').write_text(version)
assert vq.returncode==0 and version.strip()=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
spec=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
source={m:A/(m+'.lean') for m in MODS}
search=list(map(Path,cfg['source_search_paths']))
search.insert(0,A)
def imports(p):
 out=[];prelude=False
 for l in parser.without_comments(p.read_text()).splitlines():
  l=l.strip()
  if not l or l=='module':continue
  if l=='prelude':prelude=True;continue
  q=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not q:break
  out.extend(q[1].split())
 if not prelude and 'Init'not in out:out.insert(0,'Init')
 return out
PEERS=[ROOT/'research/parallel_codex/lashof_handle_contract_independent',ROOT/'research/parallel_codex/lashof_time_cover/independent-review']
peerdata=[]
authoritative={}
receiptcontrols={}
for peer in PEERS:
 rf=peer/'root-acceptance.json'
 assert rf.is_file(),('Await actual ROOT_ACCEPTED receipt',peer)
 rr=json.loads(rf.read_text());assert rr.get('status','').startswith('ROOT_ACCEPTED'),rr
 receiptcontrols[str(rf)]=sha(rf)
 for key,candidates in [('verification_sha256',['verification.json','evidence/verification.json']),('report_sha256',['REPORT.md']),('final_freeze_sha256',['FINAL_FREEZE.json','FINAL_REVIEW_FREEZE.json'])]:
  ff=next((peer/f for f in candidates if(peer/f).is_file()and sha(peer/f)==rr.get(key,rr.get('freeze_sha256'))),None)
  assert ff,('root receipt artifact mismatch',peer,key)
  receiptcontrols[str(ff)]=sha(ff)
 loader_path=next(peer/f for f in ['evidence/actual-loader.json','evidence/actual-loader-provenance.json'] if(peer/f).is_file())
 heads_path=next(peer/f for f in ['evidence/real-headers.json','evidence/source-resolution.json'] if(peer/f).is_file())
 receiptcontrols[str(loader_path)]=sha(loader_path)
 receiptcontrols[str(heads_path)]=sha(heads_path)
 loader=json.loads(loader_path.read_text())
 heads=json.loads(heads_path.read_text())
 hashes=json.loads((peer/'evidence/hashes-after.json').read_text())
 for n,v in heads.items():
  sp=v['source']if isinstance(v,dict)else v
  sp=Path(sp);sp=sp if sp.is_absolute()else ROOT/sp
  if n in authoritative:assert authoritative[n]==sp.resolve(),('peer source mismatch',n)
  authoritative[n]=sp.resolve()
 peerdata.append((peer,loader,heads,hashes))
resolved={}
def resolve(m):
 if m in resolved:return
 if m in source:p=source[m]
 else:
  p=authoritative.get(m)
  assert p and p.is_file(),('missing authoritative peer source',m)
 resolved[m]=p.resolve()
 for d in imports(p):resolve(d)
for m in MODS:resolve(m)
save('headers.json',{m:str(p)for m,p in resolved.items()})
for p in source.values():
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(p.read_text()))
runs=[]
def run(stage,p,out=None):
 cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 if out:cmd+=['--root='+str(p.parent),str(p),'-o',str(out)]
 else:cmd+=['--stdin']
 start=time.monotonic();r=subprocess.run(cmd,input=None if out else p.read_text(),cwd=cfg['cwd'],env=e,capture_output=True,text=True)
 log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 row=dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-start)
 if out and r.returncode==0:row.update(output=str(out),sha256=sha(out))
 if not out:row.update(input_sha256=sha(p),reader_emits_no_object=True)
 runs.append(row);save('runs.json',runs)
 print(stage,r.returncode,len(log.encode()),flush=True)
 assert r.returncode==0 and 'warning:'not in log and 'error:'not in log,log
 if out:assert not log
 return log
loader='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
def loads(log):
 return {q[1]:dict(selected_path=q[2],physical_object=str(Path(q[2]).resolve()),sha256=sha(q[2]))for l in log.splitlines()if(q:=l.split('\t'))[0]=='LOAD'}
prior=EV/'PriorLoader.lean'
deps=list(dict.fromkeys(d for p in source.values() for d in imports(p)if d not in MODS))
prior.write_text(''.join('import '+d+'\n'for d in deps)+loader)
old=loads(run('prior-loader',prior));save('prior-loader.json',old)
assert set(old)==set(resolved)-set(MODS)
assert all('/research/'not in d['physical_object']and '/stable435/formal/.lake/build/'not in d['physical_object']and '/stable435/differential-geometry/'not in d['physical_object']for d in old.values()),'Unexpected non-Mathlib project/reference cache import'
matched={}
for n,d in old.items():
 candidates=[]
 for peer,peer_loaded,heads,hashes in peerdata:
  a=peer_loaded.get(n)
  if not a:continue
  ap=a.get('physical_object',a.get('resolved_path',a.get('selected_path')))
  ah=a.get('sha256',a.get('object_sha256'))
  sp=resolved[n]
  sh=hashes.get(str(sp),hashes.get(str(sp.relative_to(ROOT))))
  if ap and str(Path(ap).resolve())==d['physical_object']and ah==d['sha256']and sh==sha(sp):candidates.append(str(peer))
 assert candidates,('No exact accepted source/physical object pair',n,d)
 matched[n]=candidates
save('exact-accepted-reuse.json',dict(matched_source_object_pairs=len(matched),modules=matched,root_controls=receiptcontrols))
freeze=json.loads((W/'SOURCE_FREEZE.json').read_text())
for m,p in source.items():assert sha(p)==freeze['sources'][m]['sha256']
tracked={Path(f)for f in receiptcontrols}|{Path(f)for f in lock['files']}|{W/'AUTHOR_INPUT_LOCK.json',W/'SEMANTIC_REVIEW.md',EV/'environment.json',EV/'compiler-version.log'}|{W/'SOURCE_FREEZE.json'}|{peer/'evidence/hashes-after.json' for peer in PEERS}|set(resolved.values())|{Path(cfg['tool']),Path(__file__),CFG,prior,ROOT/'research/build435stable/verify-current.py'}
cache={}
for m,d in old.items():
 p=Path(d['physical_object'])
 family=[a.resolve()for a in p.parent.glob(p.stem+'.*')if a.is_file()]
 tracked.update(family)
 cache[m]=dict(source=str(resolved[m]),source_sha256=sha(resolved[m]),**d,artifacts=list(map(str,family)))
save('readonly-cache.json',cache)
for d in search:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if(d/n).is_file():tracked.add((d/n).resolve())
for p in source.values():tracked.add(p)
hashes=lambda:{str(p):sha(p)for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before)
for m,p in source.items():run(m,p,OBJ/(m+'.olean'))
audit=EV/'AllDeclarations.lean'
audit.write_text(''.join('import '+m+'\n'for m in MODS)+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #['''+', '.join('`'+m for m in MODS)+''']
  for (n, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if targets.contains env.header.moduleNames[i.toNat]! then
        if info.isAxiom then throwError "Own axiom {n}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\\t{env.header.moduleNames[i.toNat]!}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
''')
log=run('all-declarations',audit)
loaded=loads(log);save('actual-loader.json',loaded)
assert set(loaded)==set(resolved)
assert all(loaded[n]==d for n,d in old.items())
assert all(Path(loaded[m]['physical_object'])==OBJ/(m+'.olean')for m in MODS)
rows=[l.split('\t')[1:]for l in log.splitlines()if l.startswith('DECL\t')]
assert len(rows)==17 and len({r[1]for r in rows})==17
assert {m:sum(r[0]==m for r in rows)for m in MODS}==dict(CompactTranslationEscape=2,VerticalDisplacement=15)
assert sum(r[2]=='false'and r[3]=='false'for r in rows)==12
assert not any(r[3]=='true'for r in rows)
save('compiled-declarations.json',rows)
fresh={str(p):sha(p)for p in sorted(OBJ.rglob('*'))if p.is_file()and not p.is_symlink()}
save('fresh-object-artifacts.json',fresh)
after=hashes();save('hashes-after.json',after);assert before==after
for p,h in fresh.items():assert sha(p)==h
result=dict(pass_=True,status='INDEPENDENT_FRESH2_GATE_PASS',independent_verification=True,author_verification=False,reviewer_authored_targets=[],pass_status='PASS',fresh_sources=MODS,fresh_source_count=len(MODS),compiled_declarations=len(rows),public_declarations=sum(r[2]=='false'and r[3]=='false'for r in rows),per_module={m:sum(r[0]==m for r in rows)for m in MODS},all_standard_three_axioms=True,strict_own_safety=True,all_private_generated_included=True,private_count=0,internal_generated_count=5,old_research_modules_loaded=0,old_canonical_modules_loaded=0,reference_library_modules_loaded=0,actual_header_count=len(loaded),readonly_prerequisite_count=len(old),tracked_hash_count=len(before),hashes_unchanged=True,target_fallback_excluded=True,tool=cfg['tool'],scope=cfg.get('scope','Native cached prerequisites reused read-only; no full Mathlib rebuild.'),source_hashes={m:sha(p)for m,p in source.items()},runs=runs,toolchain_version=version.strip(),source_body_edits=False,old_closure_rebuilt=False,default_Lake_build_performed=False,canonical_integration_performed=False,compact_support_proved=False,full_geometric_squeeze_proved=False,LashofB_proved=False,original_poincare_complete=False)
result['pass']=result.pop('pass_');save('verification.json',result)
print('FINAL PASS',result['fresh_source_count'],len(rows),len(loaded),len(before),flush=True)
