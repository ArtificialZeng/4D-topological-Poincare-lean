"""Fresh targets and native all-declaration audit; prerequisite caches are read-only."""
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
from pathlib import Path
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
ROOT=W.parents[3]
EV=W/'evidence'
CFG=W/'environment.json'
MODS=['ParametricNormalization']
EV.mkdir(exist_ok=False)
OBJ=EV/'objects';OBJ.mkdir()
cfg=json.loads(CFG.read_text())
basepaths=[Path(s) for s in cfg['LEAN_PATH'].split(':')]
# The development prefix of the new targets is never an admissible fallback.
paths=[OBJ]+[p for p in basepaths if p!=W/'development-objects']
assert all(not(p/(m+'.olean')).exists() for p in paths[1:] for m in MODS)
e={**os.environ,'LEAN_PATH':':'.join(map(str,paths))}
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:e.pop(k,None)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,d:(EV/n).write_text(json.dumps(d,indent=2)+'\n')
spec=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
source={m:W.parent/(m+'.lean') for m in MODS}
search=list(map(Path,cfg['source_search_paths']))
search.insert(0,W)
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
resolved={}
def resolve(m):
 if m in resolved:return
 if m in source:p=source[m]
 else:
  f=Path(*m.split('.')).with_suffix('.lean')
  p=next((p/f for p in search if(p/f).is_file()),None)
  assert p,('missing source',m)
 resolved[m]=p.resolve()
 for d in imports(p):resolve(d)
for m in MODS:resolve(m)
save('headers.json',{m:str(p)for m,p in resolved.items()})
for p in source.values():
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',parser.without_comments(p.read_text()))
runs=[]
def run(stage,p,out=None):
 cmd=[cfg['tool'],'-DautoImplicit=false','--root='+str(p.parent),str(p)]
 if out:cmd+=['-o',str(out)]
 start=time.monotonic();r=subprocess.run(cmd,cwd=cfg['cwd'],env=e,capture_output=True,text=True)
 log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 row=dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-start)
 if out and r.returncode==0:row.update(output=str(out),sha256=sha(out))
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
PEER=ROOT/'research/terminal_codex_wave_20261018/proper_flow_review/resume-005'
receipt=json.loads((PEER/'root-acceptance.json').read_text())
assert receipt['status']=='ROOT_ACCEPTED'
assert sha(PEER/'verification.json')==receipt['verification_sha256']
assert sha(PEER/'REPORT.md')==receipt['report_sha256']
assert sha(PEER/'FINAL_REVIEW_FREEZE.json')==receipt['final_freeze_sha256']
accepted=json.loads((PEER/'evidence/actual-loader-provenance.json').read_text())
protected=json.loads((PEER/'FINAL_REVIEW_FREEZE.json').read_text())
protected=protected.get('artifacts',protected.get('files'))
assert protected
locked={}
for f,h in protected.items():
 pp=Path(f) if Path(f).is_absolute() else PEER/f
 expected=h.get('sha256')if isinstance(h,dict)else h
 assert sha(pp)==expected,('accepted frozen artifact changed',pp)
 locked[str(pp)]=expected
save('accepted-frozen-artifacts.json',locked)
for n,d in old.items():
 a=accepted[n]
 assert d['physical_object']==a['physical_object']and d['sha256']==a['sha256'],('peer object mismatch',n)
 assert str(resolved[n])==a['source']and sha(resolved[n])==a['source_sha256'],('peer source mismatch',n)
save('exact-accepted-reuse.json',dict(accepted_peer=str(PEER),matched_source_object_pairs=len(old),receipt_sha256=sha(PEER/'root-acceptance.json')))
assert sha(source['ParametricNormalization'])=='5d361d7229f8c1702b6c14d14cd8a066f4b04e5ab45faa87401b1f956d6a7bcd'
tracked={Path(f)for f in locked}|{PEER/'root-acceptance.json',PEER/'FINAL_REVIEW_FREEZE.json',PEER/'evidence/actual-loader-provenance.json',W.parent/'SOURCE_FREEZE.json'}|set(resolved.values())|{Path(cfg['tool']),Path(__file__),CFG,prior,ROOT/'research/build435stable/verify-current.py'}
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
save('compiled-declarations.json',rows)
after=hashes();save('hashes-after.json',after);assert before==after
result=dict(pass_=True,pass_status='PASS',fresh_sources=MODS,fresh_source_count=len(MODS),compiled_declarations=len(rows),public_declarations=sum(r[2]=='false'and r[3]=='false'for r in rows),per_module={m:sum(r[0]==m for r in rows)for m in MODS},all_standard_three_axioms=True,strict_own_safety=True,actual_header_count=len(loaded),readonly_prerequisite_count=len(old),tracked_hash_count=len(before),hashes_unchanged=True,target_fallback_excluded=True,tool=cfg['tool'],scope=cfg.get('scope','Native cached prerequisites reused read-only; no full Mathlib rebuild.'),source_hashes={m:sha(p)for m,p in source.items()},runs=runs)
result['pass']=result.pop('pass_');save('verification.json',result)
print('FINAL PASS',result['fresh_source_count'],len(rows),len(loaded),len(before),flush=True)
