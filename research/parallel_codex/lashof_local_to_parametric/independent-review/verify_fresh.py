"""Independent nonauthor fresh1/all-owned gate for actual finite parameter pasting.
Only this task directory is writable; native prerequisites reused read-only.
"""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time

sys.dont_write_bytecode = True
W = Path(__file__).resolve().parent
ROOT = W.parents[3]
AUTHOR = W.parent
EV = W/'evidence'
EV.mkdir(exist_ok=False)
OBJ = EV/'objects'
OBJ.mkdir(exist_ok=False)
assert not list(OBJ.iterdir())
BASE = ROOT/'research/parallel_codex/edwards_kirby_periodization/integration-relative-foundations'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel = lambda p: str(Path(p).relative_to(ROOT))
def save(n,d):
    (EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')

freeze = json.loads((W/'SOURCE_FREEZE.json').read_text())
mods = list(freeze['sources'])
assert mods == ['FiniteParameterPasting']
dev = json.loads((W/'environment.json').read_text())
native_paths = [Path(p) for p in dev['LEAN_PATH'].split(':') if '/research/' not in p and Path(p).is_dir()]
paths = [OBJ,*native_paths]
cfg = dict(tool=dev['tool'],cwd=dev['cwd'],LEAN_PATH=':'.join(map(str,paths)),
    source_search_paths=[str(AUTHOR),*[p for p in dev['source_search_paths'] if '/research/' not in p]],
    scope='Independent nonauthor fresh1 Mathlib-only complete source; exact accepted native source/cache reused read-only; no research or development fallback. Actual finite parameter pasting, not full Theorem C.')
save('environment.json',cfg)
env = os.environ.copy()
env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH'] = cfg['LEAN_PATH']
version = subprocess.run([cfg['tool'],'--version'],capture_output=True,text=True,env=env)
version_log = version.stdout+version.stderr
(EV/'compiler-version.log').write_text(version_log)
assert version.returncode == 0 and version_log.strip() == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'

receipt = json.loads((BASE/'root-acceptance.json').read_text())
assert receipt['status'] == 'ROOT_ACCEPTED' and receipt['canonical_modules'] == 750
for n,k in [('verification.json','verification_sha256'),('promotion.json','promotion_sha256')]:
    assert sha(BASE/n) == receipt[k],n
old_artifacts = {}
for n,h in json.loads((BASE/'FINAL_PROMOTION_FREEZE.json').read_text())['files'].items():
    q = Path(n) if Path(n).is_absolute() else BASE/n
    assert sha(q) == h,('accepted frozen artifact',n)
    old_artifacts[rel(q)] = h
save('accepted-frozen-artifacts.json',old_artifacts)
assert sha(AUTHOR/'FINAL_FREEZE.json') == 'cfcb778eb3e81decdc916e28b7535be8e2b9bfa751fe4a9688f6be6d76f71dfb'
author_artifacts = {}
for n,h in json.loads((AUTHOR/'FINAL_FREEZE.json').read_text())['files'].items():
    q = Path(n) if Path(n).is_absolute() else ROOT/n
    assert sha(q) == h,('author frozen artifact',n)
    author_artifacts[rel(q)] = h
save('author-frozen-artifacts.json',author_artifacts)

accepted_loader = json.loads((BASE/'default-native-loader.json').read_text())
accepted_cache = json.loads((BASE/'fresh-native-cache-reuse.json').read_text())
accepted_hashes = json.loads((BASE/'hashes-after-default.json').read_text())

spec = importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
search = list(map(Path,cfg['source_search_paths']))
resolved = {}
def imports(p):
    out=[];prelude=False
    for line in parser.without_comments(p.read_text()).splitlines():
        line=line.strip()
        if not line or line=='module':continue
        if line=='prelude':prelude=True;continue
        m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
        if not m:break
        out.extend(m[1].split())
    if not prelude and 'Init' not in out:out.insert(0,'Init')
    return out
def resolve(n):
    if n in resolved:return
    f=Path(*n.split('.')).with_suffix('.lean')
    p=next((d/f for d in search if (d/f).is_file()),None)
    assert p is not None,('missing source',n)
    resolved[n]=p.resolve()
    for d in imports(p):resolve(d)
for m,d in freeze['sources'].items():
    source=ROOT/d['source'];assert sha(source)==d['sha256'],m
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(source.read_text()))
    assert all(not (p/(m+'.olean')).exists() for p in paths),('target fallback',m)
    resolve(m);assert resolved[m]==source.resolve()
assert not any(n.startswith(('Poincare4D.','DifferentialGeometry.')) for n in resolved)
assert not any('/research/' in str(p) for n,p in resolved.items() if n not in mods)
save('real-headers.json',{n:rel(p) for n,p in resolved.items()})
runs=[]
def run(stage,p,output=None):
    cmd=[cfg['tool'],'-DautoImplicit=false','--root='+str(p.parent),str(p)]
    if output:cmd+=['-o',str(output)]
    start=time.monotonic();q=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
    log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
    row=dict(stage=stage,command=cmd,exit_code=q.returncode,output_bytes=len(log.encode()),
        warning_count=len(re.findall(r'\bwarning:',log)),seconds=time.monotonic()-start)
    if output and q.returncode==0:row.update(output=rel(output),object_sha256=sha(output))
    runs.append(row);save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
    assert q.returncode==0 and 'warning:' not in log and 'error:' not in log,log[-6000:]
    if output:assert not log,log
    return log
loader='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
def loaders(log):
    out={}
    for line in log.splitlines():
        v=line.split('\t')
        if v[0]!='LOAD':continue
        assert len(v)==3 and v[1] not in out
        out[v[1]]=dict(selected_path=v[2],resolved_path=str(Path(v[2]).resolve()),sha256=sha(v[2]))
    return out
prior=EV/'PriorLoader.lean';prior.write_text(''.join('import '+n+'\n' for n in imports(resolved[mods[0]]))+loader)
old=loaders(run('prior-loader',prior));assert set(old)==set(resolved)-set(mods)
cache={};tracked=set(resolved.values())|{Path(cfg['tool']),Path(__file__).resolve(),W/'SOURCE_FREEZE.json',
    AUTHOR/'PLAN.md',EV/'environment.json',EV/'compiler-version.log',prior,
    ROOT/'research/build435stable/verify-current.py'}
for n,d in old.items():
    assert n in accepted_loader and n in accepted_cache,('unaccepted native module',n)
    a=accepted_cache[n];s=resolved[n];q=Path(d['resolved_path'])
    assert Path(accepted_loader[n]).resolve()==q and Path(a['object']).resolve()==q,n
    assert d['sha256']==a['sha256'] and sha(s)==accepted_hashes[str(s)],n
    assert Path(a['source']).resolve()==s,n
    family={q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}
    family={p.resolve() for p in family if p.is_file()}
    for p in family:
        assert str(p) in accepted_hashes and sha(p)==accepted_hashes[str(p)],('unaccepted native sidecar',p)
    tracked.update(family)
    cache[n]=dict(source=rel(s),source_sha256=sha(s),**d,artifacts={rel(p):sha(p) for p in sorted(family)},
        exact_root_accepted_canonical750_source_object_family_match=True,reused_readonly_not_freshly_built=True)
save('cache-reuse.json',cache);save('prior-loader.json',old)
all_probe=EV/'AllDeclarations.lean'
all_probe.write_text('import FiniteParameterPasting\n'+loader+'''
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `FiniteParameterPasting then
        if info.isAxiom then throwError "Own axiom {n}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\\t{env.header.moduleNames[i.toNat]!}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
''')
tracked.add(all_probe)
tracked.update(ROOT/n for n in old_artifacts)
tracked.update(ROOT/n for n in author_artifacts)
tracked.update([AUTHOR/'FINAL_FREEZE.json',AUTHOR/'SOURCE_FREEZE.json',W/'environment.json',W/'semantic-review.json',W/'PLUMBING_REUSE.json',W/'preflight-history.json'])

for n in ['root-acceptance.json','FINAL_PROMOTION_FREEZE.json','default-native-loader.json','fresh-native-cache-reuse.json','hashes-after-default.json']:
    tracked.add(BASE/n)
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',
        *[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]]:
    for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (d/n).is_file():tracked.add((d/n).resolve())
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before)
for m in mods:run(m,resolved[m],OBJ/(m+'.olean'))
log=run('all-declarations',all_probe);loaded=loaders(log)
assert set(loaded)==set(resolved) and all(loaded[n]==d for n,d in old.items())
for m in mods:
    p=OBJ/(m+'.olean');assert p.is_file() and not p.is_symlink()
    assert Path(loaded[m]['selected_path'])==p and Path(loaded[m]['resolved_path'])==p
rows=[l.split('\t')[1:] for l in log.splitlines() if l.startswith('DECL\t')]
assert rows and all(r[0]=='FiniteParameterPasting' for r in rows)
assert len({r[1] for r in rows})==len(rows)
save('all-compiled-declarations.json',rows);save('actual-loader.json',loaded)
fresh_family={rel(p):sha(p) for p in sorted(OBJ.rglob('*')) if p.is_file() and not p.is_symlink()}
save('fresh-object-artifacts.json',fresh_family)

after=hashes();save('hashes-after.json',after);assert before==after
v=dict(status='INDEPENDENT_FRESH1_GATE_PASS',author_verification=False,independent_verification=True,
    recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),fresh_whole_sources=len(mods),
    whole_source_zero_diagnostics=True,all_compiled_declarations=len(rows),
    public_count=sum(r[2]=='false' and r[3]=='false' for r in rows),
    internal_count=sum(r[2]=='true' for r in rows),private_count=sum(r[3]=='true' for r in rows),
    all_owned_private_generated_audited=True,unsafe_partial_implemented_by_and_own_axioms_rejected=True,
    allowed_axioms=['propext','Classical.choice','Quot.sound'],actual_loader_count=len(loaded),
    recursive_headers_exact_actual_loader_match=True,reused_native_source_object_family_exact_accepted_count=len(old),
    research_object_reuse_count=0,initial_target_objects_empty=True,development_and_author_target_fallback_excluded=True,
    tracked_hash_count=len(before),hashes_unchanged=True,accepted_frozen_artifacts_checked=len(old_artifacts),author_frozen_artifacts_checked=len(author_artifacts),reviewer_authored_targets=[],
    source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),toolchain=version_log.strip(),runs=runs,
    actual_finite_total_homeomorphism_produced=True,
    finite_interval_agreement_and_support_proved=True,nonconstant_pasted_translation_witness=True,
    TheoremC_proved=False,cubical_local_sections_assembled=False,
    native_closure_freshly_rebuilt=False,default_Lake_build_performed=False,canonical_integration_performed=False,
    original_poincare_complete=False)
v['pass']=True;save('verification.json',v)
print('PASS',len(rows),len(loaded),len(before),flush=True)
