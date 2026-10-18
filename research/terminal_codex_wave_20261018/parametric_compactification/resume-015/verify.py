"""Author fresh gate, guarded by exact root acceptance of the root fresh3 peer.

Mechanical infrastructure follows this worker's frozen resume-014 gate and
the frozen root fresh3 reader. No prerequisite body is edited or rebuilt.
Only the new recentered theorem is compiled into an empty output prefix.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
R = Path(__file__).resolve().parent; ROOT = R.parents[3]
A = ROOT / 'research/parallel_codex/edwards_kirby_local_ambient_extension'
PEER = A / 'independent-review'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel = lambda p: str(Path(p).relative_to(ROOT))
def full(p, base=ROOT):
    p = Path(p)
    return p if p.is_absolute() else base / p
def read(p): return json.loads(p.read_text())
def progress(m, **kw):
    p = dict(status='in_progress',milestone=m,model='gpt-6.1-sol',model_reasoning_effort='max',
        write_scope='resume-015 only',author=True,original_poincare_complete=False,
        updated_utc=datetime.now(timezone.utc).isoformat(), **kw)
    for n in ['PROGRESS.json','progress.json']:(R/n).write_text(json.dumps(p,indent=2)+'\n')

# This guard is deliberately before creation of the final evidence/output tree.
receipt = read(PEER / 'root-acceptance.json')
assert receipt['status'] == 'ROOT_ACCEPTED'
vf = next((PEER/n for n in ['verification.json','evidence/verification.json']
    if (PEER/n).is_file() and sha(PEER/n)==receipt['verification_sha256']),None)
assert vf, 'exact root-accepted combined verification required'
assert read(PEER/'evidence/verification.json')['status']=='INDEPENDENT_FRESH3_GATE_PASS'
ff = next((PEER/n for n in ['FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json']
    if (PEER/n).is_file() and sha(PEER/n)==receipt['final_freeze_sha256']),None)
assert ff, 'exact root-accepted peer final freeze required'
frozen = read(ff); inventory = frozen.get('artifacts',frozen.get('files'))
assert inventory, 'unrecognized accepted freeze inventory'
controls = {PEER/'root-acceptance.json',vf,PEER/'evidence/verification.json',ff,PEER/'INPUT_LOCK.json',PEER/'SOURCE_FREEZE.json',
    PEER/'evidence/environment.json',PEER/'evidence/real-headers.json',PEER/'evidence/actual-loader.json',
    PEER/'evidence/hashes-before.json',PEER/'evidence/hashes-after.json',PEER/'evidence/fresh-object-artifacts.json'}
for n,d in inventory.items():
    p = full(n, PEER) if not str(n).startswith('research/') else ROOT/n
    assert sha(p)==(d['sha256'] if isinstance(d,dict) else d), ('accepted frozen artifact drift',n)
    controls.add(p.resolve())
for n,d in frozen.get('accepted_symlinks',{}).items():
    p=PEER/n
    assert p.is_symlink() and str(p.resolve())==d['target'] and sha(p)==d['sha256'], ('accepted symlink drift',n)
deps = []
for p,v in [(ROOT/'research/parallel_codex/edwards_kirby_finite_deformation/independent-review','evidence/verification.json'),
    (ROOT/'research/parallel_codex/compact_isotopy_image/independent-review','evidence/verification.json'),
    (ROOT/'research/terminal_codex_wave_20261018/proper_flow_review/resume-005','verification.json')]:
    rec=read(p/'root-acceptance.json');assert rec['status']=='ROOT_ACCEPTED' and rec['verification_sha256']==sha(p/v)
    controls.update([p/'root-acceptance.json',p/v])
    deps.append(dict(root_receipt=rel(p/'root-acceptance.json'),root_receipt_sha256=sha(p/'root-acceptance.json'),verification_sha256=sha(p/v)))
sf=read(R/'SOURCE_FREEZE.json');own=list(sf['sources'])
assert own==['RecenteredLocalAmbientExtension'] and sf['source_bodies_stopped']
assert all(sha(full(d['source']))==d['sha256'] for d in sf['sources'].values())
rootfreeze=read(A/'SOURCE_FREEZE.json')
assert sha(A/'SOURCE_FREEZE.json')==sf['root_two_source_freeze']['sha256']
assert all(sha(ROOT/n)==h for n,h in rootfreeze['sources'].items())
peer_sf=read(PEER/'SOURCE_FREEZE.json')['sources']
assert set(peer_sf)=={'FiniteSourceChange','LocalAmbientExtension','OpenSubsetIdentityExtension'}
for m,d in peer_sf.items():assert sha(ROOT/d['source'])==d['sha256']
assert peer_sf['OpenSubsetIdentityExtension']['sha256']=='6e661824aec5216e05e4a9f19fbd306037f9905c669bbd386e28c684939ce4fa'
initial_body_freeze=R/'development/BODY_FREEZE.json'
assert not initial_body_freeze.exists()
initial_body_freeze.write_bytes((R/'SOURCE_FREEZE.json').read_bytes())
sf.update(status='AUTHOR_SOURCE_FROZEN_EXACT_PREREQUISITE_RECEIPTS_PRESENT',development_only=False,
    final_gate_started=True,root_fresh3_receipt_sha256=sha(PEER/'root-acceptance.json'),
    gate_started_utc=datetime.now(timezone.utc).isoformat())
(R/'SOURCE_FREEZE.json').write_text(json.dumps(sf,indent=2)+'\n')
EV=R/'evidence';EV.mkdir(exist_ok=False)
OBJ=R/'objects';OBJ.mkdir(exist_ok=False);assert not list(OBJ.iterdir())
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
pcfg=read(PEER/'evidence/environment.json');TOOL=Path(pcfg['tool']);CWD=Path(pcfg['cwd'])
assert TOOL==ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean' and CWD==ROOT/'stable435/formal'
base=list(map(Path,pcfg['LEAN_PATH'].split(':')))
assert all('development' not in str(p) for p in base)
assert base[0].is_relative_to(PEER) and all(not (p/'RecenteredLocalAmbientExtension.olean').exists() for p in base)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join(map(str,[OBJ,*base]))
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=env['LEAN_PATH'],
    source_resolution='Current source freeze plus exact accepted peer real-header source map; no source search fallback.',
    output_initially_empty=True,development_and_author_target_fallback_excluded=True))
parserpath=ROOT/'research/build435stable/verify-current.py'
sp=importlib.util.spec_from_file_location('source_comment_parser',parserpath)
parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
def imports(p):
    out=[];pre=False
    for line in parser.without_comments(p.read_text()).splitlines():
        line=line.strip()
        if not line or line=='module':continue
        if line=='prelude':pre=True;continue
        m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
        if not m:break
        out.extend(m[1].split())
    if not pre and 'Init' not in out:out.insert(0,'Init')
    return out
ph=read(PEER/'evidence/real-headers.json');pl=read(PEER/'evidence/actual-loader.json')
pa=read(PEER/'evidence/hashes-after.json');pb=read(PEER/'evidence/hashes-before.json');assert pa==pb
bank={str(ROOT/n):h for n,h in pa.items()}
for files in read(PEER/'evidence/fresh-object-artifacts.json').values():
    for n,h in files.items():bank[str(PEER/n)]=h
bank.update(read(PEER/'INPUT_LOCK.json')['accepted_artifact_hashes'])
resolved={};headers={};order=[]
def resolve(n):
    if n in resolved:return
    if n in own:p=full(sf['sources'][n]['source'])
    else:
        assert n in ph and n in pl, ('unaccepted source/module',n)
        p=ROOT/ph[n]['source'];assert sha(p)==pa[rel(p)], ('accepted source drift',n)
    resolved[n]=p.resolve();headers[n]=imports(p)
    if n not in own:assert headers[n]==ph[n]['imports'], ('real header drift',n)
    for d in headers[n]:resolve(d)
    order.append(n)
for n in own:
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(full(sf['sources'][n]['source']).read_text()))
    resolve(n)
tracked=set(resolved.values())|controls|{TOOL,Path(__file__).resolve(),parserpath,R/'SOURCE_FREEZE.json',
    R/'source-sha256.txt',A/'SOURCE_FREEZE.json',EV/'environment.json'}
expected={}
for n in order:
    if n in own:continue
    d=pl[n];p=Path(d['resolved_path'])
    assert sha(p)==d['sha256'], ('accepted object drift',n)
    family={p,*p.parent.glob(p.name+'.*'),*p.parent.glob(p.stem+'.ir*'),*p.parent.glob(p.stem+'.ilean')}
    family={q.resolve() for q in family if q.is_file()}
    assert all(str(q) in bank and sha(q)==bank[str(q)] for q in family), ('unreceipted companion',n)
    tracked.update(family)
    expected[n]=dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),
        accepted_loader=d,artifacts={rel(q):sha(q) for q in sorted(family)},
        provenance='Read-only exact root-accepted near-inclusion fresh3 and its accepted source/object-family closure; not rebuilt or recensused here.')
save('accepted-prerequisite-pairs.json',expected)
save('prerequisite-receipts.json',dict(root_fresh3_receipt=rel(PEER/'root-acceptance.json'),root_fresh3_receipt_sha256=sha(PEER/'root-acceptance.json'),
    root_fresh3_final_freeze=rel(ff),root_fresh3_final_freeze_sha256=sha(ff),
    checked_peer_regular_artifacts=len(inventory),other_root_accepted_receipts=deps,
    prior_authorship_disclosure='This worker authored OpenSubsetIdentityExtension; its independent root fresh3 acceptance is reused, not represented as this worker peer-reviewing its own source.'))
save('real-headers.json',{n:dict(source=rel(resolved[n]),imports=headers[n]) for n in order})
loader='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
prior_input=EV/'prior-loader.input';prior_input.write_text('import LocalAmbientExtension\n'+loader)
audit_input=EV/'all-owned.input';audit_input.write_text('import RecenteredLocalAmbientExtension\n'+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`RecenteredLocalAmbientExtension]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        if ci.isAxiom then throwError "Own axiom {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        count := count + 1
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
  liftIO <| IO.println s!"OWNER\tRecenteredLocalAmbientExtension\t{count}"
''')
sig_input=EV/'signature.input';sig_input.write_text('import RecenteredLocalAmbientExtension\n#check @EdwardsKirbyLocalAmbientExtension.exists_recentered_local_ambient_extension\n')
tracked.update([prior_input,audit_input,sig_input])
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',*[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]]:
    for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (d/n).is_file():tracked.add((d/n).resolve())
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
print('Accepted prerequisites locked',len(expected),'Hashing',len(tracked),flush=True)
before=hashes();save('hashes-before.json',before)
progress('exact_prerequisite_receipts_present_fresh_gate_running',development_only=False,accepted_prerequisites=len(expected),tracked_hash_count=len(before))
runs=[]
def run(stage,p,output=None):
    cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
    if output:
        assert not output.exists() and not output.is_symlink()
        cmd+=['--root='+str(R),str(p),'-o',str(output)];data=None
    else:cmd+=['--stdin'];data=p.read_text()
    t=time.monotonic();q=subprocess.run(cmd,input=data,cwd=CWD,env=env,capture_output=True,text=True)
    log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
    row=dict(stage=stage,command=cmd,exit_code=q.returncode,warning_count=log.count('warning:'),output_bytes=len(log.encode()),seconds=time.monotonic()-t)
    if output:row.update(output=str(output),output_initially_absent=True,source_sha256=sha(p),object_sha256=sha(output) if q.returncode==0 else None)
    else:row.update(input_sha256=sha(p),reader_emits_no_object=True)
    runs.append(row);save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
    assert q.returncode==0 and 'warning:' not in log and 'error:' not in log,(stage,log[-20000:])
    if output:assert not log
    return log
def loads(log):
    out={}
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _,n,p=line.split('\t');assert n not in out
            out[n]=dict(selected_path=p,resolved_path=str(Path(p).resolve()),sha256=sha(p))
    return out
old=loads(run('prior-loader',prior_input));assert set(old)==set(expected)
for n,d in old.items():assert d==pl[n], ('peer actual-loader identity drift',n)
save('prior-loader.json',old)
fresh={}
for n in own:
    obj=OBJ/(n+'.olean');run('compile-'+n,resolved[n],obj)
    fresh[n]={rel(p):sha(p) for p in sorted(OBJ.iterdir()) if p.is_file()}
save('fresh-artifacts-immediate.json',fresh)
log=run('all-owned',audit_input);loaded=loads(log);assert set(loaded)==set(resolved)
for n,d in old.items():assert loaded[n]==d
for n in own:assert Path(loaded[n]['selected_path'])==OBJ/(n+'.olean') and not Path(loaded[n]['selected_path']).is_symlink()
decl=[];owners={}
for line in log.splitlines():
    if line.startswith('DECL\t'):
        _,m,n,i,pr,a=line.split('\t');axs=[x.strip() for x in a.strip('[]').split(',') if x.strip()]
        assert set(axs)<={'propext','Classical.choice','Quot.sound'}
        decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=axs))
    elif line.startswith('OWNER\t'):
        _,m,c=line.split('\t');owners[m]=int(c)
assert decl and set(owners)==set(own) and len(decl)==len({d['name'] for d in decl})==sum(owners.values())
save('compiled-declarations.json',decl);save('compiled-owner-counts.json',owners);save('actual-loader.json',loaded)
(R/'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tinternal\tprivate\taxioms\n'+''.join('\t'.join([d['module'],d['name'],str(d['internal']),str(d['private']),','.join(d['axioms'])])+'\n' for d in decl))
run('signature',sig_input)
for files in fresh.values():
    for p,h in files.items():assert sha(ROOT/p)==h
after=hashes();save('hashes-after.json',after);assert before==after
version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
save('native-verification.json',dict(status='AUTHOR_NATIVE_PASS_HANDOFF_PENDING',model='gpt-6.1-sol',model_reasoning_effort='max',
    toolchain=version,fresh_sources=1,fresh_modules=own,source_sha256=sf['sources'][own[0]]['sha256'],
    all_owned_count=len(decl),public_count=sum(not d['internal'] and not d['private'] for d in decl),
    private_count=sum(d['private'] for d in decl),generated_nonprivate_count=sum(d['internal'] and not d['private'] for d in decl),
    internal_count_includes_private=sum(d['internal'] for d in decl),compiled_counts=owners,
    native_setExporting_false=True,all_owned_private_generated_audited=True,
    own_axiom_unsafe_partial_implemented_by_rejected=True,axioms=sorted({a for d in decl for a in d['axioms']}),
    fresh_whole_source_zero_diagnostics=True,actual_loader_count=len(loaded),accepted_prerequisite_pairs=len(old),
    recursive_real_headers_match_actual_loader=True,no_author_development_new_target_fallback=True,
    prerequisites_exact_root_accepted=True,root_fresh3_acceptance_sha256=sha(PEER/'root-acceptance.json'),
    tracked_hash_count=len(before),hashes_unchanged=True,fresh_artifacts_unchanged_after_audit=True,
    prior_authorship_disclosed=True,old_sources_rebuilt=False,old_declarations_reaudited=False,
    stdin_audit_readers_emit_no_object=True,default_Lake_build_performed=False,canonical_integration_performed=False,
    independent_review_performed=False,root_acceptance_claimed=False,original_poincare_complete=False,
    write_scope='resume-015 only',runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat()))
progress('fresh_all_owned_std3_pass_final_handoff_pending',development_only=False,all_owned=len(decl),actual_loader_count=len(loaded),tracked_hash_count=len(before))
print('AUTHOR NATIVE PASS',len(decl),len(loaded),len(before),flush=True)
