"""Independent fresh2 gate, mechanically reusing accepted ownership/receipt plumbing.
Only actually selected source/object families and small receipt controls are hashed.
Old manifests authenticate these pairs; old proof batches are not rebuilt/recensused.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
A=ROOT/'research/parallel_codex/lashof_good_position_gluing'
EV=R/'evidence';OBJ=R/'objects'
MODS=['RegularFamilyOperations','GoodPositionGluing']
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
def full(p,base=ROOT):
    p=Path(p)
    if p.is_absolute():return p
    return ROOT/p if str(p).startswith(('research/','stable435/','toolchains/')) else base/p
def save(n,d): (EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def progress(s,**kw):
    d=load(R/'progress.json');d.update(status='INDEPENDENT_FRESH_TWO_RUNNING',milestone=s,
        updated_utc=datetime.now(timezone.utc).isoformat(),**kw)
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

assert not EV.exists() and not OBJ.exists()
sf=load(R/'SOURCE_FREEZE.json')
assert sha(A/'FINAL_ARTIFACT_FREEZE.json')==sf['author_final_manifest_sha256']
assert sha(A/'evidence/verification.json')==sf['author_verification_sha256']
fixed=load(R/'author-before.json');assert all(sha(full(n))==h for n,h in fixed.items())
prior=load(R/'prior-receipt-before.json');assert all(sha(full(n))==h for n,h in prior.items())
controls={R/'SOURCE_FREEZE.json',R/'author-before.json',R/'prior-receipt-before.json',
    R/'semantic-read-source.json',R/'semantic-reference-lock.json',R/'prerequisite-authorship.json',
    R/'prepare.py',Path(__file__).resolve(),A/'environment.json'}
controls.update(full(n) for n in fixed);controls.update(full(n) for n in prior)

def pack(peer):
    receipt=load(peer/'root-acceptance.json');assert receipt['status'].startswith('ROOT_ACCEPTED')
    vf=next(p for n in ['verification.json','evidence/verification.json']
        if (p:=peer/n).is_file() and sha(p)==receipt['verification_sha256'])
    fk=receipt.get('final_freeze_sha256',receipt.get('freeze_sha256'))
    ff=next(p for n in ['FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json'] if (p:=peer/n).is_file() and sha(p)==fk)
    assert sha(peer/'REPORT.md')==receipt['report_sha256']
    frozen=load(ff);inventory=frozen.get('files',frozen.get('artifacts'))
    def bind(p):
        candidates=[h['sha256'] if isinstance(h,dict) else h for n,h in inventory.items()
                    if full(n,peer).resolve()==p.resolve()]
        assert candidates and sha(p) in candidates,('Peer control not bound by accepted freeze',str(p))
        controls.add(p)
    lp=next(peer/n for n in ['evidence/actual-loader.json','evidence/actual-loader-provenance.json'] if (peer/n).is_file())
    hp=next(peer/n for n in ['evidence/real-headers.json','evidence/source-resolution.json'] if (peer/n).is_file())
    before=peer/'evidence/hashes-before.json';after=peer/'evidence/hashes-after.json'
    for p in [lp,hp,before,after]:bind(p)
    assert load(before)==load(after)
    bank={str(full(n).resolve()):h for n,h in load(after).items()}
    # Fresh accepted peer output objects were absent from their before-map.
    for n,h in inventory.items():bank[str(full(n,peer).resolve())]=h['sha256'] if isinstance(h,dict) else h
    controls.update([peer/'root-acceptance.json',vf,peer/'REPORT.md',ff])
    return dict(path=peer,receipt=receipt,loader=load(lp),headers=load(hp),bank=bank,
                freeze_sha256=sha(ff),root_receipt_sha256=sha(peer/'root-acceptance.json'))
peers=[pack(ROOT/'research/parallel_codex/lashof_handle_contract_independent'),
       pack(ROOT/'research/parallel_codex/lashof_time_cover/independent-review')]
sources={};candidates={}
for peer in peers:
    for n,h in peer['headers'].items():
        p=full(h['source'] if isinstance(h,dict) else h).resolve()
        if n in sources:assert sources[n]==p,('Accepted source conflict',n)
        sources[n]=p
        old=peer['loader'][n]
        physical=Path(old.get('physical_object',old.get('resolved_path',old.get('selected_path')))).resolve()
        digest=old.get('sha256',old.get('object_sha256'))
        candidates.setdefault(n,[]).append((peer,physical,digest))
for n in MODS:
    p=A/(n+'.lean');assert sha(p)==sf['sources'][n]['sha256']
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',clean(p.read_text()))
    sources[n]=p
assert set(A.glob('*.lean'))=={sources[n] for n in MODS}
resolved={};edges={}
def visit(n):
    if n in resolved:return
    p=sources[n];resolved[n]=p;edges[n]=imports(p)
    for d in edges[n]:visit(d)
for n in MODS:visit(n)
cfg=load(A/'environment.json');TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
assert TOOL==ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
assert CWD==ROOT/'stable435/formal'
base=[Path(d) for d in cfg['LEAN_PATH'].split(':')]
assert all(not p.is_relative_to(A) and 'development' not in str(p) for p in base)
assert all(not (p/(n+'.olean')).exists() for p in base for n in MODS)
matched={};tracked=set(resolved.values())|controls|{TOOL}
for n,p in sorted(resolved.items()):
    if n in MODS:continue
    frag=Path(*n.split('.')).with_suffix('.olean')
    selected=next((d/frag for d in base if (d/frag).is_file()),None);assert selected,('No object',n)
    physical=selected.resolve();sh=sha(p);oh=sha(physical)
    valid=[peer for peer,old,oldhash in candidates[n]
           if old==physical and oldhash==oh and peer['bank'].get(str(p))==sh]
    assert valid,('No exact accepted source/object pair',n)
    family={physical,*physical.parent.glob(physical.name+'.*'),*physical.parent.glob(physical.stem+'.ir*'),
            *physical.parent.glob(physical.stem+'.ilean')}
    family={q.resolve() for q in family if q.is_file()}
    artifacts={}
    for q in family:
        h=sha(q);assert any(peer['bank'].get(str(q))==h for peer in valid),('Unaccepted loaded companion',n,str(q))
        artifacts[rel(q)]=h;tracked.add(q)
    matched[n]=dict(source=rel(p),source_sha256=sh,selected_path=str(selected),physical_object=str(physical),
        sha256=oh,accepted_by=[rel(peer['path']) for peer in valid],artifacts=artifacts)
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',
          *[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]]:
    for n in ['lean-toolchain','lakefile.lean','lakefile.toml','lake-manifest.json']:
        if (d/n).is_file():tracked.add((d/n).resolve())
EV.mkdir();OBJ.mkdir();assert not list(OBJ.iterdir())
env=os.environ.copy()
for n in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(n,None)
env['LEAN_PATH']=':'.join(map(str,[OBJ,*base]))
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=env['LEAN_PATH'],
    own_prefix_initially_absent_and_empty=True,target_fallbacks=[],author_target_objects_excluded=True,
    accepted_peer_maps_are_source_authority=True,old_batch_audit_or_rebuild=False))
save('real-headers.json',{n:dict(source=rel(p),imports=edges[n]) for n,p in resolved.items()})
save('accepted-prerequisite-pairs.json',matched)
save('accepted-receipts.json',{rel(p['path']):dict(status=p['receipt']['status'],
    root_receipt_sha256=p['root_receipt_sha256'],final_freeze_sha256=p['freeze_sha256']) for p in peers})
tracked.add(EV/'environment.json')
loader='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
deps=list(dict.fromkeys(d for n in MODS for d in edges[n] if d not in MODS))
prior_input=EV/'prior-loader.input';prior_input.write_text(''.join('import '+n+'\n' for n in deps)+loader)
audit=EV/'all-owned.input';audit.write_text(''.join('import '+n+'\n' for n in MODS)+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`RegularFamilyOperations, `GoodPositionGluing]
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
signature=EV/'signature.input';signature.write_text('import GoodPositionGluing\n#check @LashofGoodPosition.exists_good_position_extension\n')
tracked.update([prior_input,audit,signature])
snapshot=lambda:{rel(p):sha(p) for p in sorted(tracked)}
print('Selected accepted pairs',len(matched),'fixed inputs',len(tracked),flush=True)
before=snapshot();save('hashes-before.json',before)
progress('Exact selected prerequisites locked; fresh2 and native private/generated audit starting.',fresh_compile_started=True)
runs=[]
def run(stage,p,output=None):
    cmd=[str(TOOL),'-DautoImplicit=false']
    if output:
        assert not output.exists();cmd+=['--root='+str(A),str(p),'-o',str(output)];data=None
    else:cmd+=['--stdin'];data=p.read_text()
    t=time.monotonic();q=subprocess.run(cmd,input=data,cwd=CWD,env=env,capture_output=True,text=True)
    log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
    d=dict(stage=stage,command=cmd,exit_code=q.returncode,warning_count=log.count('warning:'),output_bytes=len(log.encode()),seconds=time.monotonic()-t)
    if output and output.exists():d.update(object=rel(output),object_sha256=sha(output),source=rel(p),source_sha256=sha(p),initially_absent=True)
    else:d.update(input_sha256=sha(p),reader_emits_no_object=True)
    runs.append(d);save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
    assert q.returncode==0 and not d['warning_count'] and 'error:' not in log,log[-20000:]
    if output:assert log==''
    return log
def loads(log):
    out={}
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _,n,p=line.split('\t');assert n not in out
            out[n]=dict(selected_path=p,physical_object=str(Path(p).resolve()),sha256=sha(p))
    return out
old=loads(run('prior-loader',prior_input));assert set(old)==set(matched)
for n,d in old.items():assert all(d[k]==matched[n][k] for k in d)
save('prior-loader.json',old)
fresh={}
for n in MODS:
    out=OBJ/(n+'.olean');run(n,resolved[n],out)
    assert not out.is_symlink()
    author=A/'evidence/objects'/(n+'.olean')
    assert sha(out)==sha(author)==load(A/'FINAL_ARTIFACT_FREEZE.json')['files']['evidence/objects/'+n+'.olean']
    fresh[n]=dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),object=rel(out),sha256=sha(out),equals_author_certified=True)
    progress('Complete fresh source compiled: '+n,compiled_source_count=len(fresh))
save('fresh-object-identities.json',fresh)
log=run('all-owned',audit);actual=loads(log);assert set(actual)==set(resolved)
for n,d in old.items():assert actual[n]==d
for n in MODS:assert actual[n]['selected_path']==actual[n]['physical_object']==str(OBJ/(n+'.olean'))
rows=[];owners={}
for line in log.splitlines():
    if line.startswith('DECL\t'):
        _,m,n,i,pr,ax,u,partial,impl,a=line.split('\t');assert ax==u==partial==impl=='false'
        axs=[x.strip() for x in a.strip('[]').split(',') if x.strip()]
        assert set(axs)<={'propext','Classical.choice','Quot.sound'}
        rows.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=axs,
            own_axiom=False,unsafe=False,partial=False,implemented_by=False))
    elif line.startswith('OWNER\t'):
        _,m,count=line.split('\t');owners[m]=int(count)
assert rows and len(rows)==len({d['name'] for d in rows})==sum(owners.values()) and set(owners)==set(MODS)
assert all(sum(d['module']==n for d in rows)==owners[n] for n in MODS)
author_rows=load(A/'evidence/compiled-declarations.json')
key=lambda d:(d['module'],d['name'],d['internal'],d['private'],sorted(d['axioms']))
parsed_author=[dict(module=d[0],name=d[1],internal=d[2]=='true',private=d[3]=='true',
    axioms=[s.strip() for s in d[4].strip('[]').split(',') if s.strip()]) for d in author_rows]
assert sorted(map(key,rows))==sorted(map(key,parsed_author))
save('compiled-declarations.json',rows);save('module-census.json',owners);save('actual-loader.json',actual)
run('signature',signature)
after=snapshot();save('hashes-after.json',after);assert before==after
for label,name in [('author','author-before.json'),('prior-receipt','prior-receipt-before.json')]:
    fixed=load(R/name);current={n:sha(full(n)) for n in fixed};assert current==fixed
    (R/(label+'-after.json')).write_text(json.dumps(current,indent=2)+'\n')
version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
save('native-verification.json',dict(status='INDEPENDENT_NATIVE_PASS_REPORT_FINALIZATION_PENDING',
    model='gpt-6.1-sol',model_reasoning_effort='max',toolchain=version,fresh_whole_sources=2,
    source_order=MODS,all_owned=len(rows),module_census=owners,
    private_count=sum(d['private'] for d in rows),internal_count=sum(d['internal'] for d in rows),
    private_internal_intersection=sum(d['private'] and d['internal'] for d in rows),
    noninternal_nonprivate_count=sum(not d['private'] and not d['internal'] for d in rows),
    actual_axioms=sorted({a for d in rows for a in d['axioms']}),std3=True,strict_native_safety=True,
    native_setExporting_false=True,all_owned_private_generated_public_checked=True,
    actual_loader_count=len(actual),real_source_headers=len(resolved),accepted_prerequisite_pairs=len(matched),
    all_actual_loader_source_object_pairs_checked=True,all_fresh_objects_equal_author_certified=True,
    all_native_census_names_match_author=True,tracked_hash_count=len(before),hashes_unchanged=True,
    author_target_fallback=False,old_proofs_rebuilt=False,old_declarations_recensused=False,
    old_unselected_manifest_artifacts_rehashed=False,reviewer_compiled_helpers=0,
    own_axiom_unsafe_partial_implemented_by_rejected=True,whole_sources_zero_diagnostics=True,
    runs=runs,root_acceptance_claimed=False,original_poincare_complete=False))
progress('Fresh2/all-owned/std3/strict safety passed; semantic report/final freeze next.',all_owned=len(rows),actual_loader_count=len(actual))
print('INDEPENDENT FRESH2 PASS',len(rows),len(actual),len(before),flush=True)
