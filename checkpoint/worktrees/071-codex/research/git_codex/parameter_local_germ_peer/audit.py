from pathlib import Path
import hashlib, json, os, subprocess
from collections import Counter

BASE=Path('/Users/zeng/Lean4D-worktrees/codex')
W=BASE/'research/git_codex/parameter_local_germ'
OUT=BASE/'research/git_codex/parameter_local_germ_peer'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
freeze=json.loads((W/'SOURCE_FREEZE.json').read_text())
v=json.loads((W/'development/local/final/verification.json').read_text())
cfg=json.loads((W/'development/local/final/environment.json').read_text())
compat=json.loads((W/'compat/IMPORT_ONLY_MANIFEST.json').read_text())
tracked={Path(p):h for p,h in freeze['files'].items()}
for p,h in tracked.items():
    assert p.is_file(), str(p)
    assert sha(p)==h, str(p)
assert v['fresh_targets']==5 and v['all_owned_count']==81 and v['public_count']==19
assert v['all_axioms_exit']==0 and v['all_owned_safe'] and v['whole_zero_diagnostics']
assert all(r['exit_code']==0 and r['diagnostics']=='' for r in v['runs'])
assert v['peer_review_complete'] is False and v['full_global_CX101_proved'] is False
compat_checks=[]
for r in compat['files']:
    a,b=Path(r['original']),Path(r['compat'])
    assert sha(a)==r['original_sha256'] and sha(b)==r['compat_sha256']
    body=lambda p:b''.join(l for l in p.read_bytes().splitlines(keepends=True) if not l.startswith(b'import '))
    ba,bb=body(a),body(b)
    assert ba==bb
    assert hashlib.sha256(ba).hexdigest()==r['nonimport_body_sha256']
    compat_checks.append({'original':str(a),'compat':str(b),'nonimport_body_sha256':hashlib.sha256(ba).hexdigest(),'byte_identical_nonimport_body':True})
loaders=dict(json.loads((W/'development/local/final/actual-loader.json').read_text()))
objects=Path(v['objects'])
for m in v['source_order']:
    assert Path(loaders[m])==objects/(m+'.olean')
assert 'LashofHandleContract' in loaders
assert 'Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract' not in loaders
assert cfg['formal_prerequisites_all_accepted'] is False
for m,r in v['direct_reused_dependencies'].items():
    assert loaders[m]==r['selected_object']
    assert sha(r['source'])==r['source_sha256']
    assert sha(r['selected_object'])==r['object_sha256']
    assert str(Path(r['selected_object']).resolve())==r['physical_object']
    tracked[Path(r['source'])]=r['source_sha256']
    tracked[Path(r['selected_object'])]=r['object_sha256']
for p,h in v['source_sha256'].items():
    assert sha(p)==h
tracked[W/'SOURCE_FREEZE.json']=sha(W/'SOURCE_FREEZE.json')
tracked[W/'compat/IMPORT_ONLY_MANIFEST.json']=sha(W/'compat/IMPORT_ONLY_MANIFEST.json')
tracked[Path(cfg['tool'])]=sha(cfg['tool'])
tracked[W/'development/local/verify.py']=sha(W/'development/local/verify.py')
query=(W/'development/local/final/AllOwned.lean').read_text()
(OUT/'NativeRecheck.lean').write_text(query)
tracked[OUT/'NativeRecheck.lean']=sha(OUT/'NativeRecheck.lean')
(OUT/'hashes-before.json').write_text(json.dumps({str(p):h for p,h in tracked.items()},indent=2)+'\n')
env=os.environ.copy();env['LEAN_PATH']=cfg['LEAN_PATH'];env.pop('LEAN_SYSROOT',None)
cmd=[cfg['tool'],'--stdin']
r=subprocess.run(cmd,input=query,text=True,env=env,cwd=OUT,capture_output=True,timeout=240)
(OUT/'native-recheck.log').write_text(r.stdout+r.stderr)
assert r.returncode==0, r.stderr
ls=[l.split('\t',2)[1:] for l in r.stdout.splitlines() if l.startswith('LOAD\t')]
ds=[l.split('\t')[1:] for l in r.stdout.splitlines() if l.startswith('DECL\t')]
assert dict(ls)==loaders
assert sorted(ds)==sorted(json.loads((W/'development/local/final/all-owned.json').read_text()))
assert len(ds)==81
assert {m:sum(d[0]==m for d in ds) for m in v['source_order']}==v['per_module_owned']
assert sum(d[2]=='false' and d[3]=='false' for d in ds)==19
for p,h in tracked.items():assert sha(p)==h, str(p)
(OUT/'hashes-after.json').write_text(json.dumps({str(p):sha(p) for p in tracked},indent=2)+'\n')
result={
 'status':'SEMANTIC_REVIEW_PASS_AUTHOR_EVIDENCE_CONFIRMED_NOT_INTEGRATION_READY',
 'independent_reviewer_authored_targets':False,
 'targets':v['source_order'],'source_sha256':v['source_sha256'],
 'author_fresh_compile_receipt':{'verification':str(W/'development/local/final/verification.json'),'sha256':sha(W/'development/local/final/verification.json'),'whole_sources':5,'owned':81,'public':19,'diagnostics':'empty'},
 'author_freeze_entries_verified':len(freeze['files']),
 'compat_checks':compat_checks,
 'independent_run':{'kind':'native all-owned requery of frozen AUTHOR target objects; NOT independent fresh source compilation','argv':cmd,'exit_code':r.returncode,'owned':len(ds),'public':19,'actual_loader_count':len(ls),'loader_and_census_match_author':True,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'own_safety_checks':True,'new_target_objects_written':0},
 'tracked_hash_count':len(tracked),'hashes_before_after_fixed':True,
 'provisional_dependencies':{m:r for m,r in v['direct_reused_dependencies'].items() if m not in ['LocalRegularAmbientFactorization','LashofHandleContract']},
 'single_flat_contract_identity_confirmed':True,
 'old_closure_rebuilt':False,'formal_prerequisites_all_accepted':False,'full_global_CX101_proved':False,
 'scope':'Independent complete semantic read of five targets and source/artifact hashes; author fresh5 evidence reused explicitly. Native all81 requery is independent execution over author objects, not fresh5 peer gate. Does not accept provisional old dependencies or claim integration readiness.'}
(OUT/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'author_freeze_entries_verified':len(freeze['files']),'independent_native_requery_owned':len(ds),'actual_loader_count':len(ls),'tracked_hash_count':len(tracked)},indent=2))
