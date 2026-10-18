"""Explicit-final-input-only DS004 nonauthor fresh1/all-owned gate. No auto-latest receipt."""
from pathlib import Path
from datetime import datetime, timezone
import argparse, hashlib, json, os, re, subprocess, time
P = argparse.ArgumentParser()
P.add_argument('--target-sha', required=True)
P.add_argument('--author-receipt', type=Path, required=True)
P.add_argument('--author-freeze', type=Path)
args = P.parse_args()
assert re.fullmatch('[0-9a-f]{64}', args.target_sha)
W = Path(__file__).resolve().parent
A = Path('/Users/zeng/Lean4D-worktrees/deepseek-3')
S = A/'research/git_deepseek/DS-004-embedded-polygonal-arc/EmbeddedPolygonalArc.lean'
COPY = S.parent/'reference/SegmentAvoidance.lean'
D = W.parent/'deepseek_ds002_segment_peer'
ORIG = W.parent/'deepseek_ds002_segment_repair/SegmentAvoidance.lean'
DSHA = '2177a8921d41b4e806e44a87cfdeb7d692e863cb2daa55c214eec6e377afde2a'
L = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
C = L/'research/terminal_codex_wave_20261018/proper_flow_review/resume-007'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
controls = {}
def pin(p, expected=None):
    p = Path(p).resolve(strict=True); h = sha(p)
    assert expected is None or h == expected, ('drift', str(p), h, expected)
    assert str(p) not in controls or controls[str(p)] == h
    controls[str(p)] = h
pin(S, args.target_sha); pin(COPY, DSHA); pin(ORIG, DSHA)
assert not re.search(r'\b(sorry|admit|axiom)\b', S.read_text())
author = read(args.author_receipt); pin(args.author_receipt)
assert author['status'] == 'AUTHOR_KERNEL_PASS_PENDING_PEER'
assert any(r['sha256'] == args.target_sha and r['module'] == 'EmbeddedPolygonalArc' for r in author['sources'])
for p in args.author_receipt.parent.iterdir():
    if p.is_file(): pin(p)
if args.author_freeze:
    freeze = read(args.author_freeze); pin(args.author_freeze)
    for p, h in freeze['files'].items(): pin(Path(p) if Path(p).is_absolute() else A/p, h)
    if 'runtime_state' in freeze: pin(freeze['runtime_state'], freeze['runtime_state_sha256'])
    if 'scratch_preserved_unaccepted' in freeze:
        r=freeze['scratch_preserved_unaccepted']; pin(A/r['path'],r['sha256'])
for p in [A/'coord/LOCAL_ENVIRONMENT.json', A/'coord/tasks/DS-004-EMBEDDED-POLYGONAL-ARC.md', S.parent/'REPORT.md', W/'PREPARATION.md', Path(__file__)]: pin(p)
for p in [D/'verification.json', D/'evidence/verification.json', D/'evidence/environment.json', D/'FINAL_REVIEW_FREEZE.json', D/'evidence/inherited-source-object-pairs.json']:
    pin(p)
accept = Path('/Users/zeng/Lean4D-worktrees/integration/coord/milestones/DS-002-SEGMENT-REPAIR/L1_ACCEPTED.json')
pin(accept)
reference = L/'stable435/differential-geometry/DifferentialGeometry/Topology/LoopSpace/InjectiveLoop.lean'
pin(reference)
dv = read(D/'verification.json')
assert dv['status'] == 'INTERNAL_NONAUTHOR_SEMANTIC_KERNEL_PASS' and dv['source_sha256'] == DSHA
for p, h in read(D/'FINAL_REVIEW_FREEZE.json')['files'].items(): pin(Path(p) if Path(p).is_absolute() else D/p, h)
DOBJ = D/'evidence/objects/SegmentAvoidance.olean'; pin(DOBJ, dv['main_object_sha256'])
assert read(C/'root-acceptance.json')['status'] == 'ROOT_ACCEPTED'
for p in [C/'root-acceptance.json', C/'canonical-actual-loader.json', C/'canonical-unchanged-inputs.json']: pin(p)
bank = read(D/'evidence/inherited-source-object-pairs.json')
cbank = read(C/'canonical-actual-loader.json'); csource = read(C/'canonical-unchanged-inputs.json')
EV = W/'evidence'; EV.mkdir(exist_ok=False)
OBJ = EV/'objects'; OBJ.mkdir()
save = lambda n, v: (EV/n).write_text(json.dumps(v, indent=2)+'\n')
cfg = read(D/'evidence/environment.json'); tool = Path(cfg['tool']); pin(tool, author['tool_sha256'])
paths = [OBJ] + [Path(p) for p in cfg['LEAN_PATH'].split(':')]
assert paths[1] == DOBJ.parent
assert not any((p/'EmbeddedPolygonalArc.olean').exists() for p in paths[1:])
assert all(not str(p).startswith(str(A)) for p in paths)
env = {k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','LANG','LC_ALL','TZ'}}
env.update(LEAN_PATH=':'.join(map(str, paths)), PYTHONDONTWRITEBYTECODE='1')
version = subprocess.check_output([str(tool), '--version'], env=env, text=True).strip()
assert version == author['tool_version']
save('environment.json', {'tool':str(tool), 'cwd':str(W), 'LEAN_PATH':env['LEAN_PATH'], 'scope':'DS004 NONAUTHOR fresh1, exact distinct accepted SegmentAvoidance peer reuse; no author/development target fallback', 'empty_target_prefix':not list(OBJ.iterdir())})
runs=[]
def run(label, p, out=None):
    cmd=[str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    cmd += ['--root='+str(S.parent), str(p), '-o', str(out)] if out else ['--stdin']
    t=time.monotonic(); r=subprocess.run(cmd, cwd=W, env=env, input=None if out else p.read_text(), text=True, capture_output=True, timeout=300)
    text=r.stdout+r.stderr; log=EV/(label+'.log'); log.write_text(text)
    runs.append({'label':label,'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-t,'input_sha256':sha(p),'log_sha256':sha(log),'object_sha256':sha(out) if out and out.is_file() else None}); save('runs.json',runs)
    print(label,r.returncode,len(text.encode()),flush=True)
    assert r.returncode == 0 and not re.search(r'warning:|error:|sorryAx',text),text[-10000:]
    if out: assert not text
    return text
# Placeholder @NAME is converted to Lean's quoted Name syntax in the readers.
prior=EV/'prior-reader.txt'
prior.write_text('''import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Separation.Hausdorff
import SegmentAvoidance
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
ptext=run('prior-loader',prior)
old=dict(l.split('\t')[1:] for l in ptext.splitlines() if l.startswith('LOAD\t'))
assert old['SegmentAvoidance'] == str(DOBJ)
pairs={}; missing=[]
for m, selected in old.items():
    obj=Path(selected).resolve(strict=True)
    if m == 'SegmentAvoidance':
        src=ORIG; provenance='EXACT_INDEPENDENT_SEGMENT_PEER_REUSE'
    elif m in bank:
        r=bank[m]; src=Path(r['source'])
        assert str(obj)==r['physical_object'] and sha(obj)==r['sha256_before'] and sha(src)==r['source_sha256'], ('old peer drift',m)
        provenance='EXACT_SEGMENT_PEER_OLD_SOURCE_MAIN_REUSE'
    elif m in cbank:
        r=cbank[m]; assert str(obj)==r['physical_object'] and sha(obj)==r['sha256'],('old accepted860 drift',m)
        rel=m.replace('.','/')+'.lean'
        if '/.lake/build/lib/lean/' in str(obj): src=Path(str(obj).split('/.lake/build/lib/lean/')[0])/rel
        else: src=next(p for p in [tool.parents[1]/'src/lean'/rel,tool.parents[1]/'src/lean/lake'/rel] if p.is_file())
        assert sha(src)==csource.get(str(src),csource.get(str(src.resolve()))),('old accepted860 source drift',m)
        provenance='EXACT_ACCEPTED860_NATIVE_SOURCE_MAIN_REUSE'
    else:
        missing.append({'module':m,'selected':selected}); continue
    pin(src); pin(obj)
    for suffix in ['.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
        q=obj.with_suffix(suffix)
        if q.is_file():pin(q)
    pairs[m]={'source':str(src.resolve()),'source_sha256':sha(src),'selected_object':selected,'physical_object':str(obj),'object_sha256':sha(obj),'provenance':provenance}
save('unresolved-source-object-pairs.json',missing)
assert not missing,('unresolved actual old pairs; do not silently accept or rebuild',missing)
save('inherited-source-object-pairs.json',pairs)
reader=EV/'audit-reader.txt'
reader.write_text('''import EmbeddedPolygonalArc
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[@propext,@Classical.choice,@Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == @EmbeddedPolygonalArc then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe target {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden target axioms {n}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#check Freedman4D.exists_injective_path_union_segments
#check Freedman4D.exists_embedded_arc_avoiding_forbidden_segments
'''.replace('@',chr(96)))
for p in [EV/'environment.json',prior,reader]:pin(p)
save('hashes-before.json',controls)
run('EmbeddedPolygonalArc',S,OBJ/'EmbeddedPolygonalArc.olean')
text=run('native-all-owned',reader); actual={};decls=[]
for line in text.splitlines():
    if line.startswith('LOAD\t'):
        _,m,p=line.split('\t');assert m not in actual;actual[m]=p
    elif line.startswith('DECL\t'):
        _,m,n,i,p,a=line.split('\t');decls.append({'module':m,'name':n,'internal':i=='true','private':p=='true','axioms':a})
assert set(actual)==set(old)|{'EmbeddedPolygonalArc'}
assert actual['EmbeddedPolygonalArc']==str(OBJ/'EmbeddedPolygonalArc.olean')
assert all(actual[m]==p for m,p in old.items())
assert decls and len({d['name'] for d in decls})==len(decls)
save('actual-loader.json',actual);save('all-owned.json',decls)
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
v={'status':'NONAUTHOR_FRESH1_ALL_OWNED_PASS_SEMANTIC_FINALIZATION_REQUIRED','finished_utc':datetime.now(timezone.utc).isoformat(),'source':str(S),'source_sha256':sha(S),'tool_version':version,'fresh_whole_sources':1,'all_owned_count':len(decls),'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'private':sum(d['private'] for d in decls),'generated_internal':sum(d['internal'] for d in decls),'zero_diagnostics':True,'standard_three_axioms_only':True,'strict_safety':True,'actual_loader_count':len(actual),'old_source_main_pairs':len(pairs),'hash_controls':len(controls),'hashes_fixed':True,'source_dependency_sha256':DSHA,'dependency_object':str(DOBJ),'dependency_object_sha256':sha(DOBJ),'author_or_development_target_fallback':False,'old_dependency_closure_rebuilt':False,'old_closure_newly_accepted':False,'scratch_or_failed_draft_imported':False,'nondegenerate_calibration_semantic_review_required':True,'objects':{'EmbeddedPolygonalArc':{'path':str(OBJ/'EmbeddedPolygonalArc.olean'),'sha256':sha(OBJ/'EmbeddedPolygonalArc.olean')}},'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','actual_loader_count','hash_controls']},indent=2),flush=True)
