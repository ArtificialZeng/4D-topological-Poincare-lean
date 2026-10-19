"""Exact read-only native import and source impact analysis for DS012 + DS015 + margin."""
from pathlib import Path
from datetime import datetime, timezone
from collections import deque
import json, hashlib, os, subprocess, time
W = Path(__file__).resolve().parent
C = W.parent
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
save = lambda n, v: (W / n).write_text(json.dumps(v, indent=2) + '\n')
assert not (W / 'impact-summary.json').exists()
controls = {}
def pin(p, h=None):
    p = Path(p).resolve(strict=True)
    k = str(p)
    if k not in controls:
        controls[k] = sha(p)
    assert h is None or controls[k] == h, ('source/main/family drift', k, h, controls[k])
def check_freeze(root, name, expected):
    p = root / name; pin(p, expected)
    data = read(p)
    entries = data['files']
    entries = entries.items() if isinstance(entries, dict) else ((v['path'], v) for v in entries)
    for k,v in entries:
        pin(root/k,v['sha256'])
    return p
A = C/'ds012_ambient_radialization_peer'
B = C/'ds015_generic_family_peer'
P = C/'puncture_closed_margin_transport_peer'
check_freeze(A, 'FINAL_REVIEW_FREEZE.json', '31705a0554432ccc52e4d3f79ad2acb42865fe8e3142e0aafd58644889d46666')
check_freeze(B, 'FINAL_REVIEW_FREEZE.json', '5d2601fda38c0c4d05f8369deec722ab8ac844738c83ad321e6bd26da2cf151d')
check_freeze(P, 'FINAL_REVIEW_FREEZE.json', 'a67a3cafd1f8209cd07de830d6ea48789d4cbb668308a006b5a287595ae74d2b')
a = read(A/'evidence/actual-source-object-pairs.json')
b = read(B/'evidence/inherited-source-object-pairs.json') | read(B/'evidence/fresh-source-object-pairs.json')
p = read(P/'reader_02/actual-source-object-pairs.json')
L1 = Path('/Users/zeng/Lean4D-worktrees/integration/coord/milestones/CX-PUNCTURE-MARGIN-INTEGRATION/L1_ACCEPTED.json')
pin(L1); accepted = read(L1)
assert accepted['sources'][0]['sha256'] == p['PunctureClosedMargin']['source_sha256'] == '90b9ea9f9c5216b1da106e2552ec005dd711610ef1de0302c681554775009ccd'
conflicts = []
selected, origins = {}, {}
# Deliberate immutable selection: DS015's two newly compiled reference versions; all remaining equal bytes.
for label, bank in [('DS015_PEER', b), ('DS012_PEER', a), ('MARGIN_PEER_L1_ACCEPTED', p)]:
    for m, r in bank.items():
        if m in selected:
            previous = selected[m]
            assert r['source_sha256'] == previous['source_sha256'], ('source version conflict', m)
            if r['object_sha256'] != previous['object_sha256']:
                assert m in {'Mathlib.Topology.Compactness.CompactlyCoherentSpace','Mathlib.Topology.Maps.Proper.CompactlyGenerated'}
                conflicts.append({'module':m,'other_origin':label,'other_binding':r,'selected_origin':origins[m],'selected_binding':previous})
        else:
            selected[m],origins[m] = r,label
for m,r in selected.items():
    pin(r['source'],r['source_sha256']);pin(r['physical_object'],r['object_sha256'])
    assert Path(r['selected_object']).resolve(strict=True) == Path(r['physical_object']).resolve(strict=True), ('selected alias drift',m)
    fam = r['family']
    fam = [{'physical':k,'sha256':v} for k,v in fam.items()] if isinstance(fam,dict) else fam
    for f in fam:
        pin(f['physical'],f['sha256'])
T = Path(read(A/'evidence/environment.json')['tool']);pin(T)
pin(W/'HeaderScan.lean');pin(Path(__file__))
env = {k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','LANG','LC_ALL','TZ'}}
def scan(label, lines):
    inp = W/(label+'.tsv');inp.write_text(''.join(lines))
    argv = [str(T),'--run',str(W/'HeaderScan.lean'),str(inp)]
    start = time.monotonic()
    with (W/(label+'.log')).open('wb') as out:
        r = subprocess.run(argv,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=300)
    save(label+'-run.json',{'purpose':'read native headers/source import syntax only; not a math build', 'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'log_sha256':sha(W/(label+'.log'))})
    assert r.returncode == 0,('header read failed',label)
    native,source,counts={},{},{}
    for line in (W/(label+'.log')).read_text().splitlines():
        s=line.split('\t')
        if s[0]=='MODULE': counts[s[1]]=int(s[2]);native.setdefault(s[1],[])
        elif s[0] in {'SOURCE','NATIVE'}:
            assert len(s)==6
            (source if s[0]=='SOURCE' else native).setdefault(s[1],[]).append({'module':s[2],'isMeta':s[3]=='true','isExported':s[4]=='true','importAll':s[5]=='true'})
        elif line.strip(): raise AssertionError(('unexpected header output',line))
    assert all(len(native[m])==n for m,n in counts.items())
    return native, source
native,_=scan('selected-union-native', [m+'\t-\t'+r['physical_object']+'\n' for m,r in selected.items()])
assert set(native)==set(selected)
graph={m:[r['module'] for r in deps] for m,deps in native.items()}
missing={m:[d for d in deps if d not in graph] for m,deps in graph.items() if any(d not in graph for d in deps)}
assert not missing,missing
reverse={m:[] for m in graph}
for m,deps in graph.items():
    for d in deps:reverse[d].append(m)
def closure(roots,g):
    seen=set(roots); todo=deque(roots)
    while todo:
        for d in g[todo.popleft()]:
            if d not in seen:seen.add(d);todo.append(d)
    return seen
changed={'Mathlib.Topology.Compactness.CompactlyCoherentSpace','Mathlib.Topology.Maps.Proper.CompactlyGenerated'}
terminals={'AmbientRadial','GenericPuncturedRayFamily','PunctureClosedMargin'}
anc=closure(terminals,graph)
reverse_changed=closure(changed,reverse)
# Conservative: recompile every selected terminal-ancestor downstream, even those already compiled with DS015's versions.
affected=(reverse_changed & anc)-changed
order=[];done=set();temporary=set()
def visit(m):
    if m in done:return
    assert m not in temporary,('cycle',m)
    temporary.add(m)
    for d in graph[m]:visit(d)
    temporary.remove(m);done.add(m);order.append(m)
for m in selected:visit(m)
order=[m for m in order if m in affected]
# Always refresh all three terminal sources in the new explicit bank, even an unaffected one.
for m in [x for x in graph if x in terminals and x not in affected]:order.append(m)
rebuild=set(order)
rows={}
for m in order:
    r=selected[m];suffix=Path(*m.split('.')).with_suffix('.lean')
    snapshot=W/'source-snapshots'/suffix;snapshot.parent.mkdir(parents=True,exist_ok=True)
    snapshot.write_bytes(Path(r['source']).read_bytes());assert sha(snapshot)==r['source_sha256']
    rows[m]=dict(r,source_snapshot=str(snapshot.relative_to(W)),selected_origin=origins[m],direct_imports=native[m],affected_direct_imports=[d for d in graph[m] if d in rebuild],role=('NEW_AUTHORED_ACCEPTED_TERMINAL_RECOMPILE' if m in terminals else 'UNCHANGED_REFERENCE_OR_PREVIOUS_PRODUCER_RECOMPILE'))
_,sourceimports=scan('affected-source-native',[m+'\t'+rows[m]['source']+'\t'+rows[m]['physical_object']+'\n' for m in order])
assert all(sourceimports.get(m,[])==native[m] for m in order),('source/native import mismatch',[m for m in order if sourceimports.get(m,[])!=native[m]])
for m in order:
    assert all(d not in rebuild or order.index(d)<order.index(m) for d in graph[m]),('bad order',m)
save('selected-source-object-pairs.json',selected)
save('selected-origins.json',origins)
save('native-direct-imports.json',native)
save('version-selection-conflicts.json',conflicts)
save('affected-source-bindings.json',rows)
save('recompile-topological-order.json',order)
save('reference-version-selection.json',{m:selected[m] for m in sorted(changed)})
save('terminal-ancestor-closure.json',sorted(anc))
save('unchanged-selected-source-object-pairs.json',{m:r for m,r in selected.items() if m not in rebuild})
after={k:sha(k) for k in controls};assert after==controls
save('analysis-hashes-before-after.json',controls)
summary={'status':'EXACT_NATIVE_IMPACT_AND_SOURCE_PLAN_NO_JOINT_GATE_YET','at':datetime.now(timezone.utc).isoformat(),
    'union_modules':len(selected),'terminal_native_ancestor_modules':len(anc),'changed_reference_version_modules':sorted(changed),
    'affected_all_terminal_ancestors_excluding_reference_roots':len(affected),'fresh_recompile_order_count':len(order),'fresh_recompile_order':order,
    'terminals':sorted(terminals),'source_native_headers_all_equal':True,'source_main_family_unpaired':0,
    'selected_old_prefix_mixed_or_gate_pass_claimed':False,'old_physical_bindings_fixed':True,'controlled_hashes':len(controls),
    'source_conflicts':0,'object_version_conflict_records':len(conflicts),'sources_preserved_verbatim':True,
    'live_DeepSeek_source_not_read':True,'DS012_snapshot_commit':'9bc4a2b391bd41b812c7fffc122c6ac1150c4e89',
    'DS012_snapshot_source_sha256':a['AmbientRadial']['source_sha256'],'PunctureClosedMargin_source_sha256':p['PunctureClosedMargin']['source_sha256']}
save('impact-summary.json',summary)
print(json.dumps(summary,indent=2),flush=True)
