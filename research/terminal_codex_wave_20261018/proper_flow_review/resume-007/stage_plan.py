"""Resolve the exact canonical candidate graph; no proof compilation/promotion."""
from pathlib import Path
import hashlib, importlib.util, json, re, sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3]
FORMAL=ROOT/'stable435/formal'
BASE=ROOT/'research/parallel_codex/edwards_kirby_finite_gluing/integration-image-reparam'
STAGE=HERE/'candidate'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(n,d):(HERE/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
sp=importlib.util.spec_from_file_location('accepted_header_helpers',HERE.parent/'verify.py')
helper=importlib.util.module_from_spec(sp);sp.loader.exec_module(helper)
plan=load(HERE/'candidate-manifest.json');mods={r['module']:r for r in plan['sources']}
assert len(mods)==81
old=load(HERE/'baseline/umbrella-before.lean.json')
assert sha(ROOT/old['path'])==old['sha256']
umbrella=STAGE/'Poincare4D.lean'
umbrella.write_text(old['text']+plan['umbrella_added_import']+'\n')
assert umbrella.read_text().splitlines()[-1]==plan['umbrella_added_import']
search=[STAGE,FORMAL,ROOT/'stable435/differential-geometry',
        *sorted(p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')),
        TOOL.parent.parent/'src/lean',TOOL.parent.parent/'src/lean/lake']
resolved={};edges={};order=[]
for r in mods.values():
    assert sha(ROOT/r['source'])==r['source_sha256']
    assert sha(ROOT/r['candidate'])==r['candidate_sha256']
    assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|partial|implemented_by)\b',
        re.sub(r'"(?:\\.|[^"\\])*"','""',helper.clean((ROOT/r['candidate']).read_text()))),r['module']
def visit(n):
    if n in resolved:return
    f=Path(*n.split('.')).with_suffix('.lean')
    hits=[p/f for p in search if (p/f).is_file()]
    assert hits,('unresolved staged module',n)
    # The staged umbrella intentionally replaces its original only here.
    if n!='Poincare4D':
        assert len({sha(p) for p in hits})==1,('ambiguous staged source',n,hits)
    p=hits[0].resolve();resolved[n]=p;edges[n]=helper.imports(p)
    assert not p.is_relative_to(ROOT/'research') or p.is_relative_to(STAGE),('research fallback',n,p)
    for d in edges[n]:visit(d)
    order.append(n)
visit('Poincare4D');math=set(resolved)
visit('Lean.Util.CollectAxioms');visit('Lean.Compiler.ImplementedByAttr')
assert set(mods)<=set(resolved)
shorts=set(load(HERE/'research-closure.json'))
assert not(set(resolved)&shorts),'Unpromoted short research name survives canonical import map'
native=load(HERE/'native-input-provenance.json')
bc=load(BASE/'native-native-cache-reuse.json');bl=load(BASE/'native-loader.json')
bs=load(BASE/'native-source-headers.json');bh=load(BASE/'native-hashes-after.json')
bh.update(load(BASE/'default-native-new-object-hashes.json'))
cache={}
for n,p in resolved.items():
    if n in mods or n=='Poincare4D':continue
    if n in native:
        d=native[n]
    elif n in bc:
        a=bc[n];d=dict(source=a['source'],source_sha256=a['source_sha256'],object=a['object'],
            object_sha256=a['sha256'],receipt=str(BASE/'root-acceptance.json'),pack='canonical779')
    else:
        assert n in bl and n in bs,('no accepted staged native pair',n)
        q=Path(bl[n]).resolve()
        d=dict(source=bs[n],source_sha256=sha(bs[n]),object=str(q),object_sha256=bh[str(q)],
            receipt=str(BASE/'root-acceptance.json'),pack='canonical779')
    assert Path(d['source'])==p and d['source_sha256']==sha(p),('accepted native source differs',n)
    assert sha(d['object'])==d['object_sha256'],('accepted native object differs',n)
    cache[n]=d
save('staged-source-headers.json',{n:dict(source=str(p),sha256=sha(p),imports=edges[n]) for n,p in sorted(resolved.items())})
save('staged-dependency-order.json',order)
save('staged-cache-selections.json',cache)
save('staged-graph-summary.json',dict(promoted_mathematical_sources=len(mods),
    fresh_umbrella_sources=1,mathematical_recursive_headers=len(math),
    query_recursive_headers=len(resolved),audit_only_headers=sorted(set(resolved)-math),
    native_cache_modules=len(cache),no_research_source_fallback=True,
    no_short_target_imports=True,umbrella_sha256=sha(umbrella),canonical_writes=False,
    old_canonical_count=779,candidate_canonical_count=779+len(mods),
    fresh_proof_compilation_started=False))
print(json.dumps(load(HERE/'staged-graph-summary.json'),indent=2))
