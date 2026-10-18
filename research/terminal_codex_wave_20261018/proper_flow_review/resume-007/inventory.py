"""Read-only inventory and import-only candidate for the exact Lashof C closure.

This script never writes outside this resume directory.  It does not authorize
promotion or treat a development compile as independent acceptance.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, re, sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FORMAL = ROOT / 'stable435/formal'
BASE = ROOT / 'research/parallel_codex/edwards_kirby_finite_gluing/integration-image-reparam'
AUTHOR = ROOT / 'research/parallel_codex/lashof_cube_extension'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(Path(p).read_text())
def save(n, x):
    p = HERE / n
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(x, indent=2, ensure_ascii=False) + '\n')
def rel(p):
    return str(Path(p).relative_to(ROOT))

spec = importlib.util.spec_from_file_location('accepted_header_helpers', HERE.parent/'verify.py')
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)

# Identity of the accepted canonical baseline, not a new all-old axiom census.
receipt = load(BASE/'root-acceptance.json')
assert receipt['status'] == 'ROOT_ACCEPTED_CANONICAL_GENERIC_TWO_SOURCE_PROMOTION'
assert receipt['canonical_sources'] == 779 and receipt['all_names_owners'] == 18901
assert sha(BASE/'integration-verification.json') == receipt['verification_sha256']
assert sha(BASE/'FINAL_PROMOTION_FREEZE.json') == receipt['freeze_sha256']
assert sha(BASE/'FINAL_INTEGRATION_REPORT.md') == receipt['report_sha256']
frozen = load(BASE/'FINAL_PROMOTION_FREEZE.json')['files']
for name, h in frozen.items():
    assert sha(BASE/name) == h, ('baseline artifact changed', name)
canonical = {rel(p):sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))}
assert len(canonical) == 779
expected = load(BASE/'old777-canonical-source-hashes.json')
promotion = load(BASE/'promotion.json')
expected.update({r['destination']:r['rewritten_sha256'] for r in promotion['sources']})
assert canonical == expected, 'Canonical sources differ from ROOT_ACCEPTED779 baseline'
assert sha(FORMAL/'Poincare4D.lean') == promotion['umbrella_sha256']
owners = load(BASE/'native-canonical-census.json')
assert len(owners) == 18901
baseline_hashes = load(BASE/'native-hashes-after.json')
objects = {p:h for p,h in baseline_hashes.items()
           if p.startswith(str(FORMAL/'.lake/build/lib/lean/Poincare4D'))}
objects.update(load(BASE/'default-native-new-object-hashes.json'))
for p,h in objects.items():
    assert sha(p) == h, ('old canonical object changed', p)
config_hashes=load(BASE/'baseline-config-and-umbrella-hashes.json')
for p,h in config_hashes.items():
    if Path(p)!=FORMAL/'Poincare4D.lean':
        assert sha(p)==h,('accepted baseline tool/config changed',p)
config_hashes[str(FORMAL/'Poincare4D.lean')]=sha(FORMAL/'Poincare4D.lean')
save('baseline/canonical779-source-hashes.json', canonical)
save('baseline/canonical18901-name-owners.json', owners)
save('baseline/canonical-native-object-hashes.json', objects)
save('baseline/tool-config-and-umbrella-hashes.json', config_hashes)
save('baseline/umbrella-before.lean.json', dict(path=rel(FORMAL/'Poincare4D.lean'),
     sha256=sha(FORMAL/'Poincare4D.lean'), text=(FORMAL/'Poincare4D.lean').read_text()))
save('baseline/receipt-validation.json', dict(accepted_receipt=rel(BASE/'root-acceptance.json'),
     receipt_sha256=sha(BASE/'root-acceptance.json'), receipt=receipt,
     verification_sha256=sha(BASE/'integration-verification.json'),
     final_freeze_sha256=sha(BASE/'FINAL_PROMOTION_FREEZE.json'),
     frozen_artifacts_checked=len(frozen), canonical_sources=779, canonical_name_owners=18901,
     old_native_artifacts_checked=len(objects), old_axioms_freshly_requeried=False))

cfg = load(AUTHOR/'development-environment.json')
tool = Path(cfg['tool'])
search = [AUTHOR, ROOT/'research/parallel_codex/lashof_cube_adapter',
          ROOT/'research/terminal_codex_wave_20261018/parametric_compactification/resume-016']
search += list(map(Path, cfg['source_search_paths']))
search = list(dict.fromkeys(search))
resolved, edges, order = {}, {}, []
def visit(n):
    if n in resolved:
        return
    f = Path(*n.split('.')).with_suffix('.lean')
    matches = [d/f for d in search if (d/f).is_file()]
    assert matches, ('missing recursive source', n)
    assert len({sha(p) for p in matches}) == 1, ('ambiguous source bytes', n, matches)
    resolved[n] = matches[0].resolve()
    edges[n] = helper.imports(matches[0])
    for d in edges[n]:
        visit(d)
    order.append(n)
visit('TheoremC')

# A declaration-body match is only a duplicate detector.  Exact reversed
# import rewrites below are the correspondence gate, including all whitespace.
def without_import_lines(raw):
    return re.sub(r'(?m)^(?:(?:public|private|meta)\s+)*import[^\r\n]*', '', raw)
by_body = {}
for q in canonical:
    p = ROOT/q
    n = '.'.join(p.relative_to(FORMAL).with_suffix('').parts)
    h = hashlib.sha256(without_import_lines(p.read_text()).encode()).hexdigest()
    by_body.setdefault(h, []).append(n)

research = {n:p for n,p in resolved.items() if p.is_relative_to(ROOT/'research')}
already, missing = {}, {}
for n,p in research.items():
    h = hashlib.sha256(without_import_lines(p.read_text()).encode()).hexdigest()
    matches = by_body.get(h, [])
    assert len(matches) <= 1, ('multiple existing canonical matches', n, matches)
    if matches:
        already[n] = matches[0]
    else:
        missing[n] = p

prefix = 'Poincare4D.Freedman.Smoothing.OpenImmersion.'
def canonical_name(n, p):
    # Consumer and cubical extension live together, with explicit supporting
    # E-K and general ambient-family modules.  Namespaces stay untouched.
    if 'edwards_kirby_' in str(p):
        return prefix + 'EdwardsKirby.' + n
    if n in ['SourceReparametrization','CompactIsotopyImage']:
        return prefix + 'Ambient.' + n
    if n == 'OpenSubsetIdentityExtension' or 'ambient_homeomorph_restriction' in str(p):
        return prefix + 'Ambient.' + n
    return prefix + 'Lashof.' + n

mapping = dict(already)
mapping.update({n:canonical_name(n,p) for n,p in missing.items()})
assert len(set(mapping.values())) == len(mapping)
pattern = re.compile(r'(?m)^(?P<prefix>[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+)(?P<name>[\w.]+)(?P<suffix>[ \t]*)$')
reverse = {v:k for k,v in mapping.items()}
def rewrite(raw, m):
    return pattern.sub(lambda x: x['prefix']+m.get(x['name'],x['name'])+x['suffix'], raw)
records = []
for n in order:
    if n not in missing:
        continue
    p = missing[n]
    text = p.read_text()
    target = mapping[n]
    dest = HERE/'candidate'/Path(*target.split('.')).with_suffix('.lean')
    assert not (FORMAL/Path(*target.split('.')).with_suffix('.lean')).exists(), target
    changed = rewrite(text, mapping)
    assert rewrite(changed, reverse) == text, ('non-reversible import rewrite', n)
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(changed)
    records.append(dict(original_module=n, module=target, source=rel(p), source_sha256=sha(p),
        candidate=rel(dest), candidate_sha256=sha(dest), source_lines=len(text.splitlines()),
        original_imports=edges[n], canonical_imports=[mapping.get(d,d) for d in edges[n]],
        body_byte_correspondence=True, changes='Import module names only', acceptance='PENDING_RECEIPT_INVENTORY'))

for n,target in already.items():
    p = resolved[n]
    cp = FORMAL/Path(*target.split('.')).with_suffix('.lean')
    assert rewrite(p.read_text(), mapping) == cp.read_text(), ('duplicate not import-equivalent', n,target)
save('already-canonical.json', {n:dict(module=t, source=rel(resolved[n]), source_sha256=sha(resolved[n]),
    canonical_source=rel(FORMAL/Path(*t.split('.')).with_suffix('.lean')),
    canonical_sha256=sha(FORMAL/Path(*t.split('.')).with_suffix('.lean')),
    exact_under_import_substitution=True) for n,t in sorted(already.items())})
save('module-map.json', mapping)
save('candidate-manifest.json', dict(status='STAGED_SOURCES_ONLY_PENDING_ROOT_RECEIPTS',
    sources=records, entry=mapping['TheoremC'], umbrella_added_import='import '+mapping['TheoremC'],
    canonical_writes_performed=False, old_canonical_sources=779, old_canonical_name_owners=18901,
    new_mathematical_sources=len(records), total_new_lines=sum(r['source_lines'] for r in records),
    original_theorem_proved=False, author_object_fallback_used=False))
save('research-closure.json', {n:dict(source=rel(p),sha256=sha(p),imports=edges[n],
    disposition='already_canonical' if n in already else 'candidate',module=mapping[n])
    for n,p in sorted(research.items())})
save('original-recursive-headers.json', {n:dict(source=rel(p),sha256=sha(p),imports=edges[n])
    for n,p in sorted(resolved.items())})
save('original-recursive-order.json', order)
save('inventory-summary.json', dict(recorded_utc=datetime.now(timezone.utc).isoformat(),
    original_recursive_source_count=len(resolved), original_research_source_count=len(research),
    existing_canonical_research_matches=len(already), candidate_sources=len(records),
    candidate_lines=sum(r['source_lines'] for r in records), baseline_receipt_checked=True,
    baseline_canonical_sources=779, baseline_owned_names=18901, canonical_writes=False,
    fresh_staged_compilation_started=False, independent_acceptance_not_inferred=True))
print(json.dumps(load(HERE/'inventory-summary.json'),indent=2))
for r in records:
    print(r['original_module'], '->', r['module'])
