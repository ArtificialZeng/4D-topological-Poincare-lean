"""Fixed scope and read-only checks for the five-module original-local promotion."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re
ROOT = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
W = ROOT / 'research/parallel_codex/edwards_kirby_periodization'
FORMAL = ROOT / 'stable435/formal'
NATIVE = FORMAL / '.lake/build/lib/lean'
PREV = W / 'integration-alpha-central'
INTENDED = W / 'integration-original-local'
EV = Path(__file__).resolve().parent
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
PREFIX = 'Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.'
NAMES = ['AlphaConjugatedFamily', 'OriginalTorusFamily', 'SmallTorusLift', 'ParametricRadialCompactification', 'OriginalLocalExtension']
EXPECTED = {
 'AlphaConjugatedFamily': 'db06ae597998eab4ed5c347641638e6bd9aa47d8087dcad8e783467131c602ee',
 'OriginalTorusFamily': '7ebca68b6e83678bbe82e8e5c4a762d8aaef72e3c0abe93b3a7980298e51fe78',
 'SmallTorusLift': '4dcdf835050cf0ebc974dfafd7e39f369f3473a2998acf4fa42543432772d1d0',
 'ParametricRadialCompactification': '445f801df75dccf925b1bd33bcf995925873d548abc463efe60ba28d7afdacda',
 'OriginalLocalExtension': '7db81fe363e41c984bd5e8d62d7243d893d7e0d201e7991b6d30a8ea4e8d8e0f'}
SOURCES = {n: W / (n + '.lean') for n in NAMES}
SOURCES['SmallTorusLift'] = ROOT / 'research/terminal_codex_wave_20261018/periodic_lift/SmallTorusLift.lean'
SOURCES['ParametricRadialCompactification'] = ROOT / 'research/terminal_codex_wave_20261018/parametric_compactification/ParametricRadialCompactification.lean'
MAP = {n: PREFIX + n for n in NAMES + ['AlphaFour', 'CylinderCentralAgreement']}
GATES = {n: W / d / 'verification.json' for n, d in {
 'AlphaConjugatedFamily': 'alpha-conjugated-independent',
 'OriginalTorusFamily': 'original-torus-independent',
 'SmallTorusLift': 'terminal-producers-independent',
 'ParametricRadialCompactification': 'terminal-producers-independent',
 'OriginalLocalExtension': 'original-local-independent'}.items()}
PAT = re.compile(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$', re.M)
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(Path(p).read_text())
def save(n, v):
    (EV / n).write_text(json.dumps(v, indent=2, ensure_ascii=False) + '\n')
def utc():
    return datetime.now(timezone.utc).isoformat()
def source_inventory():
    return {str(p.relative_to(ROOT)): sha(p) for p in sorted((FORMAL / 'Poincare4D').rglob('*.lean'))}
def family(p):
    return sorted({p, *p.parent.glob(p.name + '.*'), *p.parent.glob(p.stem + '.ir*'), *p.parent.glob(p.stem + '.ilean')})
def old_accepted():
    acceptance = load(PREV / 'root-acceptance.json')
    assert acceptance['pass'] and acceptance['canonical_modules'] == 737 and acceptance['canonical_compiled_declarations'] == 17174
    assert sha(PREV / 'verification.json') == acceptance['verification_sha256']
    assert load(PREV / 'verification.json')['pass']
    src = load(PREV / 'old732-canonical-source-hashes.json')
    for d in load(PREV / 'promotion.json')['sources']:
        assert d['promoted'] not in src
        src[d['promoted']] = d['promoted_sha256']
    assert len(src) == acceptance['canonical_modules']
    assert source_inventory() == src, 'Current canonical source filesystem differs from accepted baseline'
    objects = load(PREV / 'old-native-object-hashes.json')
    objects.update({p: h for p, h in load(PREV / 'default-native-new-object-hashes.json').items() if Path(p).is_relative_to(NATIVE / 'Poincare4D')})
    current = {}
    for p in src:
        obj = NATIVE / Path(p).relative_to('stable435/formal').with_suffix('.olean')
        assert obj.is_file()
        for a in family(obj):
            if a.is_file():
                current[str(a.resolve())] = sha(a)
    assert current == objects, 'Native artifact families differ from accepted 737-module baseline'
    assert all(sha(p) == h for p, h in current.items())
    census = load(PREV / 'default-native-census.json')
    assert len(census) == acceptance['canonical_compiled_declarations']
    return src, objects, census

def peer_record(name):
    p = GATES[name]
    if not p.is_file():
        return {'status': 'PENDING', 'path': str(p.relative_to(ROOT)), 'expected_source_sha256': EXPECTED[name]}
    v = load(p)
    assert v.get('pass') is True, (name, 'Peer record exists but is not PASS')
    if 'sources' in v:
        item = v['sources'][name]
        h, src = item['sha256'], item['source']
    else:
        h, src = v['source_sha256'], v['source']
    assert h == EXPECTED[name] == sha(SOURCES[name]), (name, 'Peer hash mismatch')
    assert (ROOT / src).resolve() == SOURCES[name].resolve(), (name, 'Peer source path mismatch')
    assert set(v.get('axioms', [])) <= {'propext', 'Classical.choice', 'Quot.sound'}
    assert v.get('hashes_unchanged') and v.get('actual_loader_all_fresh_modules_verified')
    independent = v.get('independent_mathematical_review') or v.get('independent_target_mathematical_review')
    assert independent and not v.get('author_verification', False)
    root_receipt = None
    if name == 'OriginalLocalExtension':
        receipt_path = W / 'original-local-root-acceptance.json'
        receipt = load(receipt_path)
        assert receipt['pass'] and receipt['source_sha256'] == EXPECTED[name]
        assert (W / receipt['independent_verification']).resolve() == p.resolve()
        assert receipt['independent_verification_sha256'] == sha(p)
        assert receipt['target_compiled'] == 52 and receipt['fresh_sources_each'] == 21
        root_receipt = {'path': str(receipt_path.relative_to(ROOT)), 'sha256': sha(receipt_path)}
    return {'status': 'PASS', 'path': str(p.relative_to(ROOT)), 'sha256': sha(p), 'root_acceptance': root_receipt,
            'source_sha256': h, 'compiled_count': v.get('compiled_counts', {}).get(name),
            'review_scope': v.get('scope'), 'reviewer_authored_prerequisites': v.get('reviewer_authored_prerequisites', []),
            'independent_target_mathematical_review': True}

def rewritten(name):
    p = SOURCES[name]
    assert sha(p) == EXPECTED[name], (name, 'Frozen source hash mismatch')
    source = p.read_text()
    result = PAT.sub(lambda m: m[1] + MAP.get(m[2], m[2]) + m[3], source)
    changes = []
    assert len(source.splitlines(keepends=True)) == len(result.splitlines(keepends=True))
    for i, (a, b) in enumerate(zip(source.splitlines(keepends=True), result.splitlines(keepends=True)), 1):
        if a != b:
            m = PAT.fullmatch(a)
            assert m and b == m[1] + MAP[m[2]] + m[3]
            changes.append({'line': i, 'before': a.rstrip('\n'), 'after': b.rstrip('\n')})
    imports = re.findall(r'^import ([\w.]+)$', result, re.M)
    assert not set(MAP).intersection(imports), (name, 'Research short import remains')
    return result, changes, imports

def progress(milestone, **extra):
    p = EV / 'progress.json'
    d = load(p) if p.exists() else {}
    d.update({'task': 'import_only_original_local_chain_promotion', 'integration_agent': 'proper_joint_review',
              'milestone': milestone, 'updated_utc': utc(), 'original_poincare_formalization_complete': False, **extra})
    p.write_text(json.dumps(d, indent=2) + '\n')
