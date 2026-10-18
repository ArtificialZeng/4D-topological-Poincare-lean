from pathlib import Path
import datetime, hashlib, json, re

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
FORMAL = ROOT / 'stable435/formal'
PREFIX = 'Poincare4D.Freedman.Smoothing.Microbundle.'
DEST = FORMAL / Path(*PREFIX.rstrip('.').split('.'))
EV = W / 'integration'
EV.mkdir(exist_ok=True)
assert not DEST.exists(), 'Refuse to overwrite an existing promotion'
freeze = json.loads((W / 'SOURCE_FREEZE.json').read_text())
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(p): return str(p.relative_to(ROOT))
sources = sorted(W.glob('*.lean'))
assert len(sources) == 18
assert all(sha(p) == freeze['sources'][rel(p)] for p in sources)
old = {rel(p): sha(p) for p in sorted((FORMAL / 'Poincare4D').rglob('*.lean'))}
(EV / 'old-canonical-hashes.json').write_text(json.dumps(old, indent=2)+'\n')
umbrella = FORMAL / 'Poincare4D.lean'
(EV / 'umbrella-before.lean').write_bytes(umbrella.read_bytes())
names = {p.stem for p in sources}
mapping = []
DEST.mkdir(parents=True)
for p in sources:
    src = p.read_text()
    def replace(m):
        n = m.group(1)
        return 'import ' + PREFIX + n if n in names else m.group(0)
    target = re.sub(r'^import ([A-Za-z0-9_.]+)$', replace, src, flags=re.M)
    assert target.replace('import '+PREFIX, 'import ') == src
    q = DEST / p.name
    q.write_text(target)
    mapping.append(dict(original=rel(p), original_sha256=sha(p), promoted=rel(q),
        promoted_sha256=sha(q), module=PREFIX+p.stem, proof_body_unchanged=True))
line = 'import '+PREFIX+'ActualMilnorConsumer\n'
assert line not in umbrella.read_text()
umbrella.write_text(umbrella.read_text()+line)
assert all(sha(ROOT/p) == h for p,h in old.items())
result = dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    sources=mapping, old_canonical_count=len(old), new_canonical_count=len(old)+len(mapping),
    old_canonical_sources_unchanged=True, umbrella_added_import=line.strip(),
    umbrella_sha256=sha(umbrella), validation='pending')
(EV / 'promotion.json').write_text(json.dumps(result, indent=2)+'\n')
print('Promoted',len(mapping),'old',len(old),'new',result['new_canonical_count'])
