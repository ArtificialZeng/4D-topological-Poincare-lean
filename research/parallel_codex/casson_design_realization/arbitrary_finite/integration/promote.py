"""Import-only canonical promotion; preserve three compatibility module identities."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re

EV = Path(__file__).resolve().parent
W = EV.parent
ROOT = W.parents[3]
FORMAL = ROOT / 'stable435/formal'
PREFIX = 'Poincare4D.Freedman.Casson.FiniteCancellation.'
DEST = FORMAL / Path(*PREFIX.rstrip('.').split('.'))

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def save(n, v):
    (EV/n).write_text(json.dumps(v, ensure_ascii=False, indent=2)+'\n')

def code_without_comments(s):
    """Keep code outside nested block comments, line comments and strings."""
    out = []; i = 0; depth = 0; string = False
    while i < len(s):
        if depth:
            if s.startswith('/-', i): depth += 1; i += 2
            elif s.startswith('-/', i): depth -= 1; i += 2
            else:
                if s[i] == '\n': out.append('\n')
                i += 1
        elif string:
            if s[i] == '\\': i += 2
            elif s[i] == '"': string = False; out.append(' '); i += 1
            else:
                if s[i] == '\n': out.append('\n')
                i += 1
        elif s.startswith('/-', i): depth = 1; out.append(' '); i += 2
        elif s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j
        elif s[i] == '"': string = True; out.append(' '); i += 1
        else: out.append(s[i]); i += 1
    assert depth == 0 and not string
    return ''.join(out)

plan = json.loads((W/'canonical-promotion-plan.json').read_text())
sources = {m: ROOT/p for m, p in plan['research_sources'].items()}
assert len(sources) == 111 and plan['missing'] == []
compat = {m: p for m, p in sources.items() if m.startswith('DifferentialGeometry.')}
own = {m: p for m, p in sources.items() if m not in compat}
assert len(compat) == 3 and len(own) == 108
assert not DEST.exists(), 'Refuse existing canonical destination'
old = {str(p.relative_to(ROOT)): sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))}
assert len(old) == 583
umbrella = FORMAL/'Poincare4D.lean'
save('old-canonical-hashes.json', old)
(EV/'umbrella-before.lean').write_bytes(umbrella.read_bytes())
save('research-input-hashes.json', {str(p.relative_to(ROOT)): sha(p) for p in sources.values()})
for m, p in sources.items():
    c = code_without_comments(p.read_text())
    assert not re.search(r'\b(?:sorry|admit)\b', c), (m, 'unproved code')
    assert not re.search(r'^\s*(?:unsafe\s+)?axiom\b', c, re.M), (m, 'axiom declaration')
for m in own:
    assert '.' not in m
    assert not (FORMAL/Path(*m.split('.')).with_suffix('.lean')).exists()

mapping = {m: PREFIX+m for m in own}
order = []; seen = set(); active = set()
def visit(m):
    if m in seen: return
    assert m not in active, ('dependency cycle', m)
    active.add(m)
    for d in re.findall(r'^import ([A-Za-z0-9_.]+)$', sources[m].read_text(), re.M):
        if d in own: visit(d)
    active.remove(m); seen.add(m); order.append(m)
visit(plan['root'])
assert set(order) == set(own), 'Every promoted source must actually feed terminal'
save('dependency-order.json', order)
DEST.mkdir(parents=True)
promoted = []
for m in order:
    p = own[m]; s = p.read_text()
    def rewrite(h):
        d = h.group(1)
        return 'import '+mapping[d] if d in mapping else h.group(0)
    t = re.sub(r'^import ([A-Za-z0-9_.]+)$', rewrite, s, flags=re.M)
    # Compare all bytes outside rewritten imports, including private proofs.
    restored = re.sub(r'^import '+re.escape(PREFIX)+r'([A-Za-z0-9_.]+)$', r'import \1', t, flags=re.M)
    assert restored == s
    q = DEST/(m+'.lean'); q.write_text(t)
    promoted.append(dict(original_module=m, module=mapping[m], original=str(p.relative_to(ROOT)),
                         original_sha256=sha(p), promoted=str(q.relative_to(ROOT)),
                         promoted_sha256=sha(q), proof_body_unchanged=True))
line = 'import '+mapping[plan['root']]+'\n'
assert line not in umbrella.read_text()
umbrella.write_text(umbrella.read_text()+line)
assert all(sha(ROOT/p) == h for p,h in old.items())
save('promotion.json', dict(recorded_utc=datetime.now(timezone.utc).isoformat(),
     old_canonical_count=len(old), promoted_source_count=len(promoted), new_canonical_count=len(old)+len(promoted),
     sources=promoted, compatibility_prerequisites={m:dict(source=str(p.relative_to(ROOT)),sha256=sha(p),
       preserved_original_module_identity=True, fresh_in_this_promotion=False) for m,p in compat.items()},
     umbrella_added_import=line.strip(), umbrella_sha256=sha(umbrella), old_sources_unchanged=True,
     source_code_scan='No sorry/admit tokens or axiom declarations outside comments/strings in all111 research inputs',
     scope='108 canonical sources with import-only edits;3 accepted compatibility prerequisites retain original reference module identities; not111 newcanonical modules',validation='pending'))
print('PROMOTED',len(promoted),'compatibility prerequisites',len(compat),'old',len(old),'new',len(old)+len(promoted))
