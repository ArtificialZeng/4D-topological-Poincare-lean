"""Import-only promotion of independently checked actual recognition sources.

This changes the canonical import graph, not the mathematical endpoint.
The source copies preserve all declarations, assumptions and proof bodies.
"""
from pathlib import Path
import hashlib, json, re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROJECT = ROOT / 'stable435/formal'
REVIEW = ROOT / 'research/parallel_codex/puncture_smoothing_foundation_peer_review'
ATTEMPT = REVIEW / (REVIEW / 'LATEST_ATTEMPT').read_text().strip()
assert json.loads((ATTEMPT / 'verification.json').read_text())['pass_gate']
PLAN = json.loads((ATTEMPT / 'fresh-build-order.json').read_text())
ACCEPTED = json.loads((ATTEMPT / 'unchanged-original-sources.json').read_text())
assert len(PLAN) == 29

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

mapping = {row['module']: 'Poincare4D.Freedman.' +
           ('Smoothing.' if row['category'] == 'target' else 'Proper.') + row['module']
           for row in PLAN}
before = {str(p.relative_to(ROOT)): sha(p) for p in PROJECT.rglob('*.lean')
          if '.lake' not in p.parts}
assert not (HERE / 'promotion.json').exists(), 'Preserve prior integration record'
(HERE / 'canonical-before.json').write_text(json.dumps(before, indent=2) + '\n')
records = []
for row in PLAN:
    old = row['module']
    src = ROOT / row['source']
    assert sha(src) == ACCEPTED[old]['sha256'], old
    original = src.read_text()
    promoted = re.sub(r'(?m)^import (\w+)[ \t]*$',
                      lambda m: 'import ' + mapping.get(m[1], m[1]), original)
    dest = PROJECT / Path(*mapping[old].split('.')).with_suffix('.lean')
    assert not dest.exists(), dest
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(promoted)
    # Reverse exactly the renamed imports; no mathematical edit is permitted.
    reverse = {v: k for k, v in mapping.items()}
    restored = re.sub(r'(?m)^import ([\w.]+)$',
                      lambda m: 'import ' + reverse.get(m[1], m[1]), promoted)
    assert restored == original, old
    records.append(dict(original_module=old, module=mapping[old],
                        original=str(src.relative_to(ROOT)),
                        source=str(dest.relative_to(ROOT)),
                        original_sha256=sha(src), source_sha256=sha(dest)))

entry = PROJECT / 'Poincare4D/Freedman/ConditionalReduction.lean'
assert not entry.exists()
entry.write_text('import Poincare4D.Freedman.Smoothing.ActualSmoothingConsumer\n\n'
    '/-! The integrated actual-puncture reduction. The proper homotopy and\n'
    'capped-cobordism constructions are proved. Tangent-germ triviality,\n'
    'noncompact rank-four smoothing and the bare proper-product theorem\n'
    'remain explicit hypotheses of the endpoint. This is not an unconditional\n'
    'proof of four-dimensional topological Poincare. -/\n')
umbrella = PROJECT / 'Poincare4D.lean'
(HERE / 'Poincare4D.before.lean').write_bytes(umbrella.read_bytes())
umbrella.write_text(umbrella.read_text() + 'import Poincare4D.Freedman.ConditionalReduction\n')
assert all(sha(ROOT / p) == h for p, h in before.items()
           if p != str(umbrella.relative_to(ROOT)))
result = dict(modules=records, entry=str(entry.relative_to(ROOT)),
              entry_sha256=sha(entry), umbrella=str(umbrella.relative_to(ROOT)),
              umbrella_sha256=sha(umbrella),
              source_review=str(ATTEMPT.relative_to(ROOT)),
              only_import_paths_changed=True, original_theorem_proved=False)
(HERE / 'promotion.json').write_text(json.dumps(result, indent=2) + '\n')
print('Promoted 29 complete sources and connected the canonical umbrella.')
