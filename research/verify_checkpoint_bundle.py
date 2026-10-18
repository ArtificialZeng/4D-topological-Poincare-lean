"""Verify a checkpoint payload; optionally rebuild its canonical Lean project.

Install this file as tools/verify_bundle.py inside the exported checkpoint.
Research, advisory skeletons, and explicitly conditional results are not the
completed benchmark. The submission entry point is always the canonical one.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import re
import subprocess
import sys

sys.dont_write_bytecode = True
root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument('--build', action='store_true')
args = parser.parse_args()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
payload = json.loads((root / 'SHA256SUMS.json').read_text())
assert all((root / p).is_file() and sha(root / p) == h for p, h in payload.items())
handoff = json.loads((root / 'HANDOFF_MANIFEST.json').read_text())
main = json.loads((root / handoff['canonical']['record']).read_text())
assert main['verification_passed'] and not main['full_original_theorem_proved']
assert all(sha(root / p) == h for p, h in main['sources'].items())
formal = root / 'stable435/formal'
local = sorted((formal / 'Poincare4D').glob('*.lean'))
vendor = sorted((formal / 'PoincareLib').rglob('*.lean'))
assert len(local) == main['module_count']
assert len(vendor) == main['vendored_reference_module_count']
spec = importlib.util.spec_from_file_location('saved_parser', root / 'research/build435stable/verify-current.py')
scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scan)
for p in local + vendor + list(formal.glob('*.lean')):
    assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx)\b', scan.without_comments(p.read_text())), p
for record in handoff['supplemental_checked_sources']:
    assert sha(root / record['source']) == record['sha256']
    assert (root / record['evidence']).is_file()
for record in handoff.get('direct_compile_only', []):
    assert sha(root / record['source']) == record['sha256']
targets = handoff.get('core_target_declarations')
if targets:
    assert sha(root / targets['source']) == targets['sha256']
    assert not targets['core_targets_proved']
    assert (root / targets['evidence']).is_file()
for report in handoff.get('core_audits', []):
    assert (root / report).is_file()
print(json.dumps({'payload_integrity': True, 'payload_files': len(payload),
                  'canonical_modules': len(local), 'vendor_modules': len(vendor),
                  'saved_axiom_queries': main['axiom_check_count'],
                  'full_original_theorem_proved': False}, indent=2))
if not args.build:
    raise SystemExit(0)
logs = root / 'local-rebuild'
logs.mkdir(exist_ok=True)
version = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=formal, text=True).strip()
assert 'version 4.35.0,' in version and 'rc' not in version, version
for name, cmd in [('build', ['lake', 'build']),
                  ('axioms', ['lake', 'env', 'lean', '-DautoImplicit=false',
                              str(root / 'research/build435stable/AxiomAudit.lean')])]:
    with (logs / (name + '.log')).open('w') as out:
        q = subprocess.run(cmd, cwd=formal, stdout=out, stderr=subprocess.STDOUT)
    print(name, q.returncode, flush=True)
    if q.returncode:
        raise SystemExit(q.returncode)
log = (logs / 'axioms.log').read_text()
count = len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)", log, re.M))
axioms = {a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log)
          for a in b.split(',') if a.strip()}
assert count == main['axiom_check_count']
assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}
assert 'sorryAx' not in log and 'error:' not in log
print(json.dumps({'fresh_canonical_build_pass': True, 'queries': count,
                  'axioms': sorted(axioms), 'full_original_theorem_proved': False}, indent=2))
