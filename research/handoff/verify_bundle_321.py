"""Check the handoff's files, and optionally rebuild its canonical Lean project."""
from pathlib import Path
import argparse, hashlib, importlib.util, json, re, subprocess, sys

sys.dont_write_bytecode = True
root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument('--build', action='store_true', help='Requires installed Lean 4.35.0 and fetched Lake dependencies')
args = parser.parse_args()
manifest = json.loads((root / 'SHA256SUMS.json').read_text())
bad = [name for name, digest in manifest.items() if not (root / name).is_file() or
       hashlib.sha256((root / name).read_bytes()).hexdigest() != digest]
if bad:
    print(json.dumps({'integrity': False, 'mismatches': bad}, indent=2))
    raise SystemExit(1)
formal = root / 'stable435/formal'
local = sorted((formal / 'Poincare4D').glob('*.lean'))
vendor = sorted((formal / 'PoincareLib').rglob('*.lean'))
assert len(local) == 321 and len(vendor) == 41
historical = json.loads((root / 'research/build435stable/main-verification.json').read_text())
assert historical['verification_passed'] and historical['axiom_check_count'] == 5613
assert all(hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
           for name, digest in historical['sources'].items())
spec = importlib.util.spec_from_file_location('historical_parser', root / 'research/build435stable/verify-current.py')
scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scan)
for f in local + vendor + list(formal.glob('*.lean')):
    assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx)\b', scan.without_comments(f.read_text())), f
print(json.dumps({'integrity': True, 'payload_files_checked': len(manifest),
                  'canonical_local_modules': 321, 'vendored_modules': 41,
                  'historical_axiom_queries': 5613, 'original_theorem_complete': False}, indent=2))
handoff = json.loads((root / 'HANDOFF_MANIFEST.json').read_text())
for batch in handoff['additional_batches']:
    result = json.loads((root / batch['folder'] / 'evidence/verification.json').read_text())
    assert result['pass'] and result['sources'] == batch['sources']
    if batch['independent_kernel_check']:
        peer = json.loads((root / batch['independent_kernel_check']).read_text())
        assert peer['pass'] and peer['sources'] == batch['sources']
        assert peer['hashes_unchanged'] and peer['freeze_matches']
        assert peer['all_public_queries'] == batch['public_queries']
        assert set(peer['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
    assert result['all_public_queries'] == batch['public_queries']
    assert result['hashes_unchanged'] and result['freeze_matches']
    assert not result['forbidden_tokens'] and not result['unresolved_imports']
    assert set(result['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
    for name, digest in batch['sources'].items():
        assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
        assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx)\b', scan.without_comments((root / name).read_text())), name
print(json.dumps({'extra_author_checked_sources': sum(len(b['sources']) for b in handoff['additional_batches']),
                  'extra_author_queries': sum(b['public_queries'] for b in handoff['additional_batches']),
                  'all_extra_frozen_sources_match': True}, indent=2))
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
axioms = {a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log) for a in b.split(',') if a.strip()}
assert count == 5613 and axioms <= {'propext', 'Classical.choice', 'Quot.sound'}, (count, axioms)
assert not re.search(r'\b(?:sorryAx|error:)\b', log)
print(json.dumps({'fresh_build_pass': True, 'lean_version': version, 'queries': count,
                  'axioms': sorted(axioms), 'scope': 'Canonical auxiliary project only; original theorem absent'}, indent=2))
