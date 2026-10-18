from pathlib import Path
import hashlib, json, os, re, subprocess

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
AUTHOR = ROOT / 'research/core_reembedding'
SOURCE = AUTHOR / 'ReusableFiniteWhitneySelfPosition.lean'
EVIDENCE = HERE / 'evidence_reusable'
OBJECTS = EVIDENCE / 'objects'
OBJECTS.mkdir(parents=True, exist_ok=True)
CONFIG = AUTHOR / 'reusable-foundations-environment.json'
env = os.environ.copy()
env.update(json.loads(CONFIG.read_text()))
paths = [str(OBJECTS), str(HERE / 'evidence_self/objects')] + env['LEAN_PATH'].split(':')
env['LEAN_PATH'] = ':'.join(paths)
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

direct = ['WhitneySelfPosition', 'CompactSelfIntersections', 'Applications']
cached = []
for module in direct:
    obj = next(Path(p) / (module + '.olean') for p in paths if (Path(p) / (module + '.olean')).is_file())
    for suffix in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']:
        p = obj.with_name(module + suffix)
        if p.is_file(): cached.append(p)
source_paths = [SOURCE, AUTHOR / 'WhitneySelfPosition.lean',
    ROOT / 'research/mathlib_foundations/CompactImmersion.lean',
    ROOT / 'research/mathlib_foundations/FiniteRegularFiber.lean',
    ROOT / 'research/mathlib_foundations/CompactSelfIntersections.lean',
    ROOT / 'research/mathlib_foundations/Applications.lean']
tracked = list(dict.fromkeys(source_paths + cached + [CONFIG, Path(__file__).resolve()]))
before = {str(p.relative_to(ROOT)): sha(p) for p in tracked}

def statement(text):
    x = text.index('theorem exists_relative_finite_self_position')
    y = text.index(':= by', x)
    return re.sub(r'\s+', ' ', text[x:y]).strip()
same_statement = statement(SOURCE.read_text()) == statement((AUTHOR / 'FiniteWhitneySelfPosition.lean').read_text())
assert same_statement
queries = ['Poincare4D.CoreReembedding.ReusableFiniteWhitneySelfPosition.exists_relative_finite_self_position']
runs = []

def run(name, args):
    log = EVIDENCE / (name + '.log')
    with log.open('w') as f:
        r = subprocess.run([str(lean)] + args, cwd=ROOT / 'stable435/formal', env=env,
            stdout=f, stderr=subprocess.STDOUT)
    runs.append({'name': name, 'exit_code': r.returncode, 'log_bytes': log.stat().st_size,
        'log': str(log.relative_to(ROOT))})
    print(name, r.returncode, log.stat().st_size, flush=True)
    return r.returncode == 0

compiled = run('ReusableFiniteWhitneySelfPosition', ['--root=' + str(AUTHOR),
    '-o', str(OBJECTS / 'ReusableFiniteWhitneySelfPosition.olean'), str(SOURCE)])
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import ReusableFiniteWhitneySelfPosition\n'
    + ''.join('#print axioms ' + q + '\n#check @' + q + '\n' for q in queries))
axiom_ok = compiled and run('AxiomAudit', ['--root=' + str(EVIDENCE), str(audit)])
text = (EVIDENCE / 'AxiomAudit.log').read_text() if axiom_ok else ''
axioms = sorted(set(a.strip() for s in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', text, re.S)
    for a in s.split(',') if a.strip()))
after = {str(p.relative_to(ROOT)): sha(p) for p in tracked}
record = {'scope': 'Independent fresh consumer-source compile and one terminal axiom/type query. Direct cached prerequisite objects reused and recorded; no full recursive dependency audit.',
    'sources': {str(SOURCE.relative_to(ROOT)): sha(SOURCE)}, 'source_count': 1,
    'all_public_queries': queries, 'public_query_count': len(queries), 'axioms': axioms,
    'runs': runs, 'cached_direct_prerequisite_artifacts': [str(p.relative_to(ROOT)) for p in cached],
    'foundation_dependencies_use_independent_prior_fresh_objects': True,
    'old_interface_statement_identical_after_whitespace_normalization': same_statement,
    'tracked_hash_count': len(tracked), 'before': before, 'after': after,
    'hashes_unchanged': before == after,
    'pass': compiled and axiom_ok and runs[0]['log_bytes'] == 0 and before == after
      and same_statement and len(re.findall(r'depends on axioms:', text)) == 1
      and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('PASS', record['pass'], 'tracked', len(tracked), flush=True)
raise SystemExit(0 if record['pass'] else 1)
