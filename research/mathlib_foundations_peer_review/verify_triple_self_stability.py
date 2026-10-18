from pathlib import Path
import hashlib, json, os, re, subprocess

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
AUTHOR = ROOT / 'research/mathlib_foundations'
EVIDENCE = HERE / 'evidence_triple_self_stability_435'
OBJECTS = EVIDENCE / 'objects'
OBJECTS.mkdir(parents=True, exist_ok=True)
LEAN = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
MODULES = ['CompactRegularStability', 'CompactTripleAvoidance', 'SelfCoincidenceStability']
OWN = MODULES[1:]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

environment = AUTHOR / 'environment.json'
base_paths = json.loads(environment.read_text())['LEAN_PATH'].split(':')
paths = [str(OBJECTS)] + [p for p in base_paths if Path(p) != AUTHOR]
assert not any('differential-geometry' in p or 'Poincare' in p or Path(p) == AUTHOR for p in paths)
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join(paths)
sources = [AUTHOR / (m + '.lean') for m in MODULES]
queries = []
for m in OWN:
    names = re.findall(r'^\s*theorem\s+([\w.]+)', (AUTHOR / (m + '.lean')).read_text(), re.M)
    assert len(names) == 2, (m, names)
    queries.extend(names)

# This is deliberately a small recompile, not a new recursive Mathlib audit.
# Record all own/prerequisite text, the exact environment/configuration, and
# direct native import source/object bundles; ordinary cached Mathlib is reused.
tracked = sources + [Path(__file__).resolve(), environment]
tracked += [AUTHOR / (m + '-freeze.json') for m in MODULES]
mathlib = ROOT / 'stable435/formal/.lake/packages/mathlib'
tracked += [mathlib / n for n in ['lean-toolchain', 'lake-manifest.json', 'lakefile.lean']]
native_imports = set()
for p in sources:
    native_imports.update(re.findall(r'^\s*(?:public\s+)?import\s+(Mathlib[\w.]*)', p.read_text(), re.M))
for name in sorted(native_imports):
    rel = Path(*name.split('.'))
    tracked.append(mathlib / rel.with_suffix('.lean'))
    obj = mathlib / '.lake/build/lib/lean' / rel
    tracked.extend(p for suffix in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']
                   if (p := Path(str(obj) + suffix)).is_file())
tracked = list(dict.fromkeys(tracked))
before = {str(p.relative_to(ROOT)): sha(p) for p in tracked}
runs = []

def run(name, args):
    log = EVIDENCE / (name + '.log')
    command = [str(LEAN)] + args
    with log.open('w') as f:
        result = subprocess.run(command, env=env, cwd=ROOT / 'stable435/formal',
                                stdout=f, stderr=subprocess.STDOUT)
    record = {'name': name, 'command': command, 'exit_code': result.returncode,
              'log_bytes': log.stat().st_size, 'log': str(log.relative_to(ROOT))}
    runs.append(record)
    print(name, result.returncode, log.stat().st_size, flush=True)
    return result.returncode == 0

compiled = True
for module, source in zip(MODULES, sources):
    result = run(module, ['--root=' + str(AUTHOR), '-o',
        str(OBJECTS / (module + '.olean')), str(source)])
    compiled = compiled and result
    if not result:
        break

audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import CompactTripleAvoidance\nimport SelfCoincidenceStability\n' + ''.join(
    '#print axioms ' + q + '\n#check @' + q + '\n' for q in queries))
audited = compiled and run('AxiomAudit', ['--root=' + str(EVIDENCE), str(audit)])
text = (EVIDENCE / 'AxiomAudit.log').read_text() if audited else ''
axioms = sorted(set(a.strip() for s in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', text, re.S)
                    for a in s.split(',') if a.strip()))
after = {str(p.relative_to(ROOT)): sha(p) for p in tracked}
freeze_match = all(json.loads((AUTHOR / (m + '-freeze.json')).read_text())['sources'][
    str((AUTHOR / (m + '.lean')).relative_to(ROOT))] == sha(AUTHOR / (m + '.lean')) for m in OWN)
record = {
    'scope': 'Independent semantic review and fresh Lean 4.35 compilation of two new modules/all four public declarations. Reviewer-authored CompactRegularStability is freshly rebuilt only as a prerequisite, not self-reviewed.',
    'own_sources': {str((AUTHOR / (m + '.lean')).relative_to(ROOT)): sha(AUTHOR / (m + '.lean')) for m in OWN},
    'fresh_prerequisite': {str(sources[0].relative_to(ROOT)): sha(sources[0])},
    'own_source_count': 2, 'own_public_count': 4, 'all_public_queries': queries,
    'toolchain': subprocess.check_output([str(LEAN), '--version'], text=True).strip(),
    'mathlib_commit': subprocess.check_output(['git', '-C', str(mathlib), 'rev-parse', 'HEAD'], text=True).strip(),
    'lean_path': env['LEAN_PATH'], 'runs': runs, 'axioms': axioms,
    'direct_native_imports': sorted(native_imports),
    'hash_scope': 'Own/prerequisite sources, freeze manifests, environment/configuration and direct native import source/object bundles; not a fresh recursive Mathlib closure build.',
    'before': before, 'after': after, 'tracked_count': len(tracked),
    'hashes_unchanged': before == after, 'freeze_match': freeze_match,
    'pass': compiled and audited and len(runs) == 4 and all(r['log_bytes'] == 0 for r in runs[:-1])
        and len(re.findall(r'depends on axioms:', text)) == 4
        and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
        and before == after and freeze_match,
}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', record['pass'], flush=True)
raise SystemExit(0 if record['pass'] else 1)
