#!/usr/bin/env python3
"""Fresh dual-version complete-source and public-declaration author check."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
MODULES = ['FiniteRegularFiber', 'CompactSelfIntersections', 'ProperSelfIntersections']
SOURCE = HERE / 'ProperSelfIntersections.lean'
QUERY = 'IsProperMap.finite_doubleValues_of_injective_fderiv_difference'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
initial = sha(SOURCE)
assert re.findall(r'^theorem\s+([\w.]+)', SOURCE.read_text(), re.M) == [QUERY]
assert not re.search(r'\b(?:sorry|admit|axiom|set_option)\b', SOURCE.read_text())
assert re.findall(r'^public import (\S+)', SOURCE.read_text(), re.M) == [
    'CompactSelfIntersections', 'Mathlib.Topology.Maps.Proper.Basic']
versions = [
    ('435', ROOT / 'toolchains/lean-4.35.0-darwin_aarch64',
     ROOT / 'stable435/formal/.lake/packages/mathlib'),
    ('436', ROOT / 'toolchains/lean-4.36.0-rc1-darwin_aarch64',
     ROOT / 'research/mathlib_upstream')]
final = []
for label, toolchain, mathlib in versions:
    baseline_path = HERE / ('verification-' + label + '-triple/verification.json')
    baseline = json.loads(baseline_path.read_text())
    assert baseline['pass']
    evidence = HERE / ('proper-self-intersections-' + label)
    objects = evidence / 'objects'
    if objects.exists(): shutil.rmtree(objects)
    objects.mkdir(parents=True)
    paths = [p for p in baseline['lean_path'].split(os.pathsep)
             if p and not Path(p).resolve().is_relative_to(HERE)]
    assert all('differential-geometry' not in p and 'Poincare' not in p
               and 'core_reembedding' not in p for p in paths)
    env = os.environ.copy(); env.pop('LEAN_SYSROOT', None)
    env['PATH'] = str(toolchain / 'bin') + os.pathsep + env.get('PATH', '')
    env['LEAN_PATH'] = os.pathsep.join([str(objects)] + paths)
    sources = [HERE / (m + '.lean') for m in MODULES]
    for p in sources[:-1]:
        assert sha(p) == baseline['sources'][str(p.relative_to(ROOT))]
    configs = [Path(__file__).resolve(), HERE / 'environment.json', baseline_path,
               mathlib / 'lean-toolchain', mathlib / 'lake-manifest.json']
    configs += [mathlib / f for f in ['lakefile.toml', 'lakefile.lean']
                if (mathlib / f).is_file()]
    tracked = sources + configs
    before = {str(p.relative_to(ROOT)): sha(p) for p in tracked}
    runs = []; lean = toolchain / 'bin/lean'

    def run(name, arguments):
        log = evidence / (name + '.log'); command = [str(lean)] + arguments
        with log.open('w') as output:
            result = subprocess.run(command, cwd=HERE, env=env,
                                    stdout=output, stderr=subprocess.STDOUT)
        runs.append({'name': name, 'command': command, 'exit_code': result.returncode,
                     'log_bytes': log.stat().st_size, 'log': str(log.relative_to(ROOT))})
        print(label, name, result.returncode, log.stat().st_size, flush=True)
        return result.returncode == 0

    compiled = True
    for module in MODULES:
        if not run(module, ['--root=' + str(HERE), '-o', str(objects / (module + '.olean')),
                            str(HERE / (module + '.lean'))]):
            compiled = False; break
    audit = evidence / 'AxiomAudit.lean'
    audit.write_text('import ProperSelfIntersections\n#print axioms ' + QUERY +
                     '\n#check @' + QUERY + '\n')
    audited = compiled and run('AxiomAudit', ['--root=' + str(evidence), str(audit)])
    text = (evidence / 'AxiomAudit.log').read_text() if audited else ''
    groups = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', text, re.S)
    axioms = sorted({a.strip() for group in groups for a in group.split(',') if a.strip()})
    after = {str(p.relative_to(ROOT)): sha(p) for p in tracked}
    passed = compiled and audited and all(r['log_bytes'] == 0 for r in runs[:3]) \
        and len(groups) == 1 and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'} \
        and before == after and sha(SOURCE) == initial
    record = {
        'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'scope': 'Author complete fresh source and its sole public query; both generic prerequisites also freshly compiled. Normal cached Mathlib dependencies reused; no whole dependency closure rebuild or hash claim.',
        'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip(),
        'mathlib_commit': subprocess.check_output(['git', '-C', str(mathlib), 'rev-parse', 'HEAD'], text=True).strip(),
        'sources': {str(SOURCE.relative_to(ROOT)): initial}, 'source_count': 1,
        'fresh_dependencies': {str(p.relative_to(ROOT)): sha(p) for p in sources[:-1]},
        'all_public_queries': [QUERY], 'query_count': 1, 'axioms': axioms, 'runs': runs,
        'tracked_hash_count': len(tracked), 'before': before, 'after': after,
        'hashes_unchanged': before == after, 'forbidden_token_count': 0,
        'special_option_count': 0, 'lean_path': env['LEAN_PATH']}
    (evidence / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
    final.append({'version': label, 'pass': passed,
                  'evidence': str((evidence / 'verification.json').relative_to(ROOT))})
    if not passed: break
freeze = {'status': 'final_author_pass_frozen' if len(final) == 2 and all(r['pass'] for r in final)
          else 'gate_incomplete', 'sources': {str(SOURCE.relative_to(ROOT)): initial},
          'all_public_queries': [QUERY], 'public_count': 1, 'versions': final}
(HERE / 'ProperSelfIntersections-freeze.json').write_text(json.dumps(freeze, indent=2) + '\n')
print('FINAL', freeze['status'], initial, flush=True)
raise SystemExit(0 if freeze['status'] == 'final_author_pass_frozen' else 1)
