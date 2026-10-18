#!/usr/bin/env python3
"""Fresh dual-version author gate for the two self-coincidence declarations."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'SelfCoincidenceStability.lean'
DEPENDENCY = HERE / 'CompactRegularStability.lean'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
queries = re.findall(r'^theorem\s+([\w.]+)', SOURCE.read_text(), re.M)
assert len(queries) == 2
initial_sha = sha(SOURCE)
dependency_sha = sha(DEPENDENCY)
assert dependency_sha == '56025743d4d1f4363ac34c9a656e83b012a42b3898c20139f3c1e3d20179e18a'


def strip_comments(text):
    result, i, depth, string = [], 0, 0, False
    while i < len(text):
        if not depth and string:
            if text[i] == '\\': i += 2
            elif text[i] == '"': string = False; result.append(' '); i += 1
            else:
                if text[i] == '\n': result.append('\n')
                i += 1
        elif not depth and text[i] == '"': string = True; result.append(' '); i += 1
        elif text[i:i+2] == '/-': depth += 1; i += 2
        elif depth and text[i:i+2] == '-/': depth -= 1; i += 2
        elif depth:
            if text[i] == '\n': result.append('\n')
            i += 1
        elif text[i:i+2] == '--':
            j = text.find('\n', i)
            if j < 0: break
            result.append('\n'); i = j + 1
        else: result.append(text[i]); i += 1
    assert depth == 0
    return ''.join(result)


code = strip_comments(SOURCE.read_text())
assert not re.findall(r'\b(?:sorry|axiom|admit)\b', code)
assert not re.search(r'\bset_option\b', code)
assert re.findall(r'^public import (\S+)', code, re.M) == [
    'CompactRegularStability', 'Mathlib.Analysis.Calculus.ContDiff.Comp',
    'Mathlib.Analysis.Calculus.ContDiff.Operations']
versions = [
    ('435', ROOT / 'toolchains/lean-4.35.0-darwin_aarch64',
        json.loads((HERE / 'environment.json').read_text())['LEAN_PATH'],
        ROOT / 'stable435/formal/.lake/packages/mathlib'),
    ('436', ROOT / 'toolchains/lean-4.36.0-rc1-darwin_aarch64',
        json.loads((HERE / 'verification-436/verification.json').read_text())['lean_path'],
        ROOT / 'research/mathlib_upstream')]
final = []
for label, toolchain, base_path, mathlib in versions:
    evidence = HERE / ('self-coincidence-stability-' + label)
    objects = evidence / 'objects'
    if objects.exists(): shutil.rmtree(objects)
    objects.mkdir(parents=True)
    # No author/prior foundation objects can resolve either candidate module.
    package_paths = [p for p in base_path.split(os.pathsep)
                     if p and not Path(p).resolve().is_relative_to(HERE)]
    assert all('differential-geometry' not in p and 'Poincare' not in p
               and 'core_reembedding' not in p for p in package_paths)
    env = os.environ.copy()
    env.pop('LEAN_SYSROOT', None)
    env['PATH'] = str(toolchain / 'bin') + os.pathsep + env.get('PATH', '')
    env['LEAN_PATH'] = os.pathsep.join([str(objects)] + package_paths)
    roots = [HERE]
    roots += [Path(p.split('/.lake/build/lib/lean')[0]) for p in package_paths
              if '/.lake/build/lib/lean' in p]
    roots += [toolchain / 'src/lean', toolchain / 'src/lean/lake']
    headers, unresolved = {}, []

    def visit(module):
        if module in headers: return
        rel = Path(*module.split('.')).with_suffix('.lean')
        p = next((r / rel for r in roots if (r / rel).is_file()), None)
        if p is None: unresolved.append(module); return
        headers[module] = p
        for line in strip_comments(p.read_text()).splitlines():
            m = re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)', line)
            if m:
                for dep in m.group(1).split():
                    if dep != 'all': visit(dep)

    visit('SelfCoincidenceStability')
    assert not unresolved, unresolved
    configs = [Path(__file__).resolve(), HERE / 'environment.json',
               mathlib / 'lean-toolchain', mathlib / 'lake-manifest.json']
    configs += [mathlib / f for f in ['lakefile.toml', 'lakefile.lean']
                if (mathlib / f).is_file()]
    tracked = list(dict.fromkeys(list(headers.values()) + configs))
    before = {str(p.relative_to(ROOT)): sha(p) for p in tracked}
    runs = []
    lean = toolchain / 'bin/lean'

    def run(name, args):
        log = evidence / (name + '.log')
        cmd = [str(lean)] + args
        with log.open('w') as f:
            result = subprocess.run(cmd, cwd=HERE, env=env,
                                    stdout=f, stderr=subprocess.STDOUT)
        runs.append({'name': name, 'command': cmd, 'exit_code': result.returncode,
                     'log_bytes': log.stat().st_size, 'log': str(log.relative_to(ROOT))})
        print(label, name, result.returncode, log.stat().st_size, flush=True)
        return result.returncode == 0

    compiled = True
    for module in ['CompactRegularStability', 'SelfCoincidenceStability']:
        if not run(module, ['--root=' + str(HERE), '-o', str(objects / (module + '.olean')),
                            str(HERE / (module + '.lean'))]):
            compiled = False
            break
    audit = evidence / 'AxiomAudit.lean'
    audit.write_text('import SelfCoincidenceStability\n' + ''.join(
        '#print axioms ' + q + '\n#check @' + q + '\n' for q in queries))
    audited = compiled and run('AxiomAudit', ['--root=' + str(evidence), str(audit)])
    text = (evidence / 'AxiomAudit.log').read_text() if audited else ''
    axioms = sorted(set(a.strip() for s in re.findall(
        r'depends on axioms:\s*\[([^\]]*)\]', text, re.S)
                        for a in s.split(',') if a.strip()))
    after = {str(p.relative_to(ROOT)): sha(p) for p in tracked}
    passed = compiled and audited and all(r['log_bytes'] == 0 for r in runs[:2]) \
        and before == after and sha(SOURCE) == initial_sha and sha(DEPENDENCY) == dependency_sha \
        and len(re.findall(r'depends on axioms:', text)) == len(queries) \
        and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
    record = {
        'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'scope': 'Author gate: fresh prerequisite and complete own source; all two own public declarations. Normal cached Mathlib dependencies reused.',
        'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip(),
        'mathlib_commit': subprocess.check_output(['git', '-C', str(mathlib), 'rev-parse', 'HEAD'], text=True).strip(),
        'sources': {str(SOURCE.relative_to(ROOT)): sha(SOURCE)}, 'source_count': 1,
        'fresh_dependencies': {str(DEPENDENCY.relative_to(ROOT)): sha(DEPENDENCY)},
        'all_public_queries': queries, 'query_count': len(queries), 'axioms': axioms, 'runs': runs,
        'actual_recursive_header_count': len(headers), 'tracked_hash_count': len(tracked),
        'before': before, 'after': after, 'hashes_unchanged': before == after,
        'unresolved_imports': unresolved, 'forbidden_token_count': 0,
        'special_option_count': 0, 'lean_path': env['LEAN_PATH']}
    (evidence / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
    final.append({'version': label, 'pass': passed,
                  'evidence': str((evidence / 'verification.json').relative_to(ROOT))})
    if not passed: break
freeze = {
    'status': 'final_author_pass_frozen' if len(final) == 2 and all(r['pass'] for r in final) else 'gate_incomplete',
    'sources': {str(SOURCE.relative_to(ROOT)): sha(SOURCE)},
    'fresh_dependency': {str(DEPENDENCY.relative_to(ROOT)): sha(DEPENDENCY)},
    'all_public_queries': queries, 'public_count': len(queries), 'versions': final,
    'scope': 'Mathlib-only compact-pair self-coincidence stability; no target completeness or finite-dimensionality assumption.'}
(HERE / 'SelfCoincidenceStability-freeze.json').write_text(json.dumps(freeze, indent=2) + '\n')
print('FINAL', freeze['status'], initial_sha, flush=True)
raise SystemExit(0 if freeze['status'] == 'final_author_pass_frozen' else 1)
