from pathlib import Path
import hashlib, json, os, re, subprocess

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
AUTHOR = ROOT / 'research/mathlib_foundations'
SOURCE = AUTHOR / 'CoincidenceStability.lean'
PREREQUISITE = AUTHOR / 'CompactRegularStability.lean'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
own_queries = re.findall(r'^theorem\s+([\w.]+)', SOURCE.read_text(), re.M)
prerequisite_queries = re.findall(r'^theorem\s+([\w.]+)', PREREQUISITE.read_text(), re.M)
queries = prerequisite_queries + own_queries
assert len(own_queries) == 2 and len(prerequisite_queries) == 2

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

assert not re.findall(r'\b(?:sorry|axiom|admit)\b', strip_comments(SOURCE.read_text()))
initial_sha = sha(SOURCE)
versions = [
    ('435', ROOT / 'toolchains/lean-4.35.0-darwin_aarch64',
        json.loads((AUTHOR / 'environment.json').read_text())['LEAN_PATH'],
        ROOT / 'stable435/formal/.lake/packages/mathlib'),
    ('436', ROOT / 'toolchains/lean-4.36.0-rc1-darwin_aarch64',
        json.loads((AUTHOR / 'verification-436/verification.json').read_text())['lean_path'],
        ROOT / 'research/mathlib_upstream')]
final = []
for label, toolchain, base_path, mathlib in versions:
    evidence = HERE / ('evidence_coincidence-' + label)
    objects = evidence / 'objects'
    objects.mkdir(parents=True, exist_ok=True)
    paths = [str(objects)] + base_path.split(':')
    assert not any('differential-geometry' in p or 'Poincare' in p for p in paths)
    env = os.environ.copy(); env['LEAN_PATH'] = ':'.join(paths)
    roots = [AUTHOR]
    roots += [Path(p.split('/.lake/build/lib/lean')[0]) for p in paths if '/.lake/build/lib/lean' in p]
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
    visit('CoincidenceStability')
    assert not unresolved, unresolved
    configs = [Path(__file__).resolve(), mathlib / 'lean-toolchain', mathlib / 'lake-manifest.json']
    configs += [mathlib / f for f in ['lakefile.toml', 'lakefile.lean'] if (mathlib / f).is_file()]
    tracked = list(dict.fromkeys(list(headers.values()) + configs))
    before = {str(p.relative_to(ROOT)): sha(p) for p in tracked}
    runs = []
    lean = toolchain / 'bin/lean'
    def run(name, args):
        log = evidence / (name + '.log')
        cmd = [str(lean)] + args
        with log.open('w') as f:
            r = subprocess.run(cmd, cwd=ROOT / 'stable435/formal', env=env,
                stdout=f, stderr=subprocess.STDOUT)
        runs.append({'name': name, 'command': cmd, 'exit_code': r.returncode,
            'log_bytes': log.stat().st_size, 'log': str(log.relative_to(ROOT))})
        print(label, name, r.returncode, log.stat().st_size, flush=True)
        return r.returncode == 0
    compiled = True
    for module in ['CompactRegularStability', 'CoincidenceStability']:
        ok = run(module, ['--root=' + str(AUTHOR), '-o',
            str(objects / (module + '.olean')), str(AUTHOR / (module + '.lean'))])
        compiled = compiled and ok
        if not ok: break
    audit = evidence / 'AxiomAudit.lean'
    audit.write_text('import CoincidenceStability\n' + ''.join(
        '#print axioms ' + q + '\n#check @' + q + '\n' for q in queries))
    audited = compiled and run('AxiomAudit', ['--root=' + str(evidence), str(audit)])
    text = (evidence / 'AxiomAudit.log').read_text() if audited else ''
    axioms = sorted(set(a.strip() for s in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', text, re.S)
        for a in s.split(',') if a.strip()))
    after = {str(p.relative_to(ROOT)): sha(p) for p in tracked}
    record = {'scope': 'Independent new CoincidenceStability whole-source gate, freshly rebuilt CompactRegularStability prerequisite; both own2 and prerequisite2 queried; cached Mathlib reused.',
        'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip(),
        'mathlib_commit': subprocess.check_output(['git', '-C', str(mathlib), 'rev-parse', 'HEAD'], text=True).strip(),
        'sources': {str(SOURCE.relative_to(ROOT)): sha(SOURCE)}, 'source_count': 1,
        'own_public_queries': own_queries, 'own_public_count': len(own_queries),
        'fresh_prerequisites': {str(PREREQUISITE.relative_to(ROOT)): sha(PREREQUISITE)},
        'prerequisite_queries': prerequisite_queries,
        'all_public_queries': queries, 'query_count': len(queries), 'axioms': axioms, 'runs': runs,
        'actual_recursive_header_count': len(headers), 'tracked_hash_count': len(tracked),
        'before': before, 'after': after, 'hashes_unchanged': before == after,
        'unresolved_imports': unresolved, 'lean_path': env['LEAN_PATH'],
        'pass': compiled and audited and len(runs) == 3 and all(r['exit_code'] == 0 and r['log_bytes'] == 0 for r in runs[:-1]) and before == after
          and sha(SOURCE) == initial_sha and len(re.findall(r'depends on axioms:', text)) == len(queries)
          and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}}
    (evidence / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
    final.append({'version': label, 'pass': record['pass'], 'evidence': str((evidence / 'verification.json').relative_to(ROOT))})
    if not record['pass']: break
freeze = {'status': 'independent_final_pass' if len(final) == 2 and all(r['pass'] for r in final) else 'gate_incomplete',
    'sources': {str(SOURCE.relative_to(ROOT)): sha(SOURCE)}, 'all_public_queries': queries,
    'own_public_count': len(own_queries), 'total_queries': len(queries), 'versions': final, 'scope': 'Independent review of CoincidenceStability only; reviewer-authored CompactRegularStability is an explicitly separated prerequisite, not independently self-reviewed.'}
(HERE / 'coincidence-review-summary.json').write_text(json.dumps(freeze, indent=2) + '\n')
print('FINAL', freeze['status'], sha(SOURCE), flush=True)
raise SystemExit(0 if freeze['status'] == 'independent_final_pass' else 1)
