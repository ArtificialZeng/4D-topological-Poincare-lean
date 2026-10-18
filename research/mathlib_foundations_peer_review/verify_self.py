from pathlib import Path
import hashlib, json, os, re, subprocess

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
AUTHOR = ROOT / 'research/mathlib_foundations'
NAMES = ['CompactImmersion', 'FiniteRegularFiber', 'CompactSelfIntersections', 'Applications']
OWN = NAMES[2:]
SOURCE = AUTHOR / 'CompactSelfIntersections.lean'
EVIDENCE = HERE / 'evidence_self'
OBJECTS = EVIDENCE / 'objects'
OBJECTS.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env.update(json.loads((AUTHOR / 'environment.json').read_text()))
base_paths = env['LEAN_PATH'].split(':')
assert all('Poincare' not in p and 'differential-geometry' not in p for p in base_paths)
env['LEAN_PATH'] = ':'.join([str(OBJECTS)] + base_paths)
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def without_comments(txt):
    out, i, depth, string = [], 0, 0, False
    while i < len(txt):
        if not depth and string:
            if txt[i] == '\\':
                i += 2
            elif txt[i] == '"':
                string = False; out.append(' '); i += 1
            else:
                if txt[i] == '\n': out.append('\n')
                i += 1
        elif not depth and txt[i] == '"':
            string = True; out.append(' '); i += 1
        elif txt[i:i+2] == '/-':
            depth += 1; i += 2
        elif depth and txt[i:i+2] == '-/':
            depth -= 1; i += 2
        elif depth:
            if txt[i] == '\n': out.append('\n')
            i += 1
        elif txt[i:i+2] == '--':
            end = txt.find('\n', i)
            if end < 0: break
            out.append('\n'); i = end + 1
        else:
            out.append(txt[i]); i += 1
    assert depth == 0
    return ''.join(out)

roots = [AUTHOR]
for p in base_paths:
    if '/.lake/build/lib/lean' in p:
        roots.append(Path(p.split('/.lake/build/lib/lean')[0]))
roots.append(ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/src/lean')
roots.append(ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/src/lean/lake')
sources, unresolved = {}, []

def visit(module):
    if module in sources: return
    rel = Path(*module.split('.')).with_suffix('.lean')
    found = next((r / rel for r in roots if (r / rel).is_file()), None)
    if found is None:
        unresolved.append(module); return
    sources[module] = found
    try:
        text = without_comments(found.read_text())
    except AssertionError:
        raise RuntimeError('comment parser failed in ' + str(found))
    for line in text.splitlines():
        m = re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)', line)
        if m:
            for dep in m.group(1).split():
                if dep != 'all': visit(dep)

for module in NAMES: visit(module)
assert not unresolved, sorted(set(unresolved))
assert not any('differential-geometry' in str(p) for p in sources.values())
configs = [AUTHOR / 'environment.json', ROOT / 'stable435/formal/lean-toolchain',
           ROOT / 'stable435/formal/lake-manifest.json', HERE / 'verify_self.py']
for f in ['lakefile.toml', 'lakefile.lean']:
    p = ROOT / 'stable435/formal' / f
    if p.exists(): configs.append(p)
tracked = list(dict.fromkeys(list(sources.values()) + configs))
before = {str(p.relative_to(ROOT)): sha(p) for p in tracked}
queries = []
for module in OWN:
    txt = (AUTHOR / (module + '.lean')).read_text()
    namespace = 'FoundationApplications.' if module == 'Applications' else ''
    queries += [namespace + q for q in re.findall(r'^\s*theorem\s+([\w.]+)', txt, re.M)]
assert len(queries) == 7, queries
runs = []

def run(name, args):
    log = EVIDENCE / (name + '.log')
    with log.open('w') as f:
        result = subprocess.run([str(lean)] + args,
            cwd=ROOT / 'stable435/formal', env=env, stdout=f, stderr=subprocess.STDOUT)
    rec = {'name': name, 'exit_code': result.returncode, 'log_bytes': log.stat().st_size,
           'log': str(log.relative_to(ROOT))}
    runs.append(rec)
    print(name, result.returncode, log.stat().st_size, flush=True)
    return result.returncode == 0

compiled = True
for module in NAMES:
    ok = run(module, ['--root=' + str(AUTHOR), '-o',
        str(OBJECTS / (module + '.olean')), str(AUTHOR / (module + '.lean'))])
    compiled = compiled and ok
    if not ok: break
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import CompactSelfIntersections\nimport Applications\n' + ''.join('#print axioms ' + q + '\n' for q in queries)
    + '\n' + ''.join('#check @' + q + '\n' for q in queries))
axiom_ok = compiled and run('AxiomAudit', ['--root=' + str(EVIDENCE), str(audit)])
axiom_text = (EVIDENCE / 'AxiomAudit.log').read_text() if axiom_ok else ''
axioms = sorted(set(a.strip() for s in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', axiom_text, re.S)
                     for a in s.split(',') if a.strip()))
after = {str(p.relative_to(ROOT)): sha(p) for p in tracked}
forbidden = [(m, q) for m in OWN for q in re.findall(r'\b(?:sorry|admit|axiom)\b', without_comments((AUTHOR / (m + '.lean')).read_text()))]
record = {'scope': 'Independent complete own-source fresh compilation and all explicit-public axiom queries; existing Mathlib objects reused.',
    'sources': {str((AUTHOR / (m + '.lean')).relative_to(ROOT)): sha(AUTHOR / (m + '.lean')) for m in OWN}, 'source_count': 2,
    'fresh_prerequisites': {str((AUTHOR / (m + '.lean')).relative_to(ROOT)): sha(AUTHOR / (m + '.lean')) for m in NAMES[:2]},
    'all_public_queries': queries, 'public_query_count': len(queries), 'axioms': axioms,
    'runs': runs, 'actual_recursive_header_count': len(sources), 'tracked_hash_count': len(before),
    'before': before, 'after': after, 'hashes_unchanged': before == after,
    'unresolved_imports': unresolved, 'forbidden': forbidden,
    'environment_has_no_project_or_reference_path': True,
    'pass': compiled and axiom_ok and len(runs) == len(NAMES) + 1 and all(r['exit_code'] == 0 and r['log_bytes'] == 0 for r in runs[:-1]) and before == after
      and not forbidden and len(re.findall(r'depends on axioms:', axiom_text)) == len(queries)
      and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('PASS', record['pass'], 'headers', len(sources), 'tracked', len(before), flush=True)
raise SystemExit(0 if record['pass'] else 1)
