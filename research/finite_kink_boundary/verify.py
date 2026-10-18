from pathlib import Path
import datetime, hashlib, json, os, re, subprocess, time

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
FORMAL = ROOT / 'stable435/formal'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin'
EVIDENCE = WORK / 'evidence'
EVIDENCE.mkdir(exist_ok=True)
SOURCES = [WORK / (name + '.lean') for name in ['FiniteKinkBoundaryDefs', 'FiniteKinkBoundaryLocal', 'FiniteKinkBoundaryOutside', 'FiniteKinkBoundaryAtlas']]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
EXPECTED = {'FiniteKinkBoundaryDefs.lean': '3143f03bead9f8c00b50ba01ef23af6b5e72b48c0153ac3a95613227defd474b', 'FiniteKinkBoundaryLocal.lean': '9cbe0afc4e32eef25e89fc016b353bdafb0bf76c0aa4b37c8aaec7867af87cf8', 'FiniteKinkBoundaryOutside.lean': 'aeb07fa99417ba5ca0df8bb7764dd5486d6a23c2e083a7275911d37575fe31d1', 'FiniteKinkBoundaryAtlas.lean': '1641ac68255754125c3d094c503b655fa2a9262efeb5c5109db86e6e20fdd798'}
assert all(sha(p) == EXPECTED[p.name] for p in SOURCES)
search = [WORK, ROOT / 'research/finite_kink_atlas', FORMAL, ROOT / 'stable435/differential-geometry']
search += sorted(p for p in (FORMAL / '.lake/packages').iterdir() if p.is_dir())
seen = set()
unresolved = set()

def without_comments(text):
    out = []; depth = 0; i = 0; quoted = False
    while i < len(text):
        pair = text[i:i+2]
        if depth:
            if pair == '/-': depth += 1; i += 2; continue
            if pair == '-/': depth -= 1; i += 2; continue
            if text[i] == '\n': out.append('\n')
            i += 1; continue
        if not quoted and pair == '/-': depth = 1; i += 2; continue
        if not quoted and pair == '--':
            end = text.find('\n', i)
            if end < 0: break
            out.append('\n'); i = end + 1; continue
        if text[i] == '"': quoted = not quoted
        if quoted and text[i] == '\\' and i + 1 < len(text):
            out.extend(text[i:i+2]); i += 2; continue
        out.append(text[i]); i += 1
    return ''.join(out)

def visit(p):
    p = p.resolve()
    if p in seen: return
    seen.add(p)
    header_imports = []
    for line in without_comments(p.read_text()).splitlines():
        if not line.strip() or line.strip() in {'module', 'prelude'}: continue
        found = re.match(r'^\s*(?:public\s+)?import\s+([^\n]+)', line)
        if found: header_imports.append(found[1])
        else: break
    for line in header_imports:
        for module in line.split('--')[0].split():
            if module == 'all': continue
            if not re.fullmatch(r'[\w.]+', module): continue
            rel = Path(*module.split('.')).with_suffix('.lean')
            found = next((b / rel for b in search if (b / rel).is_file()), None)
            if found is not None: visit(found)
            elif not module.startswith(('Lean', 'Init', 'Std')): unresolved.add(module)

for source in SOURCES: visit(source)
assert not unresolved, sorted(unresolved)
inputs = sorted(seen) + [FORMAL / 'lean-toolchain', FORMAL / 'lake-manifest.json']
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in inputs}
before = hashes()
(EVIDENCE / 'source-hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
names = []
for source, ns in zip(SOURCES, ['Poincare4D.FiniteKinkBoundary'] * 4):
    for n, line in enumerate(source.read_text().splitlines(), 1):
        match = re.match(r'^(?:abbrev|def|theorem)\s+([\w\u0080-\uffff]+)', line)
        if match: names.append({'name': ns + '.' + match[1], 'line': n, 'source': source.name})
assert len(names) == 44
(EVIDENCE / 'public-declarations.json').write_text(json.dumps(names, indent=2) + '\n')
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import FiniteKinkBoundaryAtlas\n' + '\n'.join('#print axioms ' + x['name'] for x in names) + '\n')
env = os.environ.copy()
env['PATH'] = str(TOOL) + ':' + env['PATH']
base = subprocess.check_output([str(TOOL / 'lake'), 'env', 'printenv', 'LEAN_PATH'], cwd=FORMAL, env=env, text=True).strip()
env['LEAN_PATH'] = ':'.join(map(str, search[:2])) + ':' + base
version = subprocess.check_output([str(TOOL / 'lean'), '--version'], text=True).strip()
(EVIDENCE / 'environment.json').write_text(json.dumps({'version': version, 'cwd': str(FORMAL), 'LEAN_PATH': env['LEAN_PATH']}, indent=2) + '\n')
runs = []
for name, args in [(p.stem, [str(p), '-o', str(p.with_suffix('.olean'))]) for p in SOURCES] + [('all-public-axioms', [str(audit)])]:
    cmd = [str(TOOL / 'lean'), '--root=' + str(WORK)] + args
    t = time.monotonic()
    p = subprocess.run(cmd, cwd=FORMAL, env=env, text=True, capture_output=True)
    log = p.stdout + p.stderr
    (EVIDENCE / (name + '.log')).write_text(log)
    runs.append({'stage': name, 'command': cmd, 'exit_code': p.returncode, 'warnings': log.count('warning:'), 'diagnostic_bytes': len(log.encode()), 'seconds': round(time.monotonic() - t, 3)})
    print(name, p.returncode, flush=True)
    if p.returncode: raise RuntimeError(log)
log = (EVIDENCE / 'all-public-axioms.log').read_text()
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log) for a in group.split(',') if a.strip()})
count = len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)", log, re.M))
after = hashes()
(EVIDENCE / 'source-hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
ok = all(x['exit_code'] == 0 and x['warnings'] == 0 for x in runs) and all(x['diagnostic_bytes'] == 0 for x in runs[:-1]) and count == 44 and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'} and before == after
result = {'verification_passed': ok, 'toolchain': version, 'source_sha256': {p.name: sha(p) for p in SOURCES}, 'runs': runs, 'all_public_queries': count, 'axioms': axioms, 'transitive_source_count': len(seen), 'recorded_hash_count': len(before), 'hashes_unchanged': before == after, 'unresolved_imports': sorted(unresolved), 'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'scope': 'For every finite n and every sign, including n=0: the literal physical boundary of the actual n-local-piece quotient, complete disjoint-sum preimages and all-2*n trace compatibility, closedness, and a complete H4 atlas with entire-source normal-zero identification and exact Mathlib boundary/interior equations. The outer face correspondence is proved using the actual positive scaling homeomorphism. No desired atlas or boundary identification is assumed. No preferred framing or standardness claim.'}
(EVIDENCE / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'runs'}, indent=2), flush=True)
raise SystemExit(0 if ok else 1)
