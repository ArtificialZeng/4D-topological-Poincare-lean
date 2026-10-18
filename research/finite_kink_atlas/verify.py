from pathlib import Path
import datetime, hashlib, json, os, re, subprocess, time

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
FORMAL = ROOT / 'stable435/formal'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin'
EVIDENCE = WORK / 'evidence'
EVIDENCE.mkdir(exist_ok=True)
SOURCES = [WORK / (name + '.lean') for name in ['FiniteKinkAnnuli', 'FiniteKinkLocalAtlas', 'FiniteKinkOutsideAtlas', 'FiniteKinkAtlas']]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
EXPECTED = {'FiniteKinkAnnuli.lean': '6e859d027a41340469a0f26b37e0107c5475ab5efdf4343366f33f16dbd79ff3', 'FiniteKinkLocalAtlas.lean': '99d8680ae304c9297f6289ceddec9092f307229381258f36d3cd889057fc4929', 'FiniteKinkOutsideAtlas.lean': '42918ced822b176a8556a1bf3cc78dbd5bf9f64c137cd4c1424efa2d3b105419', 'FiniteKinkAtlas.lean': '07ea5d65aa414387d53117ed2f26b6eedbd42308f9225b5b2236ad2290177e70'}
assert all(sha(p) == EXPECTED[p.name] for p in SOURCES)
search = [WORK, FORMAL, ROOT / 'stable435/differential-geometry']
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
for source, ns in zip(SOURCES, ['Poincare4D.FiniteKinkAtlas'] * 4):
    for n, line in enumerate(source.read_text().splitlines(), 1):
        match = re.match(r'^(?:abbrev|def|theorem|instance)\s+([\w\u0080-\uffff]+)', line)
        if match: names.append({'name': ns + '.' + match[1], 'line': n, 'source': source.name})
assert len(names) == 74
(EVIDENCE / 'public-declarations.json').write_text(json.dumps(names, indent=2) + '\n')
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import FiniteKinkAtlas\n' + '\n'.join('#print axioms ' + x['name'] for x in names) + '\n')
env = os.environ.copy()
env['PATH'] = str(TOOL) + ':' + env['PATH']
base = subprocess.check_output([str(TOOL / 'lake'), 'env', 'printenv', 'LEAN_PATH'], cwd=FORMAL, env=env, text=True).strip()
env['LEAN_PATH'] = ':'.join(map(str, search[:1])) + ':' + base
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
ok = all(x['exit_code'] == 0 and x['warnings'] == 0 for x in runs) and all(x['diagnostic_bytes'] == 0 for x in runs[:-1]) and count == 74 and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'} and before == after
result = {'verification_passed': ok, 'toolchain': version, 'source_sha256': {p.name: sha(p) for p in SOURCES}, 'runs': runs, 'all_public_queries': count, 'axioms': axioms, 'transitive_source_count': len(seen), 'recorded_hash_count': len(before), 'hashes_unchanged': before == after, 'unresolved_imports': sorted(unresolved), 'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'scope': 'A complete actual H4 topological atlas for every finite n and every sign:Fin n→Bool, including n=0, on the genuine one-outside n-local-piece quotient. Shared actual annuli, translated offtrace windows and an explicitly invertible scaled outer band give exhaustive coverage. Second countability and C0 manifold structure are derived. Literal physical-boundary identification, a core, framing and standardness are not claimed in these four sources.'}
(EVIDENCE / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'runs'}, indent=2), flush=True)
raise SystemExit(0 if ok else 1)
