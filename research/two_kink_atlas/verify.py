from pathlib import Path
import datetime, hashlib, json, os, re, subprocess, time

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
FORMAL = ROOT / 'stable435/formal'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin'
EVIDENCE = WORK / 'evidence'
EVIDENCE.mkdir(exist_ok=True)
SOURCES = [WORK / (name + '.lean') for name in ['SigmaAdjunction', 'AdjunctionReindex', 'PortAnnuli', 'TwoKinkLocalAtlas', 'TwoKinkOutsideAtlas', 'TwoKinkAtlas']]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
EXPECTED = {
'SigmaAdjunction.lean': '10e756e87b0e9230b38ac5b581f6f00b439bb627c14819d066191b24e08a1c73',
'AdjunctionReindex.lean': '9d7c6c0b11b58b7850badefd806943a3768588fe081f827667dc9c19a387eb28',
'PortAnnuli.lean': 'b4b04f2a706244dfbbcebc824ef6eac0654adabb78504bc1688e2c8f9e1bdc82',
'TwoKinkLocalAtlas.lean': '37bdaf2b153d0fc45c746749a8bdb5b67742d7eb062757209651dd7f8eaf40fd',
'TwoKinkOutsideAtlas.lean': 'f1e4b1ff85f90214969f4f75a15dce54db86129648093b48c20ff0ecd92c4d46',
'TwoKinkAtlas.lean': '7381fd2163c669bf2000d2f16993cfcc14d2776d8d612d834516e913c7189361'}
assert all(sha(p) == EXPECTED[p.name] for p in SOURCES)
search = [WORK, ROOT / 'research/two_kink_ports', FORMAL, ROOT / 'stable435/differential-geometry']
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
for source, ns in zip(SOURCES, ['Poincare4D.SigmaAdjunction', 'Poincare4D.AdjunctionReindex'] + ['Poincare4D.TwoKinkAtlas'] * 4):
    for n, line in enumerate(source.read_text().splitlines(), 1):
        match = re.match(r'^(?:abbrev|def|theorem)\s+([\w\u0080-\uffff]+)', line)
        if match: names.append({'name': ns + '.' + match[1], 'line': n, 'source': source.name})
assert len(names) == 97
(EVIDENCE / 'public-declarations.json').write_text(json.dumps(names, indent=2) + '\n')
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import TwoKinkAtlas\n' + '\n'.join('#print axioms ' + x['name'] for x in names) + '\n')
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
ok = all(x['exit_code'] == 0 and x['warnings'] == 0 for x in runs) and all(x['diagnostic_bytes'] == 0 for x in runs[:-1]) and count == 97 and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'} and before == after
result = {'verification_passed': ok, 'toolchain': version, 'source_sha256': {p.name: sha(p) for p in SOURCES}, 'runs': runs, 'all_public_queries': count, 'axioms': axioms, 'transitive_source_count': len(seen), 'recorded_hash_count': len(before), 'hashes_unchanged': before == after, 'unresolved_imports': sorted(unresolved), 'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'scope': 'A complete actual H4 topological atlas on the literal single-four-hole-outside plus two-signed-local-piece adjunction. Actual common annular quotient maps cover the full local pieces, and translated and outer outside windows cover every other point. No desired atlas or coverage is assumed. Physical-boundary identification, positive smooth framing, standardness and Casson-handle results are not claimed.'}
(EVIDENCE / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'runs'}, indent=2), flush=True)
raise SystemExit(0 if ok else 1)
