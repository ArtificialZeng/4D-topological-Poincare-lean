from pathlib import Path
import hashlib, json, os, re, subprocess, time

OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[1]
STUDY = ROOT / 'research/cw_weak_contractibility'
FORMAL = ROOT / 'stable435/formal'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin'
ORIGINAL = ROOT / 'research/frenzymath_audit/PoincareConjecture'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
freeze = json.loads((STUDY / 'source-freeze.json').read_text())
order = json.loads((STUDY / 'module-order.json').read_text())
sources = [(m, STUDY / 'port' / (m.replace('.', '/') + '.lean'), STUDY / 'port') for m in order]
sources += [(m, STUDY / (m + '.lean'), STUDY) for m in ['CWLimitPasting', 'CWNullHomotopy', 'CWPunctureMaps']]
assert sha(STUDY / 'source-freeze.json') == 'fc51b173453e8d6837349fb5f6177d77be703bd24113265a697ef5a1c68e61e3'
assert all(sha(STUDY / rel) == h for rel, h in freeze['sha256'].items())
prior = ROOT / 'research/general_hurewicz_puncture'
prior_freeze = json.loads((prior / 'source-freeze.json').read_text())
assert all(sha(prior / rel) == h for rel, h in prior_freeze['sha256'].items())

def decomment(s):
    # These files contain no nested block comments; strip documentation before declarations.
    return re.sub(r'/\-.*?\-/', lambda m: '\n' * m.group().count('\n'), s, flags=re.S)

entries = []
for module, p, _ in sources:
    namespace = []
    for n, line in enumerate(decomment(p.read_text()).splitlines(), 1):
        ns = re.match(r'^namespace\s+(\S+)', line)
        if ns: namespace.append(ns[1])
        end = re.match(r'^end(?:\s+(\S+))?\s*$', line)
        if end and end[1] and namespace: namespace.pop()
        m = re.match(r'^(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|lemma|instance)\s+([\w\u0080-\uffff]+)', line)
        if m: entries.append({'name': '.'.join(namespace + [m[1]]), 'source': str(p.relative_to(ROOT)), 'line': n})
assert len(entries) == 18, entries
(OUT / 'public-declarations.json').write_text(json.dumps(entries, indent=2) + '\n')
author_entries = json.loads((STUDY / 'evidence/public-declarations.json').read_text())
assert {x['name'] for x in entries} == {x['name'] for x in author_entries}

def header(s, line):
    tail = '\n'.join(s.splitlines()[line-1:]); depth = 0
    for i, c in enumerate(tail):
        if depth == 0 and tail[i:i+2] == ':=': return tail[:i].rstrip()
        if depth == 0 and re.match(r'where\b', tail[i:]): return tail[:i].rstrip()
        if c in '({[': depth += 1
        if c in ')}]': depth -= 1
    raise ValueError(tail[:100])

initial = json.loads((STUDY / 'initial-manifest.json').read_text())
comparisons = []; provenance = []
for module, p, source_root in sources[:6]:
    old = ORIGINAL / p.relative_to(source_root)
    provenance.append({'source': str(old.relative_to(ROOT)), 'sha256': sha(old), 'matches_snapshot_manifest': sha(old) == initial['modules'][module]['original_sha256']})
    for e in [x for x in entries if x['source'] == str(p.relative_to(ROOT))]:
        name = e['name'].split('.')[-1]
        m = re.search(r'^(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|lemma|instance)\s+'+re.escape(name)+r'\b', old.read_text(), re.M)
        assert m, name
        old_line = old.read_text()[:m.start()].count('\n') + 1
        a, b = header(p.read_text(), e['line']), header(old.read_text(), old_line)
        comparisons.append({'name': e['name'], 'identical_contract_ignoring_whitespace': re.sub(r'\s+', '', a) == re.sub(r'\s+', '', b), 'ported_header': a, 'original_header': b})
assert len(comparisons) == 14 and all(x['identical_contract_ignoring_whitespace'] for x in comparisons)
assert all(x['matches_snapshot_manifest'] for x in provenance)
(OUT / 'migration-contract-comparison.json').write_text(json.dumps(comparisons, indent=2) + '\n')
(OUT / 'original-provenance-checks.json').write_text(json.dumps(provenance, indent=2) + '\n')

mathlib = FORMAL / '.lake/packages/mathlib/Mathlib'
inputs = [p for _, p, _ in sources] + [prior / rel for rel in prior_freeze['sha256']]
inputs += [STUDY / 'source-freeze.json', prior / 'source-freeze.json']
inputs += [FORMAL / 'Poincare4D/GeneralPunctureHomotopy.lean', FORMAL / 'Poincare4D/BasicTopology.lean', FORMAL / 'lean-toolchain', FORMAL / 'lake-manifest.json']
inputs += [mathlib / 'Topology/CWComplex/Classical/Basic.lean', mathlib / 'Topology/CWComplex/Classical/Subcomplex.lean', mathlib / 'Topology/CompactOpen.lean']
inputs += [ORIGINAL / p.relative_to(root) for _, p, root in sources[:6]]
before = {str(p.relative_to(ROOT)): sha(p) for p in inputs}
(OUT / 'hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
env = os.environ.copy(); env['PATH'] = str(TOOL) + ':' + env['PATH']
base = subprocess.check_output([str(TOOL / 'lake'), 'env', 'printenv', 'LEAN_PATH'], cwd=FORMAL, env=env, text=True).strip()
compiled = OUT / 'compiled'; compiled.mkdir(exist_ok=True)
# Lean resolves an import prefix at directory granularity. Complete the fresh
# PoincareLib overlay with unchanged, previously audited dependency objects.
dependency_objects = []
for rel in prior_freeze['sha256']:
    if not rel.startswith('port/'):
        continue
    source_obj = (prior / rel).with_suffix('.olean')
    assert source_obj.is_file(), source_obj
    target_obj = compiled / Path(rel).relative_to('port').with_suffix('.olean')
    target_obj.parent.mkdir(parents=True, exist_ok=True)
    if not target_obj.exists(): target_obj.symlink_to(source_obj)
    dependency_objects.append({'module_object': str(target_obj.relative_to(ROOT)), 'target': str(source_obj.relative_to(ROOT)), 'sha256': sha(source_obj)})
(OUT / 'import-overlay-objects.json').write_text(json.dumps(dependency_objects, indent=2) + '\n')
env['LEAN_PATH'] = ':'.join(map(str, [compiled, STUDY, STUDY / 'port'])) + ':' + base
(OUT / 'environment.json').write_text(json.dumps({'cwd': str(FORMAL), 'compiler': str(TOOL / 'lean'), 'LEAN_PATH': env['LEAN_PATH'], 'version': subprocess.check_output([str(TOOL / 'lean'), '--version'], text=True).strip()}, indent=2) + '\n')
(OUT / 'kernel').mkdir(exist_ok=True)
runs = []
for module, source, source_root in sources:
    target = compiled / (module.replace('.', '/') + '.olean'); target.parent.mkdir(parents=True, exist_ok=True)
    cmd = [str(TOOL / 'lean'), '--root='+str(source_root), str(source), '-o', str(target)]
    t = time.monotonic(); p = subprocess.run(cmd, cwd=FORMAL, env=env, text=True, capture_output=True)
    log = p.stdout + p.stderr
    (OUT / 'kernel' / (module + '.log')).write_text(log)
    runs.append({'module': module, 'command': cmd, 'exit_code': p.returncode, 'warnings': log.count('warning:'), 'seconds': round(time.monotonic()-t, 3), 'output_object': str(target.relative_to(ROOT))})
    print(module, p.returncode, flush=True)
    if p.returncode: raise RuntimeError(log)
audit = OUT / 'AllPublicAudit.lean'
audit.write_text('\n'.join('import ' + m for m, _, _ in sources) + '\n\n' + '\n'.join('#print axioms '+x['name'] for x in entries) + '\n')
cmd = [str(TOOL / 'lean'), '--root='+str(OUT), str(audit)]
t = time.monotonic(); p = subprocess.run(cmd, cwd=FORMAL, env=env, text=True, capture_output=True); log = p.stdout+p.stderr
(OUT / 'all-public-axioms.log').write_text(log)
runs.append({'module': 'all-public-axioms', 'command': cmd, 'exit_code': p.returncode, 'warnings': log.count('warning:'), 'seconds': round(time.monotonic()-t, 3)})
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log) for a in group.split(',') if a.strip()})
count = len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)", log, re.M))
after = {str(p.relative_to(ROOT)): sha(p) for p in inputs}
(OUT / 'hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
ok = all(x['exit_code'] == 0 and x['warnings'] == 0 for x in runs) and count == 18 and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'} and before == after
result = {'verification_passed': ok, 'independent_source_checks': 9, 'fresh_objects_overlay': str(compiled.relative_to(ROOT)), 'all_public_queries': count, 'axioms': axioms, 'inherited_public_contracts_identical': len(comparisons), 'original_snapshot': freeze['snapshot'], 'new_source_freeze_sha256': sha(STUDY / 'source-freeze.json'), 'combined_frozen_source_hash': freeze['combined_source_hash'], 'hashes_unchanged': before == after, 'tracked_hashes': len(before), 'runs': runs, 'scope': 'All maps from any actual Hausdorff CW domain to an exact benchmark puncture are null-homotopic; no CW type or domination of the puncture, nor its contractibility, is proved here.'}
(OUT / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'runs'}, indent=2), flush=True)
raise SystemExit(0 if ok else 1)
