"""Complete source-mirror regression. Only the proposed module differs.

Run after the parent has announced the stable canonical baseline. Every
reverse-import-dependent module, including the aggregate, is freshly compiled.
Unchanged modules outside that closure may use the official canonical objects.
"""
from pathlib import Path
import concurrent.futures, datetime, difflib, hashlib, importlib.util, json, os, re, shutil, subprocess

work = Path(__file__).resolve().parent
root = work.parents[1]
project = root / 'stable435/formal'
tool = root / 'toolchains/lean-4.35.0-darwin_aarch64/bin'
mirror = work / 'source-mirror'
objects = work / 'consumer-objects'
ev = work / 'consumer-evidence'
for p in [mirror, objects]:
    if p.exists():
        shutil.rmtree(p)
    p.mkdir()
ev.mkdir(exist_ok=True)
if (ev / 'verification.json').exists():
    old_record = ev / ('previous-verification-' + datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ') + '.json')
    (ev / 'verification.json').rename(old_record)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
main_path = root / 'research/build435stable/main-verification.json'
main = json.loads(main_path.read_text())
assert main['verification_passed'] and main['module_count'] >= 486
(ev / 'baseline-main-verification.json').write_text(main_path.read_text())
frozen = json.loads((work / 'source-freeze.json').read_text())
assert all(sha(root / p) == h for p, h in frozen['sources'].items())
canonical_sources = {root / p: h for p, h in main['sources'].items()}
assert all(sha(p) == h for p, h in canonical_sources.items())
modules = {}
for p in canonical_sources:
    if p.suffix != '.lean' or not p.is_relative_to(project):
        continue
    rel = p.relative_to(project)
    target = mirror / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(p, target)
    modules['.'.join(rel.with_suffix('').parts)] = target
assert 'Poincare4D.ExplicitPeriodicTube' in modules and 'Poincare4D' in modules
target = modules['Poincare4D.ExplicitPeriodicTube']
target.write_bytes((work / 'ProposedExplicitPeriodicTube.lean').read_bytes())
changed = [m for m, p in modules.items() if p.read_bytes() != (project / p.relative_to(mirror)).read_bytes()]
assert changed == ['Poincare4D.ExplicitPeriodicTube']
(ev / 'mirror-source-hashes.json').write_text(json.dumps({m: sha(p) for m, p in sorted(modules.items())}, indent=2) + '\n')
spec = importlib.util.spec_from_file_location('canonicalverify', root / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)

def imports(p):
    result = []
    for line in parser.without_comments(p.read_text()).splitlines():
        line = line.strip()
        if not line or line in ['module', 'prelude']:
            continue
        match = re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not match:
            break
        result += match[1].split()
    return result

graph = {m: set(imports(p)) for m, p in modules.items()}
affected = {'Poincare4D.ExplicitPeriodicTube'}
while True:
    larger = affected | {m for m, deps in graph.items() if deps & affected}
    if larger == affected:
        break
    affected = larger
(ev / 'reverse-import-closure.json').write_text(json.dumps({
    'canonical_module_count': main['module_count'], 'axiom_check_count': main['axiom_check_count'],
    'mirror_source_count': len(modules), 'affected_count_including_aggregate': len(affected),
    'affected_modules': sorted(affected), 'graph': {m: sorted(d) for m, d in sorted(graph.items())},
}, indent=2) + '\n')
# Lean selects a namespace directory before looking up its individual files.
# Populate a complete ordinary local cache, then remove every affected object;
# a sparse Poincare4D object prefix would hide unaffected canonical imports.
official_cache = project / '.lake/build/lib/lean'
shutil.copytree(official_cache, objects, dirs_exist_ok=True)
for m in affected:
    stem = objects / Path(*m.split('.'))
    for p in stem.parent.glob(stem.name + '.*'):
        if p.is_file():
            p.unlink()
unaffected_cache = sorted(p for p in objects.rglob('*') if p.is_file())
(ev / 'unaffected-cache-hashes.json').write_text(json.dumps({
    str(p.relative_to(root)): {
        'sha256': sha(p),
        'canonical_object': str((official_cache / p.relative_to(objects)).relative_to(root)),
    } for p in unaffected_cache
}, indent=2) + '\n')
packages = sorted(p for p in (project / '.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
search = [mirror, project, root / 'stable435/differential-geometry'] + packages + [tool.parent / 'src/lean', tool.parent / 'src/lean/lake']
seen, unresolved = set(), set()

def visit(p):
    p = p.resolve()
    if p in seen:
        return
    seen.add(p)
    for m in imports(p):
        rel = Path(*m.split('.')).with_suffix('.lean')
        found = next((base / rel for base in search if (base / rel).is_file()), None)
        if found:
            visit(found)
        else:
            unresolved.add(m)

visit(modules['Poincare4D'])
header_count = len(seen)
seen.update(p.resolve() for p in canonical_sources)
seen.update(p.resolve() for p in unaffected_cache)
seen.update((official_cache / p.relative_to(objects)).resolve() for p in unaffected_cache)
for folder in [project, root / 'stable435/differential-geometry'] + packages:
    for name in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (folder / name).is_file():
            seen.add((folder / name).resolve())
seen.update(p.resolve() for p in [Path(__file__), work / 'source-freeze.json', work / 'ProposedExplicitPeriodicTube.lean', root / 'research/build435stable/verify-current.py', root / 'research/build435stable/AxiomAudit.lean'])
def hashes():
    return {str(p.relative_to(root)): sha(p) for p in sorted(seen)}
before = hashes()
(ev / 'source-hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
env = os.environ.copy()
env['PATH'] = str(tool) + ':' + env['PATH']
base = subprocess.check_output([str(tool / 'lake'), 'env', 'printenv', 'LEAN_PATH'], cwd=project, env=env, text=True).strip()
old_env = env.copy()
old_env['LEAN_PATH'] = base
env['LEAN_PATH'] = str(objects) + ':' + base
(ev / 'environment.json').write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'], 'source_search_paths': list(map(str, search))}, indent=2) + '\n')

old_names = re.findall(r'^(?:theorem|def|abbrev) (\w+)', (project / 'Poincare4D/ExplicitPeriodicTube.lean').read_text(), re.M)
new_names = re.findall(r'^(?:theorem|def|abbrev) (\w+)', target.read_text(), re.M)
assert len(old_names) == 25 and len(new_names) == 41 and set(old_names) <= set(new_names)
contracts = 'import Poincare4D.ExplicitPeriodicTube\n\n' + ''.join('#check Poincare4D.ExplicitPeriodicTube.' + n + '\n' for n in old_names)
contract_old = ev / 'OldContracts.lean'
contract_new = ev / 'NewContracts.lean'
contract_old.write_text(contracts)
contract_new.write_text(contracts)

def run(label, command, run_env=env):
    q = subprocess.run(command, cwd=project, env=run_env, capture_output=True, text=True)
    log = q.stdout + q.stderr
    (ev / (label + '.log')).write_text(log)
    return {'stage': label, 'command': command, 'exit_code': q.returncode,
            'diagnostic_bytes': len(log.encode()), 'warnings': log.count('warning:')}

runs = [run('old-api-contracts', [str(tool / 'lean'), '--root=' + str(ev), str(contract_old)], old_env)]
done, remaining, running = set(), set(affected), {}
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    while remaining or running:
        ready = sorted(m for m in remaining if not (graph[m] & affected) - done)
        while ready and len(running) < 3:
            m = ready.pop(0)
            remaining.remove(m)
            out = objects / Path(*m.split('.')).with_suffix('.olean')
            out.parent.mkdir(parents=True, exist_ok=True)
            command = [str(tool / 'lean'), '--root=' + str(mirror), str(modules[m]), '-o', str(out)]
            running[pool.submit(run, m, command)] = m
        assert running, 'cycle or dependency failure'
        completed, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
        for future in completed:
            m = running.pop(future)
            result = future.result()
            runs.append(result)
            print(m, result['exit_code'], result['diagnostic_bytes'], flush=True)
            if result['exit_code'] or result['diagnostic_bytes']:
                raise RuntimeError('consumer failure: ' + m)
            done.add(m)
runs.append(run('new-api-contracts', [str(tool / 'lean'), '--root=' + str(ev), str(contract_new)]))
contracts_equal = (ev / 'old-api-contracts.log').read_bytes() == (ev / 'new-api-contracts.log').read_bytes()
base_audit = (root / 'research/build435stable/AxiomAudit.lean').read_text()
extra = [n for n in new_names if n not in old_names]
audit = ev / 'WholeAudit.lean'
audit.write_text(base_audit + '\n' + ''.join('#print axioms Poincare4D.ExplicitPeriodicTube.' + n + '\n' for n in extra))
expected = re.findall(r'^\s*#print axioms (\S+)\s*$', audit.read_text(), re.M)
runs.append(run('whole-aggregate-axioms', [str(tool / 'lean'), '--root=' + str(ev), str(audit)]))
log = (ev / 'whole-aggregate-axioms.log').read_text()
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axs = sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log) for a in b.split(',') if a.strip()})
forbidden = re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b', parser.without_comments(target.read_text()))
after = hashes()
(ev / 'source-hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
canonical_unchanged = all(sha(p) == h for p, h in canonical_sources.items())
passed = len(done) == len(affected) and all(x['exit_code'] == 0 and x['warnings'] == 0 for x in runs) and contracts_equal and reported == expected and set(axs) <= {'propext', 'Classical.choice', 'Quot.sound'} and not forbidden and not unresolved and before == after and canonical_unchanged
result = {
    'kind': 'author maintenance trial; complete source mirror, all affected objects rebuilt',
    'baseline_module_count': main['module_count'], 'baseline_axiom_queries': main['axiom_check_count'],
    'mirror_source_count': len(modules), 'changed_mirror_modules': changed,
    'fresh_affected_modules_including_aggregate': len(done),
    'legacy_api_contracts': len(old_names), 'legacy_api_types_byte_equal': contracts_equal,
    'all_aggregate_axiom_queries': len(reported), 'new_api_queries': len(extra), 'axioms': axs,
    'actual_import_header_sources': header_count, 'tracked_hashes': len(before),
    'hashes_unchanged': before == after, 'canonical_sources_unchanged': canonical_unchanged,
    'forbidden_tokens': forbidden, 'unresolved_imports': sorted(unresolved),
    'runs': runs, 'pass': passed,
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
}
(ev / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
(ev / 'fresh-object-hashes.json').write_text(json.dumps({str(p.relative_to(root)): sha(p) for p in sorted(objects.rglob('*.olean'))}, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'runs'}, indent=2), flush=True)
raise SystemExit(0 if passed else 1)
