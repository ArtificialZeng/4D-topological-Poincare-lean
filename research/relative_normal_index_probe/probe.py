from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, time

work = Path(__file__).resolve().parent
root = work.parents[1]
project = root / 'stable435/formal'
tool = root / 'toolchains/lean-4.35.0-darwin_aarch64/bin'
ref = root / 'stable435/differential-geometry'
evidence = work / 'evidence'
evidence.mkdir(exist_ok=True)
spec = importlib.util.spec_from_file_location('parser', root / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
search = [work, project, ref, project / '.lake/packages/mathlib'] + sorted(
    p for p in (project / '.lake/packages').iterdir() if p.is_dir() and p.name != 'mathlib') + [
    tool.parent / 'src/lean', tool.parent / 'src/lean/lake']
seen, unresolved, post = set(), set(), []

def visit(p):
    p = p.resolve()
    if p in seen:
        return
    seen.add(p)
    for line in parser.without_comments(p.read_text()).splitlines():
        line = line.strip()
        if not line or line in ['module', 'prelude']:
            continue
        match = re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not match:
            break
        for module in match[1].split():
            rel = Path(*module.split('.')).with_suffix('.lean')
            found = next((base / rel for base in search if (base / rel).is_file()), None)
            if found:
                visit(found)
            else:
                unresolved.add(module)
    post.append(p)

visit(work / 'Probe.lean')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
configs = [p for p in [project / 'lean-toolchain', project / 'lakefile.toml', project / 'lake-manifest.json',
    ref / 'lean-toolchain', ref / 'lakefile.toml', ref / 'lake-manifest.json',
    root / 'research/build435stable/verify-current.py', work / 'probe.py'] if p.is_file()]
hashes = lambda: {str(p.relative_to(root)): sha(p) for p in sorted(set(seen) | set(configs))}
before = hashes()
(evidence / 'hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
ref_sources = [p for p in post if p.is_relative_to(ref)]
missing = [str(p.relative_to(ref)) for p in ref_sources if not (
    ref / '.lake/build/lib/lean' / p.relative_to(ref).with_suffix('.olean')).is_file()]
(evidence / 'closure.json').write_text(json.dumps({'source_count': len(seen),
    'reference_source_count': len(ref_sources), 'reference_missing_oleans_before': missing,
    'unresolved_imports': sorted(unresolved)}, indent=2) + '\n')
env = os.environ.copy()
env['PATH'] = str(tool) + ':' + env['PATH']
runs = []
commands = [('build', [str(tool / 'lake'), 'build',
    '+DifferentialGeometry.Topology.LocalDegree.FiniteHomotopy',
    '+DifferentialGeometry.Topology.LocalDegree.Determinant']),
    ('probe', [str(tool / 'lake'), 'env', 'lean', str(work / 'Probe.lean')])]
for stage, command in commands:
    start = time.monotonic()
    print('starting ' + stage, flush=True)
    with (evidence / (stage + '.log')).open('w') as log:
        result = subprocess.run(command, cwd=project, env=env, stdout=log, stderr=subprocess.STDOUT)
    runs.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
        'seconds': round(time.monotonic() - start, 3)})
    print(stage + ' ' + str(result.returncode), flush=True)
    if result.returncode:
        break
after = hashes()
(evidence / 'hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
log = (evidence / 'probe.log').read_text() if (evidence / 'probe.log').exists() else ''
axioms = sorted({a.strip() for block in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log)
    for a in block.split(',') if a.strip()})
query_count = len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)", log, re.M))
passed = len(runs) == 2 and all(r['exit_code'] == 0 for r in runs) and query_count == 3 and (
    set(axioms) <= {'Classical.choice', 'Quot.sound', 'propext'}) and before == after and not unresolved
record = {'scope': 'Read-only reference build and interface/axiom probe; no new theorem or relative-framing assertion.',
    'toolchain': subprocess.check_output([str(tool / 'lean'), '--version'], env=env, text=True).strip(),
    'runs': runs, 'sources': {str(p.relative_to(root)): sha(p) for p in [work / 'Probe.lean']},
    'source_hash_count': len(seen), 'tracked_hash_count': len(before), 'hashes_unchanged': before == after,
    'unresolved_imports': sorted(unresolved), 'axiom_queries': query_count, 'axioms': axioms,
    'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
(evidence / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record, indent=2), flush=True)
raise SystemExit(0 if passed else 1)
