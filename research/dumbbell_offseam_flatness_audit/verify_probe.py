"""Read-only canonical interface probe; does not rebuild the canonical library."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess

work = Path(__file__).resolve().parent
root = work.parents[1]
project = root / 'stable435/formal'
reference = root / 'stable435/differential-geometry'
tool = root / 'toolchains/lean-4.35.0-darwin_aarch64/bin'
ev = work / 'evidence'
ev.mkdir(exist_ok=True)
probe = work / 'InterfaceProbe.lean'
spec = importlib.util.spec_from_file_location('canonicalverify', root / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
packages = sorted(p for p in (project / '.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
search = [work, project, reference] + packages + [tool.parent / 'src/lean', tool.parent / 'src/lean/lake']
seen, unresolved = set(), set()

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
        for mod in match[1].split():
            rel = Path(*mod.split('.')).with_suffix('.lean')
            found = next((base / rel for base in search if (base / rel).is_file()), None)
            if found:
                visit(found)
            else:
                unresolved.add(mod)

visit(probe)
header_count = len(seen)
for folder in [project, reference] + packages:
    for name in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (folder / name).is_file():
            seen.add((folder / name).resolve())
seen.add(Path(__file__).resolve())
seen.add((root / 'research/build435stable/verify-current.py').resolve())

read_names = [
    'CocoreBallNeighborhood', 'CocoreHemisphereChart', 'CutSeamLocalization',
    'DumbbellBoundary', 'DumbbellBoundaryPieces', 'CutDumbbell',
    'ExplicitPeriodicTube', 'ExplicitProtectedTube', 'CompactCoreTube',
    'BoundaryPeriodicTube', 'BoundaryPeriodicFamily', 'BoundaryPeriodicLocal',
    'BoundaryLocalFlowbox', 'BoundaryPeriodicLocalInverse',
    'BoundaryPeriodicOutside', 'BoundaryPeriodicOutsideInverse',
    'BoundaryPeriodicInteriorInjectivity', 'BoundaryPeriodicSeamInjectivity',
    'BoundaryPeriodicPortInverse', 'CutFacePlanarChart',
    'ParentCocore', 'GeneratorCocore', 'CutParent', 'CutParentCross', 'CutParentBall',
    'CutGeneratorPieces', 'CutGeneratorPath', 'CutGeneratorFold', 'CutGeneratorTube',
    'CutTubeBoundary', 'SphereCutTube', 'HalfRoofGeometry', 'HalfRadialShell',
    'HalfOutsideCollar', 'ClosedCrossBoundary', 'PlumbingBoundaryCompatibleAtlas',
    'CompactBoundaryAtlas',
]
read_hashes = {str((project / 'Poincare4D' / (n + '.lean')).relative_to(root)):
               sha(project / 'Poincare4D' / (n + '.lean')) for n in read_names}
(ev / 'read-source-hashes.json').write_text(json.dumps(read_hashes, indent=2) + '\n')
seen.update((root / p).resolve() for p in read_hashes)
def hashes():
    return {str(p.relative_to(root)): sha(p) for p in sorted(seen)}
before = hashes()
(ev / 'source-hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
env = os.environ.copy()
env['PATH'] = str(tool) + ':' + env['PATH']
base = subprocess.check_output([str(tool / 'lake'), 'env', 'printenv', 'LEAN_PATH'], cwd=project, env=env, text=True).strip()
env['LEAN_PATH'] = base
(ev / 'environment.json').write_text(json.dumps({'LEAN_PATH': base, 'source_search_paths': list(map(str, search))}, indent=2) + '\n')
cmd = [str(tool / 'lean'), '--root=' + str(work), str(probe)]
q = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True)
log = q.stdout + q.stderr
(ev / 'probe.log').write_text(log)
queries = re.findall(r'^#print axioms (\S+)$', probe.read_text(), re.M)
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axs = sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log) for a in b.split(',') if a.strip()})
after = hashes()
(ev / 'source-hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
passed = q.returncode == 0 and 'warning:' not in log and reported == queries and len(queries) == 21 and set(axs) <= {'propext', 'Classical.choice', 'Quot.sound'} and before == after and not unresolved
result = {
    'kind': 'read-only interface probe, not a new geometric theorem or full canonical rebuild',
    'official_toolchain': subprocess.check_output([str(tool / 'lean'), '--version'], text=True).strip(),
    'command': cmd, 'exit_code': q.returncode, 'warnings': log.count('warning:'),
    'axiom_queries': len(reported), 'axioms': axs,
    'actual_import_header_sources': header_count, 'tracked_hashes': len(before),
    'read_source_count': len(read_hashes), 'hashes_unchanged': before == after,
    'unresolved_imports': sorted(unresolved), 'pass': passed,
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
}
(ev / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2), flush=True)
if q.returncode:
    print(log, flush=True)
raise SystemExit(0 if passed else 1)
