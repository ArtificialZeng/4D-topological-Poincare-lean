"""Independent cell_stretching gate of actual cut-parent collar absorption."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, shutil

work = Path(__file__).resolve().parent
root = work.parents[1]
author = root / 'research/cut_parent_cross'
project = root / 'stable435/formal'
tool = root / 'toolchains/lean-4.35.0-darwin_aarch64/bin'
ev = work / 'evidence'
obj = work / 'objects'
ev.mkdir(exist_ok=True)
obj.mkdir(exist_ok=True)
names = ['ExtendedCrossArms', 'NormalizedCutCross', 'CutParentCross']
sources = [author / (n + '.lean') for n in names]
spec = importlib.util.spec_from_file_location('canonicalverify', root / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
manifest = json.loads((author / 'source-freeze.json').read_text())
freeze = manifest['sources']
assert manifest['canonical_baseline']==433 and not manifest['dependency_sources']
assert all(sha(root/p)==h for p,h in manifest['reference_dependency'].items())
author_gate=json.loads((author/'evidence/verification.json').read_text())
assert author_gate['pass'] and author_gate['sources']==freeze and author_gate['all_public_queries']==51
assert set(freeze) == {str(p.relative_to(root)) for p in sources}
assert all(sha(root / p) == h for p, h in freeze.items())

dependency_dirs = []
dependency_sources = []
search = [author] + dependency_dirs + [project, root / 'stable435/differential-geometry']
search += sorted(p for p in (project / '.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
search += [tool.parent / 'src/lean', tool.parent / 'src/lean/lake']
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
for p in sources:
    visit(p)
header_dependency_count = len(seen)
for folder in [project, root / 'stable435/differential-geometry'] + sorted(p for p in (project / '.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')):
    for config in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (folder / config).is_file():
            seen.add((folder / config).resolve())
for provenance in []:
    seen.add((root / 'stable435/differential-geometry/DifferentialGeometry/Topology/FundamentalGroup' / (provenance + '.lean')).resolve())
def hashes():
    return {str(p.relative_to(root)): sha(p) for p in sorted(seen)}
for record in [author / 'source-freeze.json', author / 'verify.py', work/'semantic-read-hashes.json', work/'import-only-comparison.json', author/'evidence/verification.json', Path(__file__).resolve(), root / 'research/build435stable/verify-current.py']:
    seen.add(record.resolve())
before = hashes()
(ev / 'source-hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
decls, by_file = [], {}
for p in sources:
    ns, local = '', []
    for line in parser.without_comments(p.read_text()).splitlines():
        line=line.strip()
        if m := re.match(r'namespace (\S+)', line):
            ns = m[1]
        if m := re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)', line):
            local.append(ns + '.' + m[1])
    decls += local
    by_file[p.name] = local
assert len(set(decls)) == len(decls) == 51
author_declarations=json.loads((author/'evidence/declarations.json').read_text())
assert by_file==author_declarations
assert all(sha(root/p)==h for p,h in json.loads((work/'semantic-read-hashes.json').read_text()).items())
(ev / 'declarations.json').write_text(json.dumps(by_file, indent=2) + '\n')
audit = ev / 'AxiomAudit.lean'
audit.write_text('import CutParentCross\n\n' + ''.join('#print axioms ' + n + '\n' for n in decls))
env = os.environ.copy()
env['PATH'] = str(tool) + ':' + env['PATH']
base = subprocess.check_output([str(tool / 'lake'), 'env', 'printenv', 'LEAN_PATH'], cwd=project, env=env, text=True).strip()
dependency_objects = []
env['LEAN_PATH'] = ':'.join([str(obj)] + list(map(str, dependency_objects)) + [base])
(ev / 'environment.json').write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'], 'source_search_paths': list(map(str, search))}, indent=2) + '\n')
runs = []
reference = root / 'stable435/differential-geometry/DifferentialGeometry/Topology/Attachment/AdjunctionHomeomorph.lean'
for p in [reference] + dependency_sources + sources + [audit]:
    stage = p.stem if p != audit else 'all-public-axioms'
    cmd = [str(tool / 'lean'), '--root=' + str(root / 'stable435/differential-geometry' if p == reference else p.parent), str(p)]
    if p == reference:
        cmd += ['-o', str(root / 'stable435/differential-geometry/.lake/build/lib/lean/DifferentialGeometry/Topology/Attachment/AdjunctionHomeomorph.olean')]
    elif p in sources or p in dependency_sources:
        cmd += ['-o', str(obj / (p.stem + '.olean'))]
    q = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True)
    log = q.stdout + q.stderr
    (ev / (stage + '.log')).write_text(log)
    if p == reference and q.returncode == 0:
        fresh_ref=root/'stable435/differential-geometry/.lake/build/lib/lean/DifferentialGeometry/Topology/Attachment/AdjunctionHomeomorph.olean'
        shutil.copyfile(fresh_ref,work/'prerequisites/DifferentialGeometry/Topology/Attachment/AdjunctionHomeomorph.olean')
        reference_object_hash=sha(fresh_ref)
    runs.append({'stage': stage, 'command': cmd, 'exit_code': q.returncode, 'diagnostic_bytes': len(log.encode()), 'warnings': log.count('warning:')})
    print(stage, q.returncode, flush=True)
    if q.returncode:
        print(log)
        break
log = (ev / 'all-public-axioms.log').read_text() if (ev / 'all-public-axioms.log').is_file() else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axs = sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log) for a in b.split(',') if a.strip()})
forbidden = [{'source': str(p.relative_to(root)), 'token': a} for p in sources for a in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b', parser.without_comments(p.read_text()))]
after = hashes()
(ev / 'source-hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
freeze_matches = all(sha(root / p) == h for p, h in freeze.items())
reference_object_matches=sha(root/'stable435/differential-geometry/.lake/build/lib/lean/DifferentialGeometry/Topology/Attachment/AdjunctionHomeomorph.olean')==reference_object_hash==sha(work/'prerequisites/DifferentialGeometry/Topology/Attachment/AdjunctionHomeomorph.olean')
passed = len(runs) == len(names) + len(dependency_sources) + 2 and all(x['exit_code'] == 0 and x['warnings'] == 0 for x in runs) and all(x['diagnostic_bytes'] == 0 for x in runs[:-1]) and reported == decls and set(axs) <= {'propext', 'Classical.choice', 'Quot.sound'} and not forbidden and not unresolved and before == after and freeze_matches and reference_object_matches
result = {'reviewer': 'cell_stretching independent complete-source review of supported actual cut-parent cross', 'official_toolchain': subprocess.check_output([str(tool / 'lean'), '--version'], text=True).strip(), 'sources': freeze, 'source_count': len(names), 'fresh_raw_dependency_count': len(dependency_sources), 'fresh_original_reference_count': 1, 'fresh_reference_object_hash': reference_object_hash, 'fresh_reference_object_matches': reference_object_matches, 'all_public_queries': len(reported), 'public_counts_by_file': {k: len(v) for k, v in by_file.items()}, 'axioms': axs, 'forbidden_tokens': forbidden, 'unresolved_imports': sorted(unresolved), 'transitive_source_hash_count': len(before), 'actual_import_header_sources': header_dependency_count, 'hashes_unchanged': before == after, 'freeze_matches': freeze_matches, 'runs': runs, 'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
(ev / 'fresh-object-hashes.json').write_text(json.dumps({str(p.relative_to(root)): sha(p) for p in list(obj.glob('*.olean'))+list((work/'prerequisites').rglob('*.olean'))},indent=2)+'\n')
(ev / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k not in ['runs', 'sources']}, indent=2))
raise SystemExit(0 if passed else 1)
