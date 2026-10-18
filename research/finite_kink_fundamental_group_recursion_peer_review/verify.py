"""supported_avoidance independent review of finite-kink fundamental-group recursion."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess

work = Path(__file__).resolve().parent
root = work.parents[1]
author = root / 'research/finite_kink_fundamental_group_recursion'
project = root / 'stable435/formal'
tool = root / 'toolchains/lean-4.35.0-darwin_aarch64/bin'
ev = work / 'evidence'
obj = work / 'objects'
ev.mkdir(exist_ok=True)
obj.mkdir(exist_ok=True)
names = ['FinitePinchedRecursion', 'FinitePinchedGenerators', 'FinitePositiveGenerators']
sources = [author / (n + '.lean') for n in names]
spec = importlib.util.spec_from_file_location('canonicalverify', root / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
freeze = json.loads((author / 'source-freeze.json').read_text())['sources']
assert set(freeze) == {str(p.relative_to(root)) for p in sources}
assert all(sha(root / p) == h for p, h in freeze.items())
author_result=json.loads((author/'evidence/verification.json').read_text())
assert author_result['pass'] and author_result['source_count']==3 and author_result['all_public_queries']==66

dependency_dirs = [root / 'research/finite_kink_fundamental_group',root / 'research/finite_kink_tube_generators']
dependency_records = []
dependency_objects = []
for stem,count,queries in [('finite_kink_fundamental_group',4,108),('finite_kink_tube_generators',4,42)]:
    peer=root/'research'/(stem+'_peer_review');rp=peer/'evidence/verification.json'
    d=json.loads(rp.read_text())
    assert d['pass'] and d['source_count']==count and d['all_public_queries']==queries
    assert all(sha(root/f)==h for f,h in d['sources'].items())
    assert all((peer/'objects'/(Path(f).stem+'.olean')).is_file() for f in d['sources'])
    dependency_records.append((peer,rp,d))
    dependency_objects.append(peer/'objects')

search = [author] + dependency_dirs + [project, root / 'stable435/differential-geometry']
search += sorted(p for p in (project / '.lake/packages').iterdir() if p.is_dir())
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
for peer,rp,d in dependency_records:
    seen.add(rp)
    for name in d['sources']:
        seen.add((peer/'objects'/(Path(name).stem+'.olean')).resolve())

for folder in [project, root / 'stable435/differential-geometry'] + sorted(p for p in (project / '.lake/packages').iterdir() if p.is_dir()):
    for config in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (folder / config).is_file():
            seen.add((folder / config).resolve())
for provenance in []:
    seen.add((root / 'stable435/differential-geometry/DifferentialGeometry/Topology/FundamentalGroup' / (provenance + '.lean')).resolve())
def hashes():
    return {str(p.relative_to(root)): sha(p) for p in sorted(seen)}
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
assert len(decls) == 66
assert len(set(decls)) == 66
(ev / 'declarations.json').write_text(json.dumps(by_file, indent=2) + '\n')
audit = ev / 'AxiomAudit.lean'
audit.write_text('import FinitePositiveGenerators\n\n' + ''.join('#print axioms ' + n + '\n' for n in decls))
env = os.environ.copy()
env['PATH'] = str(tool) + ':' + env['PATH']
base = subprocess.check_output([str(tool / 'lake'), 'env', 'printenv', 'LEAN_PATH'], cwd=project, env=env, text=True).strip()
env['LEAN_PATH'] = ':'.join([str(obj)] + list(map(str, dependency_objects)) + [base])
(ev / 'environment.json').write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'], 'source_search_paths': list(map(str, search))}, indent=2) + '\n')
runs = []
for p in sources + [audit]:
    stage = p.stem if p != audit else 'all-public-axioms'
    cmd = [str(tool / 'lean'), '--root=' + str(p.parent), str(p)]
    if p in sources:
        cmd += ['-o', str(obj / (p.stem + '.olean'))]
    q = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True)
    log = q.stdout + q.stderr
    (ev / (stage + '.log')).write_text(log)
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
passed = len(runs) == 4 and all(x['exit_code'] == 0 and x['warnings'] == 0 for x in runs) and all(x['diagnostic_bytes'] == 0 for x in runs[:-1]) and reported == decls and set(axs) <= {'propext', 'Classical.choice', 'Quot.sound'} and not forbidden and not unresolved and before == after and freeze_matches
result = {'reviewer': 'supported_avoidance independent whole-source semantic/kernel review; no source authorship or source edits', 'official_toolchain': subprocess.check_output([str(tool / 'lean'), '--version'], text=True).strip(), 'sources': freeze, 'independent_dependency_evidence': [str(rp.relative_to(root)) for _,rp,_ in dependency_records], 'independent_dependency_sources': {name:h for _,_,d in dependency_records for name,h in d['sources'].items()}, 'independent_dependency_objects': {str((peer/'objects'/(Path(name).stem+'.olean')).relative_to(root)): before[str((peer/'objects'/(Path(name).stem+'.olean')).relative_to(root))] for peer,_,d in dependency_records for name in d['sources']}, 'source_count': 3, 'all_public_queries': len(reported), 'public_counts_by_file': {k: len(v) for k, v in by_file.items()}, 'axioms': axs, 'forbidden_tokens': forbidden, 'unresolved_imports': sorted(unresolved), 'transitive_source_hash_count': len(before), 'actual_import_header_sources': header_dependency_count, 'hashes_unchanged': before == after, 'freeze_matches': freeze_matches, 'runs': runs, 'pass': passed, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
(ev / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k not in ['runs', 'sources']}, indent=2))
raise SystemExit(0 if passed else 1)
