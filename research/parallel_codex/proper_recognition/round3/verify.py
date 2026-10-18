"""Round-three fresh author verification for actual capped proper end equivalences.
All generated files are inside this directory. Reference/package/canonical
objects are reused read-only; this is not a fresh rebuild of those libraries.
"""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, shutil, subprocess, sys
sys.dont_write_bytecode = True

work = Path(__file__).resolve().parent
root = work.parents[3]
project = root / 'stable435/formal'
reference = root / 'stable435/differential-geometry'
tool = root / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
ev = work / 'evidence'
obj = work / 'objects'
ev.mkdir(exist_ok=True)
if obj.exists():
    shutil.rmtree(obj)
obj.mkdir()
sources = [work.parent/'ProperCoreExtension.lean', work.parent/'CoreBoundaryMaps.lean', work.parent.parent/'core_collar_absorption/CoreCollarAbsorption.lean', work.parent.parent/'core_relative_homotopy/MappingCylinderRelative.lean', work.parent.parent/'core_relative_homotopy/ActualCoreRelative.lean'] + [work.parent/'round2'/n for n in ['TailInversion.lean','CrossSpaceMaps.lean','CrossCompositions.lean','EuclideanHomotopyExtension.lean','ProperEquivalence.lean','ActualProperEquivalence.lean']] + [work/n for n in ['StandardCappedCylinder.lean','StandardCapEnds.lean','CappedMaps.lean','ActualCapControl.lean','ProperHomotopyControl.lean','CappedEndTransfer.lean','ActualProperCobordism.lean']]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
spec = importlib.util.spec_from_file_location('canonical_parser', root / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)

# Copy only the verified branch's package/reference/canonical/toolchain paths.
# Its research objects are deliberately omitted.
oldenv = root / 'research/recognition_reduction/evidence/environment.json'
base = [p for p in json.loads(oldenv.read_text())['LEAN_PATH'].split(':') if '/research/' not in p]
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(obj)] + base)
packages = sorted(p for p in (project / '.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
search = [work, work.parent/'round2', work.parent, work.parent.parent/'core_collar_absorption', work.parent.parent/'core_relative_homotopy', project, reference] + packages + [tool.parent.parent / 'src/lean', tool.parent.parent / 'src/lean/lake']
seen, unresolved, modules = set(), set(), {}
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
        for name in match[1].split():
            rel = Path(*name.split('.')).with_suffix('.lean')
            found = next((p / rel for p in search if (p / rel).is_file()), None)
            if found is None:
                unresolved.add(name)
            else:
                modules[name] = found.resolve()
                visit(found)
for p in sources:
    visit(p)
header_count = len(seen)
for folder in [project, reference] + packages:
    for name in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (folder / name).is_file():
            seen.add((folder / name).resolve())
seen.update([oldenv.resolve(), (root / 'research/build435stable/verify-current.py').resolve(), Path(__file__).resolve()])

# Record the exact old object selected for every module in the import closure.
# This records cache reuse, not an independent proof of source/object agreement.
cache, missing_objects = {}, []
for name, source in sorted(modules.items()):
    if source in [p.resolve() for p in sources]:
        continue
    rel = Path(*name.split('.')).with_suffix('.olean')
    selected = next((Path(d) / rel for d in base if (Path(d) / rel).is_file()), None)
    if selected is None:
        missing_objects.append(name)
    else:
        cache[name] = {'path':str(selected.relative_to(root)), 'sha256':sha(selected),
                       'source':str(source.relative_to(root)), 'source_sha256':sha(source)}
(ev / 'old-cache-reuse.json').write_text(json.dumps(cache,indent=2)+'\n')
(ev / 'environment.json').write_text(json.dumps({'tool':str(tool),'LEAN_PATH':env['LEAN_PATH'],
    'inherited_environment':str(oldenv.relative_to(root)), 'research_objects_reused':False,
    'source_search_paths':list(map(str,search))},indent=2)+'\n')

before = {str(p.relative_to(root)):sha(p) for p in sorted(seen)}
(ev / 'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
new_freeze = {str(p.relative_to(root)):sha(p) for p in sources}
frozen_round1 = json.loads((work/'frozen-earlier-artifacts.json').read_text())
assert all(sha(work.parent/name)==digest for name,digest in frozen_round1.items())
(work / 'source-freeze.json').write_text(json.dumps(new_freeze,indent=2)+'\n')
public = []
by_file = {}
for p in sources:
    ns = ''
    decls = []
    for line in parser.without_comments(p.read_text()).splitlines():
        line = line.strip()
        if m := re.match(r'namespace (\S+)',line):
            ns = m[1]
        if m := re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)',line):
            decls.append(ns+'.'+m[1])
    by_file[p.name] = decls
    public += decls
assert len(public) == len(set(public)) == 118
(ev / 'declarations.json').write_text(json.dumps(by_file,indent=2)+'\n')
audit = work / 'AxiomAudit.lean'
audit.write_text('import ActualProperCobordism\n\n'+''.join('#print axioms '+name+'\n' for name in public))
runs=[]
for p in sources+[audit]:
    cmd=[str(tool),'--root='+str(p.parent),str(p)]
    if p != audit:
        cmd += ['-o',str(obj/(p.stem+'.olean'))]
    r=subprocess.run(cmd,cwd=work,env=env,capture_output=True,text=True)
    log=r.stdout+r.stderr
    (ev/(p.stem+'.log')).write_text(log)
    runs.append({'source':p.name,'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:')})
    print(p.name,'exit_code='+str(r.returncode),flush=True)
    if r.returncode:
        print(log)
        break
log=(ev/'AxiomAudit.log').read_text() if (ev/'AxiomAudit.log').is_file() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in b.split(',') if a.strip()})
forbidden=[{'file':p.name,'token':token} for p in sources for token in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',parser.without_comments(p.read_text()))]
after={str(p.relative_to(root)):sha(p) for p in sorted(seen)}
(ev/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
cache_after=all(sha(root/entry['path'])==entry['sha256'] for entry in cache.values())
passed=(len(runs)==len(sources)+1 and all(r['exit_code']==0 and r['warnings']==0 for r in runs)
    and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and reported==public
    and set(axioms)<={'propext','Classical.choice','Quot.sound'}
    and not forbidden and not unresolved and not missing_objects and before==after and cache_after
    and all(sha(root/name)==digest for name,digest in new_freeze.items())
    and all(sha(work.parent/name)==digest for name,digest in frozen_round1.items()))
result={'status':'PASS' if passed else 'FAIL','scope':'Fresh eighteen-source integration: literal actual capped W has both proper end equivalences; all four inverse homotopies are proper on full time cylinders. No smoothing or product theorem. full_original_theorem_proved=false; submitted=false. No research object cache reuse.',
    'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'lean_version':subprocess.check_output([str(tool),'--version'],text=True).strip(),
    'public_declarations':len(public),'round3_public_declarations':56,'full_original_theorem_proved':False,'submitted':False,'frozen_earlier_artifacts_unchanged':all(sha(work.parent/name)==digest for name,digest in frozen_round1.items()),'axioms':axioms,'runs':runs,'header_source_count':header_count,
    'source_and_config_count':len(seen),'reused_old_objects':len(cache),'old_cache_unchanged':cache_after,
    'unresolved_imports':sorted(unresolved),'missing_old_objects':missing_objects,'forbidden_tokens':forbidden,
    'source_hashes_unchanged':before==after,'source_freeze':new_freeze}
(ev/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','public_declarations','axioms','header_source_count','reused_old_objects']},indent=2))
raise SystemExit(0 if passed else 1)
