"""Fresh integration of actual exit, position, clearing and weak-move sources.

Reuses recorded prerequisite caches; does not rebuild their object closure.
"""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, time

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
PROJECT = ROOT / 'stable435/formal'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
EV = WORK / 'actual-clearing-bundle-evidence'
OBJ = EV / 'objects'
ENV = WORK / 'environment.json'
READY = WORK / 'actual-clearing-bundle-freeze-input.json'
COUNTS = {'UpperArcExitParameter': 4, 'LocalBoundaryLift': 2, 'BandExitTangent': 3,
          'EuclideanDiskStartData': 3, 'ActualBandExit': 1, 'SingleDiskClearing': 1,
          'HalfDiskActualPosition': 1, 'HalfDiskActualClearing': 1,
          'HalfDiskWeakWhitneyMove': 1}
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert READY.is_file(), 'Await final source freezes.'
ready = json.loads(READY.read_text())
assert ready['final_author_freezes_confirmed']
EV.mkdir(exist_ok=True)
OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()), 'Preserve completed evidence.'
spec = importlib.util.spec_from_file_location('comments', ROOT/'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
clean = parser.without_comments

def imports(p):
    names = []
    for line in clean(p.read_text()).splitlines():
        line = line.strip()
        if not line or line in ['module', 'prelude']:
            continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m:
            break
        names.extend(m[1].split())
    return names

modules = {n: WORK/(n+'.lean') for n in COUNTS}
deps = {n: imports(p) for n,p in modules.items()}
ordered, active = [], set()
def visit_new(n):
    if n in ordered:
        return
    assert n not in active
    active.add(n)
    for dep in deps[n]:
        if dep in modules:
            visit_new(dep)
    active.remove(n)
    ordered.append(n)
for n in modules:
    visit_new(n)
snapshot = {str(p.relative_to(ROOT)): sha(p) for p in modules.values()}
assert snapshot == ready['sources']
pat = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?P<mods>(?:(?:private|protected|noncomputable|public)\s+)*)(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)', re.M)
inventory, queries = [], []
for n in ordered:
    p = modules[n]
    body = clean(p.read_text())
    namespaces = re.findall(r'^\s*namespace\s+(\S+)', body, re.M)
    assert len(namespaces) == 1
    assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b', body)
    public, private = [], []
    for m in pat.finditer(body):
        assert m['kind'] not in ['structure','class','inductive'], 'Add generated declarations to audit.'
        d = dict(name=namespaces[0]+'.'+m['name'],kind=m['kind'])
        (private if 'private' in m['mods'].split() else public).append(d)
    assert len(public) == COUNTS[n], (n,public)
    queries.extend(d['name'] for d in public)
    inventory.append(dict(module=n, source=str(p.relative_to(ROOT)), sha256=sha(p),
                          imports=deps[n], public=public, private=private))
assert len(queries) == 17 and len(set(queries)) == 17
(EV/'inventory.json').write_text(json.dumps(inventory,indent=2)+'\n')
audit = EV/'AxiomAudit.lean'
audit.write_text(''.join('import '+n+'\n' for n in ordered)+'\n'+
                 ''.join('#print axioms '+q+'\n' for q in queries))

original = json.loads(ENV.read_text())['LEAN_PATH'].split(os.pathsep)
excluded = [p for p in original if any((Path(p)/(n+'.olean')).is_file() for n in modules)]
base = list(dict.fromkeys(p for p in original if p not in excluded))
assert str(WORK) not in base
fallbacks = [str(Path(p)/(n+'.olean')) for p in base for n in modules
             if (Path(p)/(n+'.olean')).is_file()]
assert not fallbacks
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join([str(OBJ)]+base)
packages = sorted(p for p in (PROJECT/'.lake/packages').iterdir()
                  if p.is_dir() and not p.name.startswith('.'))
# Preserve actual bare-module priority, including the earlier band copy of
# RelativeSmoothGerm before the later foundations homonym.
search = list(dict.fromkeys([WORK]+[Path(p) for p in original if '/research/' in p]+
              [PROJECT,ROOT/'stable435/differential-geometry']+packages+
              [TOOL.parent.parent/'src/lean',TOOL.parent.parent/'src/lean/lake']))
seen, unresolved, resolved, objects = set(), set(), {}, {}
def visit(p):
    p = p.resolve()
    if p in seen:
        return
    seen.add(p)
    for n in imports(p):
        if n in modules:
            visit(modules[n])
            continue
        rel = Path(*n.split('.')).with_suffix('.lean')
        source = next((d/rel for d in search if (d/rel).is_file()),None)
        if source is None:
            unresolved.add(n)
        else:
            resolved[n] = str(source.relative_to(ROOT))
            visit(source)
        o = next((Path(d)/rel.with_suffix('.olean') for d in base
                  if (Path(d)/rel.with_suffix('.olean')).is_file()),None)
        if o is not None:
            objects[n] = o.resolve()
for p in modules.values():
    visit(p)
assert not unresolved, sorted(unresolved)
headercount = len(seen)
for d in [PROJECT,ROOT/'stable435/differential-geometry']+packages:
    for n in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean']:
        if (d/n).is_file():
            seen.add((d/n).resolve())
cached = {n:p for n,p in objects.items() if '/.lake/packages/' not in str(p)
          and not str(p).startswith(str(TOOL.parent.parent/'lib/lean'))}
seen.update(cached.values())
prereqs = [ROOT/'research/whitney_filling_position/whole-interior-bundle-evidence/verification.json',
           ROOT/'research/whitney_filling_position/filling-bundle-evidence/verification.json',
           ROOT/'research/whitney_boundary_consumer/parameter-bundle-evidence/verification.json',
           ROOT/'research/whitney_boundary_consumer/peer_review/evidence_clearing_transfer/verification.json']
for rec in prereqs:
    v = json.loads(rec.read_text())
    assert v['pass'], str(rec)
    assert all(sha(ROOT/p)==h for p,h in v['sources'].items())
    seen.add(rec.resolve())
envrecord = EV/'environment.json'
envrecord.write_text(json.dumps(dict(LEAN_PATH=env['LEAN_PATH'],cwd=str(PROJECT),
    source_search_paths=list(map(str,search)),excluded_paths=excluded,new_object_fallbacks=fallbacks),indent=2)+'\n')
(EV/'resolved-header-sources.json').write_text(json.dumps(resolved,indent=2)+'\n')
(EV/'cached-nonpackage-objects.json').write_text(json.dumps(
    {n:str(p.relative_to(ROOT)) for n,p in sorted(cached.items())},indent=2)+'\n')
seen.update(p.resolve() for p in [ENV,READY,Path(__file__),envrecord,audit,
    ROOT/'research/build435stable/verify-current.py',EV/'inventory.json',
    EV/'resolved-header-sources.json',EV/'cached-nonpackage-objects.json'])
hashes = lambda: {str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before = hashes()
(EV/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
print('preflight',len(modules),'sources',len(queries),'queries',headercount,'headers',flush=True)
runs=[]
for p in [modules[n] for n in ordered]+[audit]:
    cmd=[str(TOOL),'--root='+str(p.parent),str(p)]
    if p != audit:
        cmd += ['-o',str(OBJ/(p.stem+'.olean'))]
    t=time.monotonic()
    r=subprocess.run(cmd,cwd=PROJECT,env=env,capture_output=True,text=True)
    log=r.stdout+r.stderr
    (EV/(p.stem+'.log')).write_text(log)
    runs.append(dict(stage=p.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),
                     warnings=log.count('warning:'),seconds=round(time.monotonic()-t,3),command=cmd))
    print(p.stem,r.returncode,len(log.encode()),flush=True)
    if r.returncode:
        print(log,flush=True)
        break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==10 else ''
blocks=re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",log,re.M)
reported=[n for n,_ in blocks]
byname={n:sorted(a.strip() for a in re.search(r'\[([^\]]*)\]',s)[1].split(',') if a.strip())
        if '[' in s else [] for n,s in blocks}
axioms=sorted({a for v in byname.values() for a in v})
after=hashes()
passed=(len(runs)==10 and all(r['exit_code']==0 and r['warnings']==0 for r in runs)
        and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and reported==queries
        and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after)
(EV/'axioms-by-declaration.json').write_text(json.dumps(byname,indent=2)+'\n')
(EV/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
v=dict(pass_=passed,source_count=9,source_order=ordered,sources=snapshot,
       public_query_count=len(reported),all_public_queries=queries,axioms=axioms,runs=runs,
       actual_import_header_source_count=headercount,tracked_hash_count=len(before),
       hashes_unchanged=before==after,cached_nonpackage_object_count=len(cached),
       new_object_fallbacks=fallbacks,unresolved_imports=sorted(unresolved),
       toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),
       recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
       full_original_theorem_proved=False,
       scope='Author nine-source integration from an empty new object prefix, all17 public queried. Previously verified geometry/reference/Mathlib caches reused with recursive source headers/config and nonpackage object hashes. Not a full transitive object rebuild and not an independent nine-source review.')
v['pass']=v.pop('pass_')
(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
(EV/'fresh-object-hashes.json').write_text(json.dumps({str(p.relative_to(ROOT)):sha(p)
    for p in sorted(OBJ.glob('*.olean'))},indent=2)+'\n')
if passed:
    (WORK/'actual-clearing-bundle-source-freeze.json').write_text(json.dumps(dict(
        status='final_author_pass_frozen',sources=snapshot,source_count=9,public_count=17,
        evidence=str((EV/'verification.json').relative_to(ROOT))),indent=2)+'\n')
print('FINAL',passed,flush=True)
raise SystemExit(0 if passed else 1)
