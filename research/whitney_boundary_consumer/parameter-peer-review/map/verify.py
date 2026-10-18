#!/usr/bin/env python3
"""Independent 4.35 fresh whole-source/all-public Mathlib-only map gate."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess
ROOT = Path(__file__).resolve().parents[4]
BASE = ROOT/'research/whitney_boundary_consumer'
PEER = Path(__file__).resolve().parent
SOURCE = BASE/'HalfDiskParameterMap.lean'
EXPECTED = '67bdee89b20119fc9cbee0b97c855b89cd09b75f39309fd58c53495707d3a0ff'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(SOURCE) == EXPECTED
AUTHOR = BASE/'parameter-map-435/verification.json'
author = json.loads(AUTHOR.read_text())
assert author['pass'] and author['sources'][str(SOURCE.relative_to(ROOT))] == EXPECTED
TOOL = ROOT/'toolchains/lean-4.35.0-darwin_aarch64'
CONFIG = ROOT/'research/mathlib_foundations/environment.json'
cfg = json.loads(CONFIG.read_text())
paths = [p for p in cfg['LEAN_PATH'].split(os.pathsep) if '/.lake/packages/' in p or p == str(TOOL/'lib/lean')]
assert paths and not any('/research/' in p or 'differential-geometry' in p for p in paths)
assert not any(p == str(ROOT/'stable435/formal/.lake/build/lib/lean') for p in paths)
OBJ = PEER/'objects'
OBJ.mkdir(parents=True,exist_ok=True)
assert not list(OBJ.iterdir()), 'Use a new independent output directory.'
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join([str(OBJ)] + paths)
env['PATH'] = str(TOOL/'bin')+os.pathsep+env['PATH']
parserpath = ROOT/'research/build435stable/verify-current.py'
spec=importlib.util.spec_from_file_location('comments',parserpath)
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
clean=parser.without_comments
body=clean(SOURCE.read_text())
assert not re.findall(r'^\s*private\s+',body,re.M)
public=re.findall(r'^\s*(def|theorem|lemma|abbrev|instance)\s+([^\s({:]+)',body,re.M)
names=['Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter.'+n for _,n in public]
assert len(names)==33 and len(set(names))==33
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body)
assert not forbidden
roots=list(dict.fromkeys([Path(p.split('/.lake/build/lib/lean')[0]) for p in paths if '/.lake/build/lib/lean' in p]+[TOOL/'src/lean',TOOL/'src/lean/lake']))
seen=set();unresolved=set()
def visit(path):
    path=path.resolve()
    if path in seen:return
    seen.add(path)
    for line in clean(path.read_text()).splitlines():
        line=line.strip()
        if not line or line in ['module','prelude']:continue
        m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
        if not m:break
        for n in m[1].split():
            rel=Path(*n.split('.')).with_suffix('.lean')
            p=next((r/rel for r in roots if (r/rel).is_file()),None)
            if p is None:unresolved.add(n)
            else:visit(p)
visit(SOURCE)
headercount=len(seen)
assert not unresolved,sorted(unresolved)
for r in roots:
    for n in ['lakefile.toml','lakefile.lean','lean-toolchain','lake-manifest.json']:
        if (r/n).is_file():seen.add((r/n).resolve())
audit=PEER/'AxiomAudit.lean'
audit.write_text('import HalfDiskParameterMap\n'+''.join('#print axioms '+n+'\n' for n in names))
peerconfig=PEER/'environment.json'
peerconfig.write_text(json.dumps(dict(LEAN_PATH=env['LEAN_PATH'],source_search_paths=list(map(str,roots)),strict_mathlib_only=True),indent=2)+'\n')
seen.update([CONFIG.resolve(),parserpath.resolve(),Path(__file__).resolve(),audit.resolve(),peerconfig.resolve(),AUTHOR.resolve()])
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before=hashes();(PEER/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
runs=[]
for stage,command in [('whole-source',[str(TOOL/'bin/lean'),'--root='+str(BASE),'-o',str(OBJ/'HalfDiskParameterMap.olean'),str(SOURCE)]),('all-public-axioms',[str(TOOL/'bin/lean'),'--root='+str(PEER),str(audit)])]:
    result=subprocess.run(command,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
    log=result.stdout+result.stderr;(PEER/(stage+'.log')).write_text(log)
    runs.append(dict(stage=stage,command=command,exit_code=result.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:')))
    print(stage,result.returncode,len(log.encode()),flush=True)
    if result.returncode:print(log,flush=True);break
log=(PEER/'all-public-axioms.log').read_text() if len(runs)==2 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for g in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in g.split(',') if a.strip()})
after=hashes();(PEER/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=(len(runs)==2 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and reported==names and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after and sha(SOURCE)==EXPECTED)
v=dict(pass_=passed,source_count=1,sources={str(SOURCE.relative_to(ROOT)):sha(SOURCE)},public_count=33,public=public,all_public_queries=names,axioms=axioms,runs=runs,actual_import_header_source_count=headercount,tracked_hash_count=len(before),hashes_unchanged=before==after,strict_mathlib_only_environment=True,all_author_research_objects_excluded=True,forbidden_tokens=forbidden,unresolved_imports=sorted(unresolved),toolchain=subprocess.check_output([str(TOOL/'bin/lean'),'--version'],text=True).strip(),recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),scope='Independent fresh sole source/all33 public declarations with only cached Mathlib prerequisite objects. Full actual recursive source/config hashes; no author research objects or project/reference olean path.')
v['pass']=v.pop('pass_');(PEER/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print('FINAL',passed,'public',33,'headers',headercount,'tracked',len(before),flush=True)
raise SystemExit(0 if passed else 1)
