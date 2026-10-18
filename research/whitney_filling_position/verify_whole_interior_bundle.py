"""Author integration gate: six new whole-interior filling sources, cached verified old geometry."""
from pathlib import Path
import collections, datetime, hashlib, importlib.util, json, os, re, subprocess, time
WORK=Path(__file__).resolve().parent
ROOT=WORK.parents[1]
PROJECT=ROOT/'stable435/formal'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin'
BAND=ROOT/'research/whitney_boundary_realization'
EV=WORK/'whole-interior-bundle-evidence'
OBJ=EV/'objects'
EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()), 'Preserve evidence; use a new empty object directory.'
ENV=WORK/'whole-interior-bundle-environment.json'
BOUNDARY=ROOT/'research/whitney_boundary_consumer'
OLD_RECORD=BOUNDARY/'evidence_bundle/verification.json'
OLD_OBJ=BOUNDARY/'evidence_bundle/objects'
TRANSFER_RECORD=BOUNDARY/'peer_review/evidence_clearing_transfer/verification.json'
TRANSFER_OBJ=BOUNDARY/'peer_review/evidence_clearing_transfer/objects'
PARAM_RECORD=BOUNDARY/'parameter-bundle-evidence/verification.json'
PARAM_OBJ=BOUNDARY/'parameter-bundle-evidence/objects'
FILLING_RECORD=WORK/'filling-bundle-evidence/verification.json'
FILLING_OBJ=WORK/'filling-bundle-evidence/objects'
READY_MANIFEST=WORK/'whole-interior-bundle-freeze-input.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
old=json.loads(OLD_RECORD.read_text());transfer=json.loads(TRANSFER_RECORD.read_text());parameter=json.loads(PARAM_RECORD.read_text());filling=json.loads(FILLING_RECORD.read_text())
assert READY_MANIFEST.is_file(), 'Await all final author freeze notifications.'
ready=json.loads(READY_MANIFEST.read_text())
assert ready['final_author_freezes_confirmed'] is True
assert old['pass'] and old['source_count']==25 and transfer['pass'] and transfer['source_count']==1
assert parameter['pass'] and parameter['source_count']==6
assert filling['pass'] and filling['source_count']==10 and filling['public_query_count']==22
assert all(sha(ROOT/p)==h for p,h in old['sources'].items())
assert all(sha(ROOT/p)==h for p,h in transfer['sources'].items())
assert all(sha(ROOT/p)==h for p,h in parameter['sources'].items())
assert all(sha(ROOT/p)==h for p,h in filling['sources'].items())
EXPECTED_COUNTS={'HalfDiskSelfFilling':1,'FamilyPreClearingCapture':2,'FamilyBoundaryCapture':2,
 'CompactCapturedOrdinaryPosition':1,'HalfDiskInteriorPositionTransport':1,'HalfDiskWholeInteriorFilling':1}
modules={n:WORK/(n+'.lean') for n in EXPECTED_COUNTS}
spec=importlib.util.spec_from_file_location('comments',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
clean=parser.without_comments

def imports(path):
    out=[]
    for line in clean(path.read_text()).splitlines():
        line=line.strip()
        if not line or line in ['module','prelude']:continue
        m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
        if not m:break
        out.extend(m[1].split())
    return out

deps={n:imports(p) for n,p in modules.items()}
ordered=[];active=set()
def topo(n):
    if n in ordered:return
    assert n not in active
    active.add(n)
    for dep in deps[n]:
        if dep in modules:topo(dep)
    active.remove(n);ordered.append(n)
for n in modules:topo(n)
sources=[modules[n] for n in ordered]
snapshot={str(p.relative_to(ROOT)):sha(p) for p in sources}
assert snapshot==ready['sources'], 'Final sources do not match the confirmed freeze input.'
pattern=re.compile(r'^[ \t]*(?:@\[[^\]]*\]\s*)*(?P<modifiers>(?:(?:private|protected|noncomputable|public)\s+)*)(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)',re.M)
inventory=[];decls=[];forbidden=[]
for n in ordered:
    path=modules[n];body=clean(path.read_text())
    namespaces=re.findall(r'^\s*namespace\s+(\S+)',body,re.M)
    assert len(namespaces)==1,(n,namespaces)
    ns=namespaces[0];public=[];private=[]
    for m in pattern.finditer(body):
        d=dict(name=ns+'.'+m['name'],kind=m['kind'],line=body.count('\n',0,m.start('kind'))+1,source=str(path.relative_to(ROOT)))
        (private if 'private' in m['modifiers'].split() else public).append(d)
    census=re.sub(r'@\[[^\]]*\]','',body)
    total=len(re.findall(r'^\s*(?:(?:private|protected|noncomputable|public)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+',census,re.M))
    assert total==len(public)+len(private) and len(public)==EXPECTED_COUNTS[n],(n,total,public,private)
    inventory.append(dict(module=n,source=str(path.relative_to(ROOT)),sha256=sha(path),imports=deps[n],namespace=ns,public_count=len(public),public_declarations=public,private_declarations=private))
    decls+=public
    forbidden += [dict(source=str(path.relative_to(ROOT)),token=m[0],line=body.count('\n',0,m.start())+1) for m in re.finditer(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body)]
assert len(decls)==8
# Structures introduce genuine public constructor/field projections. Audit all
# eighteen raw geometry fields in addition to their two primary declarations.
family=next(row for row in inventory if row['module']=='FamilyPreClearingCapture')
body=clean(modules['FamilyPreClearingCapture'].read_text())
struct_body=body.split('structure PreClearingBandData',1)[1].split('theorem exists_family_preclearing_capture',1)[0]
fields=re.findall(r'^  ([\w]+)\s*:',struct_body,re.M)
expected_fields=['closedMap','a','χ','S','smoothχ','smoothS','movingClean','stationaryClean','cornerMinus','cornerPlus','target','formula','J','openJ','intervalJ','shared','fullFiber','diameterAvoid']
assert fields==expected_fields,(fields,expected_fields)
generated=[dict(name=family['namespace']+'.PreClearingBandData.'+n,kind='generated_structure_constructor' if n=='mk' else 'generated_structure_projection',source=family['source']) for n in ['mk']+fields]
family['generated_public_declarations']=generated
family['total_public_query_count']=family['public_count']+len(generated)
queries=[d['name'] for d in decls]+[d['name'] for d in generated]
assert len(queries)==27 and len(set(queries))==27 and not forbidden
for n,v in [('inventory.json',inventory),('declarations.json',decls+generated),('source-freeze-input.json',snapshot)]:
    (EV/n).write_text(json.dumps(v,indent=2)+'\n')
audit=EV/'AxiomAudit.lean'
audit.write_text(''.join('import '+n+'\n' for n in ordered)+'\n'+''.join('#print axioms '+q+'\n' for q in queries))

# All six new normal objects are excluded. The frozen filling10, parameter6,
# bands25 and independently checked transfer are explicit prerequisite caches.
base=json.loads(ENV.read_text())['LEAN_PATH'].split(os.pathsep)
base=[p for p in base if Path(p).resolve() not in [WORK,BAND,BOUNDARY]]
excluded_paths=[]
for path in base:
    found=[n for n in ordered if (Path(path)/(n+'.olean')).is_file()]
    if found:excluded_paths.append(dict(path=path,modules=found))
base=[p for p in base if p not in {row['path'] for row in excluded_paths}]
base=list(dict.fromkeys([str(FILLING_OBJ),str(PARAM_OBJ),str(TRANSFER_OBJ),str(OLD_OBJ)]+base))
fallbacks=[dict(module=n,object=str(Path(p)/(n+'.olean'))) for p in base for n in ordered if (Path(p)/(n+'.olean')).is_file()]
assert not fallbacks,fallbacks
assert str(WORK) not in base and str(BAND) not in base and str(BOUNDARY) not in base
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join([str(OBJ)]+base)
# Source-only search follows the actual bare-module priority and never supplies
# an object fallback. The earlier band RelativeSmoothGerm wins over later homonyms.
research=[Path(p) for p in json.loads(ENV.read_text())['LEAN_PATH'].split(os.pathsep) if '/research/' in p]
packages=sorted(p for p in (PROJECT/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
search=list(dict.fromkeys([WORK,BOUNDARY,BAND]+research+[PROJECT,ROOT/'stable435/differential-geometry']+packages+[TOOL.parent/'src/lean',TOOL.parent/'src/lean/lake']))
seen=set();unresolved=set();resolved_sources={};resolved_objects={}
def visit(path):
    path=path.resolve()
    if path in seen:return
    seen.add(path)
    for n in imports(path):
        if n in modules:
            visit(modules[n]);continue
        rel=Path(*n.split('.')).with_suffix('.lean')
        found=next((p/rel for p in search if (p/rel).is_file()),None)
        if found is None:unresolved.add(n)
        else:resolved_sources[n]=str(found.relative_to(ROOT));visit(found)
        objrel=rel.with_suffix('.olean')
        obj=next((Path(p)/objrel for p in base if (Path(p)/objrel).is_file()),None)
        if obj is not None:resolved_objects[n]=obj.resolve()
for path in sources:visit(path)
headercount=len(seen)
assert not unresolved,sorted(unresolved)
for directory in [PROJECT,ROOT/'stable435/differential-geometry']+packages:
    for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (directory/n).is_file():seen.add((directory/n).resolve())
# Track reused non-package cache objects, including every old25 object and transfer.
nonpackage_objects={n:p for n,p in resolved_objects.items() if '/.lake/packages/' not in str(p) and not str(p).startswith(str(TOOL.parent/'lib/lean'))}
seen.update(nonpackage_objects.values())
for rel in old['sources']:
    cached=OLD_OBJ/(Path(rel).stem+'.olean');assert cached.is_file();seen.add(cached.resolve())
seen.add((TRANSFER_OBJ/'ClearedBoundaryTransfer.olean').resolve())
for rel in parameter['sources']:
    cached=PARAM_OBJ/(Path(rel).stem+'.olean');assert cached.is_file();seen.add(cached.resolve())
for rel in filling['sources']:
    cached=FILLING_OBJ/(Path(rel).stem+'.olean');assert cached.is_file();seen.add(cached.resolve())
direct={n:str(resolved_objects[n].relative_to(ROOT)) for n in sorted({d for n in ordered for d in deps[n] if d not in modules})}
envrecord=EV/'environment.json'
envrecord.write_text(json.dumps(dict(LEAN_PATH=env['LEAN_PATH'],cwd=str(PROJECT),source_search_paths=list(map(str,search)),cached_direct_external_objects=direct,all_new_source_object_fallbacks=fallbacks,old25_cache=str(OLD_OBJ.relative_to(ROOT)),parameter6_cache=str(PARAM_OBJ.relative_to(ROOT)),transfer_cache=str(TRANSFER_OBJ.relative_to(ROOT)),filling10_cache=str(FILLING_OBJ.relative_to(ROOT)),excluded_paths_with_new_module_fallbacks=excluded_paths),indent=2)+'\n')
(EV/'resolved-header-sources.json').write_text(json.dumps(resolved_sources,indent=2)+'\n')
(EV/'cached-nonpackage-objects.json').write_text(json.dumps({n:str(p.relative_to(ROOT)) for n,p in sorted(nonpackage_objects.items())},indent=2)+'\n')
for p in [ENV,OLD_RECORD,TRANSFER_RECORD,PARAM_RECORD,FILLING_RECORD,READY_MANIFEST,Path(__file__).resolve(),ROOT/'research/build435stable/verify-current.py',envrecord,audit,EV/'inventory.json',EV/'declarations.json',EV/'source-freeze-input.json',EV/'resolved-header-sources.json',EV/'cached-nonpackage-objects.json']:
    seen.add(p.resolve())
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before=hashes();(EV/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
print('preflight',len(sources),'sources',len(queries),'public',headercount,'headers',len(before),'hashes',flush=True)
runs=[]
for i,path in enumerate(sources+[audit],1):
    stage=path.stem if path!=audit else 'all-public-axioms'
    command=[str(TOOL/'lean'),'--root='+str(path.parent),str(path)]
    if path in sources:command+=['-o',str(OBJ/(path.stem+'.olean'))]
    start=time.monotonic();result=subprocess.run(command,cwd=PROJECT,env=env,capture_output=True,text=True)
    log=result.stdout+result.stderr;(EV/(stage+'.log')).write_text(log)
    runs.append(dict(stage=stage,command=command,cwd=str(PROJECT),exit_code=result.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=round(time.monotonic()-start,3)))
    (EV/'status.json').write_text(json.dumps(dict(phase='compiling' if result.returncode==0 else 'failed',completed=i,total_stages=7,last_run=runs[-1]),indent=2)+'\n')
    print(i,stage,result.returncode,'bytes',len(log.encode()),flush=True)
    if result.returncode:print(log,flush=True);break
log=(EV/'all-public-axioms.log').read_text() if len(runs)==7 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
blocks=re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",log,re.M)
by_name={n:sorted(a.strip() for a in re.search(r'\[([^\]]*)\]',v)[1].split(',') if a.strip()) if '[' in v else [] for n,v in blocks}
axioms=sorted({a for v in by_name.values() for a in v})
(EV/'axioms-by-declaration.json').write_text(json.dumps(by_name,indent=2)+'\n')
after=hashes();(EV/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
unchanged=all(sha(ROOT/p)==h for p,h in snapshot.items())
passed=(len(runs)==7 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after and unchanged and not forbidden and not unresolved)
v=dict(pass_=passed,source_count=6,source_order=ordered,sources=snapshot,sources_unchanged=unchanged,all_public_queries=queries,expected_public_count=27,public_query_count=len(reported),primary_public_counts_by_file={r['module']:r['public_count'] for r in inventory},primary_public_declaration_count=8,generated_structure_query_count=19,axioms=axioms,axiom_set_counts=dict(collections.Counter(', '.join(v) if v else 'none' for v in by_name.values())),runs=runs,actual_import_header_source_count=headercount,tracked_hash_count=len(before),hashes_unchanged=before==after,forbidden_tokens=forbidden,unresolved_imports=sorted(unresolved),all_new_source_object_fallbacks=fallbacks,cached_direct_external_objects=direct,cached_nonpackage_object_count=len(nonpackage_objects),official_toolchain=subprocess.check_output([str(TOOL/'lean'),'--version'],text=True).strip(),scope='Author integration of six new whole-interior sources rebuilt from an empty prefix, all8 primary declarations plus19 constructor/projections queried (27 total). Frozen verified filling10/22, parameter6/58, bands25, independent transfer and legacy family/reference/Mathlib caches reused. Full real recursive import-header/config and reused nonpackage-object hashes; not a full transitive-object rebuild or independent six-source peer review (the verifier authored two sources).',full_original_theorem_proved=False,recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass']=v.pop('pass_');(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
(EV/'fresh-object-hashes.json').write_text(json.dumps({str(p.relative_to(ROOT)):sha(p) for p in sorted(OBJ.glob('*.olean'))},indent=2)+'\n')
(EV/'status.json').write_text(json.dumps(dict(phase='complete' if passed else 'failed',pass_=passed,completed=len(runs),public_query_count=len(reported)),indent=2)+'\n')
if passed:(WORK/'whole-interior-bundle-source-freeze.json').write_text(json.dumps(dict(status='final_author_pass_frozen',sources=snapshot,source_order=ordered,public_count=27,primary_public_count=8,generated_structure_query_count=19,evidence=str((EV/'verification.json').relative_to(ROOT))),indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['pass','source_count','public_query_count','axioms','actual_import_header_source_count','tracked_hash_count','hashes_unchanged']},indent=2),flush=True)
raise SystemExit(0 if passed else 1)
