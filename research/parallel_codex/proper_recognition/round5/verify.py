"""Round-five author check: compile ONLY two new complete sources.
Round-four author objects are reused with explicit pending-review provenance;
all other old research objects come from independently reviewed prefixes.
No old proof check is rerun. All provenance and output stay inside round4/.
"""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, shutil, subprocess, sys
sys.dont_write_bytecode=True
work=Path(__file__).resolve().parent
root=work.parents[3]
project=root/'stable435/formal'
reference=root/'stable435/differential-geometry'
tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
ev=work/'evidence';obj=work/'objects'
ev.mkdir(exist_ok=True)
if obj.exists():shutil.rmtree(obj)
obj.mkdir()
sources=[work/'BoundaryEndAdapter.lean',work/'ActualBareProductConsumer.lean']
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
parallel=work.parent.parent
peer=parallel/'actual_proper_cobordism_peer_review/evidence'
reviews=[peer,parallel/'capped_cobordism_boundary_peer_review/evidence',parallel/'proper_end_transport_peer_review/evidence']
review_records=[];expected_sources={};historical_hashes={};controls=set()
freeze=json.loads((peer/'freeze-input.json').read_text())
for field in ['new_sources','reviewed_prerequisite_sources']:expected_sources.update(freeze[field])
for d in reviews:
    data=json.loads((d/'verification.json').read_text())
    assert data['pass'] is True
    expected_sources.update(data['sources'])
    historical_hashes.update(json.loads((d/'hashes-after.json').read_text()))
    controls.update([d/'verification.json',d/'hashes-after.json',d/'environment.json',d.parent/'REPORT.md'])
    review_records.append({'verification':str((d/'verification.json').relative_to(root)),'sha256':sha(d/'verification.json'),'public_count':data['public_count'],'pass':True})
controls.add(peer/'freeze-input.json')
old4=work.parent/'round4'
old4result=json.loads((old4/'evidence/verification.json').read_text())
assert old4result['status']=='PASS' and old4result['public_declarations']==6
old4sources=json.loads((old4/'source-freeze.json').read_text())
for n,h in old4sources.items():expected_sources[str((old4/n).relative_to(root))]=h
controls.update([old4/'source-freeze.json',old4/'evidence/verification.json',old4/'evidence/environment.json',old4/'evidence/reviewed-prerequisite-provenance.json'])
base=json.loads((old4/'evidence/environment.json').read_text())['LEAN_PATH'].split(':')
env=os.environ.copy();env['LEAN_PATH']=':'.join([str(obj)]+base)
packages=sorted(p for p in (project/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
search=[work]+[Path(p) for p in json.loads((old4/'evidence/environment.json').read_text())['source_search_paths']]
spec=importlib.util.spec_from_file_location('canonical_parser',root/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
seen=set();unresolved=set();modules={}
def visit(p):
    p=p.resolve()
    if p in seen:return
    seen.add(p)
    for line in parser.without_comments(p.read_text()).splitlines():
        line=line.strip()
        if not line or line in ['module','prelude']:continue
        m=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
        if not m:break
        for name in m[1].split():
            rel=Path(*name.split('.')).with_suffix('.lean')
            found=next((d/rel for d in search if (d/rel).is_file()),None)
            if found is None:unresolved.add(name)
            else:modules[name]=found.resolve();visit(found)
for p in sources:visit(p)
header_count=len(seen)
for d in [project,reference]+packages:
    for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (d/n).is_file():seen.add((d/n).resolve())
seen.update(p.resolve() for p in controls)
seen.update([Path(__file__).resolve(),(root/'research/build435stable/verify-current.py').resolve(),tool.resolve(),(work/'frozen-earlier-artifacts.json').resolve()])
cache={};missing=[];reviewed={};author4={}
for name,p in sorted(modules.items()):
    if p in sources:continue
    rel=Path(*name.split('.')).with_suffix('.olean')
    selected=next((Path(d)/rel for d in base if (Path(d)/rel).is_file()),None)
    if selected is None:missing.append(name);continue
    pr=str(p.relative_to(root));op=str(selected.relative_to(root))
    isresearch=op.startswith('research/')
    isauthor4='/proper_recognition/round4/objects/' in op
    entry={'path':op,'sha256':sha(selected),'source':pr,'source_sha256':sha(p),'independently_reviewed_research_object':isresearch and not isauthor4,'round4_author_object':isauthor4}
    if isresearch:
        assert pr in expected_sources,pr
        assert sha(p)==expected_sources[pr],pr
        if isauthor4:
            assert p.parent==old4 and p.name in old4sources
            entry['provenance']='Frozen round4 author fresh2/all6 PASS; independent review pending at task issuance. No independent status claimed by this gate.'
            entry['author_verification']=str((old4/'evidence/verification.json').relative_to(root))
            author4[name]=entry
        else:
            assert '_peer_review/evidence/objects/' in op,op
            entry['source_matches_independent_freeze']=True
            entry['object_matches_earlier_review_hash']=historical_hashes.get(op)==sha(selected) if op in historical_hashes else None
            if op in historical_hashes:assert entry['object_matches_earlier_review_hash'],op
            reviewed[name]=entry
    cache[name]=entry
(ev/'old-cache-reuse.json').write_text(json.dumps(cache,indent=2)+'\n')
(ev/'reviewed-prerequisite-provenance.json').write_text(json.dumps({'review_records':review_records,'independently_reviewed_objects':reviewed,'round4_author_objects':author4,'round4_author_verification':str((old4/'evidence/verification.json').relative_to(root)),'round4_independent_review_status':'pending at task issuance; author provenance only claimed here','old_sources_recompiled':False},indent=2)+'\n')
(ev/'environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'source_search_paths':list(map(str,search)),'tool':str(tool),'only_new_sources_compiled':[p.name for p in sources],'round4_author_reused_modules':sorted(author4),'other_research_prefixes_independent':True},indent=2)+'\n')
frozen=json.loads((work/'frozen-earlier-artifacts.json').read_text())
def old_unchanged():return all(sha(work.parent/n)==h for n,h in frozen.items())
assert old_unchanged()
def hashes():return {str(p.relative_to(root)):sha(p) for p in sorted(seen)}
before=hashes();(ev/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
new_freeze={p.name:sha(p) for p in sources};(work/'source-freeze.json').write_text(json.dumps(new_freeze,indent=2)+'\n')
public=[];byfile={}
for p in sources:
    ns='';names=[]
    for line in parser.without_comments(p.read_text()).splitlines():
        line=line.strip()
        if m:=re.match(r'namespace (\S+)',line):ns=m[1]
        if m:=re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)',line):names.append(ns+'.'+m[1])
    public+=names;byfile[p.name]=names
assert len(public)==len(set(public))==4
(ev/'declarations.json').write_text(json.dumps(byfile,indent=2)+'\n')
audit=work/'AxiomAudit.lean'
audit.write_text('import ActualBareProductConsumer\n\n'+''.join('#print axioms '+n+'\n' for n in public))
runs=[]
for p in sources+[audit]:
    cmd=[str(tool),'--root='+str(work),str(p)]
    if p!=audit:cmd+=['-o',str(obj/(p.stem+'.olean'))]
    r=subprocess.run(cmd,cwd=work,env=env,capture_output=True,text=True)
    log=r.stdout+r.stderr;(ev/(p.stem+'.log')).write_text(log)
    runs.append({'source':p.name,'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:')})
    print(p.name,'exit_code='+str(r.returncode),flush=True)
    if r.returncode:print(log);break
log=(ev/'AxiomAudit.log').read_text() if (ev/'AxiomAudit.log').is_file() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in b.split(',') if a.strip()})
forbidden=[{'source':p.name,'token':t} for p in sources for t in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',parser.without_comments(p.read_text()))]
after=hashes();(ev/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
cache_unchanged=all(sha(root/v['path'])==v['sha256'] for v in cache.values())
passed=(len(runs)==3 and all(r['exit_code']==0 and r['warnings']==0 for r in runs)
    and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and reported==public
    and set(axioms)<={'propext','Classical.choice','Quot.sound'} and not forbidden and not unresolved and not missing
    and before==after and cache_unchanged and old_unchanged() and all(sha(work/n)==h for n,h in new_freeze.items()))
result={'status':'PASS' if passed else 'FAIL','scope':'Two NEW complete sources only. Native boundary and end matching proved from unmarked actual W product; original endpoint CONDITIONAL only on compatible smoothing and BARE unmarked proper product input. No old checks rerun.',
    'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'lean_version':subprocess.check_output([str(tool),'--version'],text=True).strip(),'public_declarations':len(public),'axioms':axioms,'runs':runs,
    'header_source_count':header_count,'source_config_control_count':len(seen),'reused_old_objects':len(cache),'reused_independently_reviewed_research_objects':len(reviewed),'reused_round4_author_objects':len(author4),'old_sources_recompiled':False,'cache_unchanged':cache_unchanged,
    'source_hashes_unchanged':before==after,'frozen_earlier_artifact_count':len(frozen),'frozen_earlier_artifacts_unchanged':old_unchanged(),'source_freeze':new_freeze,
    'unresolved_imports':sorted(unresolved),'missing_old_objects':missing,'forbidden_tokens':forbidden,'full_original_theorem_proved':False,'submitted':False}
(ev/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','public_declarations','axioms','reused_independently_reviewed_research_objects','old_sources_recompiled']},indent=2))
raise SystemExit(0 if passed else 1)
