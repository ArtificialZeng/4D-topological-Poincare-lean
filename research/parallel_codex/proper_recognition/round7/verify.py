"""Round7 final gate: full five author sources; all public declarations in
these sources AND all ten freshly compiled required library sources. Shared
old sources/objects are read-only; missing libraries were built in round7.
"""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys
sys.dont_write_bytecode=True
w=Path(__file__).resolve().parent;root=w.parents[3];ev=w/'evidence';obj=w/'objects'
e=json.loads((ev/'environment.json').read_text());env=os.environ.copy();env['LEAN_PATH']=e['LEAN_PATH'];tool=Path(e['tool'])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
sources=[w/n for n in ['CommonRegularLevels.lean','CappedRegularFrontiers.lean','ControlledRegularEnds.lean','CappedFaceCharts.lean','RegularNeighborhoodConsumer.lean']]
script=root/'research/build435stable/verify-current.py';sp=importlib.util.spec_from_file_location('canonical_parser',script);parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
rows=json.loads((ev/'dependency-builds.json').read_text());fresh={}
for r in rows:
 if r['exit_code']==0 and not Path(r['source']).is_relative_to(w):fresh[r['module']]=r
assert len(fresh)==10
for r in fresh.values():
 assert sha(Path(r['source']))==r['source_sha256']
 assert sha(Path(r['object']))==r['object_sha256']
 assert r['diagnostic_bytes']==r['warning_count']==0
 assert Path(r['log']).read_bytes()==b''
assert not list((w/'ported').rglob('*.lean'))
(ev/'fresh-library-provenance.json').write_text(json.dumps({'fresh_modules':fresh,'upstream_sources_unchanged':True,'ported_modules':[],'patches':[]},indent=2)+'\n')
search=[Path(p) for p in e['source_search_paths']];seen=set();modules={};unresolved=set()
def visit(p):
 p=p.resolve()
 if p in seen:return
 seen.add(p)
 for line in parser.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line in ['module','prelude']:continue
  m=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  for n in m[1].split():
   rel=Path(*n.split('.')).with_suffix('.lean');q=next((d/rel for d in search if (d/rel).is_file()),None)
   if q is None:unresolved.add(n)
   else:modules[n]=q.resolve();visit(q)
for p in sources:visit(p)
header_count=len(seen)
newfreeze={str(p.relative_to(root)):sha(p) for p in sources+[Path(r['source']) for r in fresh.values()]}
(w/'source-freeze.json').write_text(json.dumps(newfreeze,indent=2)+'\n')
# Every selected main object and namespace sidecar is linked to its actual source.
old={};missing=[];newpaths={Path(r['object']).resolve() for r in fresh.values()}|{obj/(p.stem+'.olean') for p in sources}
r6=w.parent/'round6';r6v=json.loads((r6/'evidence/verification.json').read_text());assert r6v['status']=='PASS'
r6freeze=json.loads((r6/'source-freeze.json').read_text());r6proofs=json.loads((r6/'evidence/reviewed-prerequisite-provenance.json').read_text())['objects']
reviewed_sources={v['source']:v['source_sha256'] for v in r6proofs.values()}
research={};provisional={}
for n,p in modules.items():
 rel=Path(*n.split('.')).with_suffix('.olean');q=next((Path(d)/rel for d in env['LEAN_PATH'].split(':') if (Path(d)/rel).is_file()),None)
 if q is None:
  if p not in sources:missing.append(n)
  continue
 qr=q.resolve()
 if qr in newpaths:continue
 rec={'object':str(qr.relative_to(root)),'sha256':sha(qr),'source':str(p.relative_to(root)),'source_sha256':sha(p),'selected_path':str(q.relative_to(root))}
 if rec['object'].startswith('research/'):
  if '/proper_recognition/round6/objects/' in rec['object']:
   assert p.parent==r6 and sha(p)==r6freeze[p.name]
   rec['status']='frozen round6 author fresh2/all6 PASS; independent review pending at task issuance';provisional[n]=rec
  else:
   assert '_peer_review/evidence/objects/' in rec['object']
   assert rec['source'] in reviewed_sources and sha(p)==reviewed_sources[rec['source']]
   rec['status']='independently reviewed source/object prefix';research[n]=rec
 old[str(qr)]=sha(qr)
# Include all linked native-loader sidecars and metadata selected by the namespace overlay.
links=[]
for p in obj.rglob('*'):
 if not p.is_symlink():continue
 q=p.resolve();h=sha(q);old[str(q)]=h
 links.append({'link':str(p.relative_to(w)),'target':str(q.relative_to(root)),'sha256':h})
(ev/'selected-old-artifacts.json').write_text(json.dumps(old,indent=2)+'\n')
(ev/'namespace-overlay-links.json').write_text(json.dumps(links,indent=2)+'\n')
(ev/'research-cache-provenance.json').write_text(json.dumps({'independently_reviewed':research,'round6_author_provisional':provisional,'no_round4_author_objects':True},indent=2)+'\n')
# Freeze imported source headers plus build/review controls, not coordinator live logs.
controls=[Path(__file__),w/'build.py',w/'build_deps.py',script,tool,ev/'environment.json',ev/'fresh-library-provenance.json',r6/'source-freeze.json',r6/'evidence/verification.json',r6/'evidence/reviewed-prerequisite-provenance.json',w/'frozen-earlier-artifacts.json']
seen.update(p.resolve() for p in controls)
for d in [root/'stable435/formal',root/'stable435/differential-geometry']+list((root/'stable435/formal/.lake/packages').iterdir()):
 if not d.is_dir():continue
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():seen.add((d/n).resolve())
def hashes():return {str(p.relative_to(root)):sha(p) for p in sorted(seen)}
before=hashes();(ev/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
frozen=json.loads((w/'frozen-earlier-artifacts.json').read_text())
def unchanged_old():return all(sha(w.parent/n)==h for n,h in frozen.items())
assert unchanged_old()
# Namespace/section-aware inventory of every explicitly named public declaration.
def decls(p):
 stack=[];out=[]
 for raw in parser.without_comments(p.read_text()).splitlines():
  if raw[:1].isspace():continue
  line=raw.strip()
  if m:=re.match(r'namespace\s+(\S+)',line):stack.append(('namespace',m[1]));continue
  if re.match(r'(?:(?:noncomputable|public)\s+)?section(?:\s|$)',line):stack.append(('section',''));continue
  if re.match(r'end(?:\s|$)',line):
   if stack:stack.pop()
   continue
  m=re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance|structure|class)\s+([^\s({:]+)',line)
  if not m:continue
  name=m[1]
  if name.startswith('_root_.'):name=name[len('_root_.'):]
  else:name='.'.join([v for k,v in stack if k=='namespace']+[name])
  out.append(name)
 return out
files=[Path(r['source']) for r in fresh.values()]+sources
byfile={str(p.relative_to(root)):decls(p) for p in files};public=[n for a in byfile.values() for n in a]
assert len(public)==len(set(public))
(ev/'declarations.json').write_text(json.dumps(byfile,indent=2)+'\n')
audit=w/'AxiomAudit.lean';audit.write_text('import RegularNeighborhoodConsumer\n\n'+''.join('#print axioms '+n+'\n' for n in public))
forbidden=[{'source':str(p.relative_to(root)),'token':t} for p in files for t in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',parser.without_comments(p.read_text()))]
runs=[]
for p in sources+[audit]:
 cmd=[str(tool),'--root='+str(w),str(p)]
 if p!=audit:cmd+=['-o',str(obj/(p.stem+'.olean'))]
 r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(ev/(p.stem+'.log')).write_text(log)
 runs.append({'source':p.name,'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:')});print(p.name,r.returncode,flush=True)
 if r.returncode:print(log,flush=True);break
log=(ev/'AxiomAudit.log').read_text() if (ev/'AxiomAudit.log').exists() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({x.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for x in a.split(',') if x.strip()})
after=hashes();(ev/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
old_unchanged=all(sha(Path(p))==h for p,h in old.items())
newobjects={str(p.relative_to(root)):sha(p) for p in sorted(obj.rglob('*')) if p.is_file() and not p.is_symlink()}
(ev/'new-object-hashes.json').write_text(json.dumps(newobjects,indent=2)+'\n')
passed=(len(runs)==6 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and reported==public and set(axioms)<={'propext','Classical.choice','Quot.sound'} and not forbidden and not unresolved and not missing and before==after and old_unchanged and unchanged_old() and all(sha(root/p)==h for p,h in newfreeze.items()))
result={'status':'PASS' if passed else 'FAIL','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'toolchain':subprocess.check_output([str(tool),'--version'],text=True).strip(),'new_author_complete_sources':5,'fresh_missing_library_complete_sources':len(fresh),'public_author_declarations':sum(len(byfile[str(p.relative_to(root))]) for p in sources),'public_fresh_library_declarations':len(public)-sum(len(byfile[str(p.relative_to(root))]) for p in sources),'all_public_queries':len(public),'axioms':axioms,'runs':runs,'header_source_count':header_count,'reused_independent_research_objects':len(research),'reused_provisional_round6_objects':len(provisional),'selected_old_artifacts':len(old),'overlay_link_count':len(links),'old_artifacts_unchanged':old_unchanged,'source_config_controls_unchanged':before==after,'frozen_earlier_artifact_count':len(frozen),'earlier_artifacts_unchanged':unchanged_old(),'forbidden_tokens':forbidden,'unresolved_imports':sorted(unresolved),'missing_objects':missing,'source_patches':[],'common_regular_value_proved':True,'actual_W_frontier_formulas_proved':True,'actual_five_StepControl_conditions_retained':True,'adapted_ambient_face_charts_proved':True,'global_frontier_chartedSpace_instance_assembled':False,'proper_Morse_handle_structure_proved':False,'full_original_theorem_proved':False,'submitted':False}
(ev/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k] for k in ['status','new_author_complete_sources','fresh_missing_library_complete_sources','all_public_queries','axioms','earlier_artifacts_unchanged']},indent=2),flush=True)
raise SystemExit(0 if passed else 1)
