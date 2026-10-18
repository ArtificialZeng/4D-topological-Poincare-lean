"""Independent round8 fresh own4/all-public check; accepted old caches reused read-only."""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
w=Path(__file__).resolve().parent;root=w.parents[2];a=root/'research/parallel_codex/proper_recognition/round8';ev=w/'evidence';obj=ev/'objects'
conf=json.loads((ev/'environment.json').read_text());env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=conf['LEAN_PATH'];tool=Path(conf['tool'])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rel=lambda p:str(p.relative_to(root))
def save(n,x):(ev/n).write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def status(n,**kw):print(n,kw,flush=True);save('status.json',{'stage':n,'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),**kw})
modules_new=['FrontierSliceCharts','CappedFrontierManifold','CompactFrontierNeighborhoods','StrongRegularFrontierEnds'];sources=[a/(n+'.lean') for n in modules_new]
parser_path=root/'research/build435stable/verify-current.py';sp=importlib.util.spec_from_file_location('readonly_header_parser',parser_path);parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser);clean=parser.without_comments
search=list(map(Path,conf['source_search_paths']));modules={};visiting=set()
def source(n):
 p=Path(*n.split('.')).with_suffix('.lean');q=next((d/p for d in search if (d/p).is_file()),None)
 if q is None:raise RuntimeError('missing source '+n)
 return q.resolve()
def headers(p):
 body=clean(p.read_text());lines=body.splitlines();out=[]
 if not any(l.strip()=='prelude' for l in lines[:20]):out=['Init']
 for raw in lines:
  l=raw.strip()
  if not l or l in ['module','prelude']:continue
  m=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  out+=m[1].split()
 return list(dict.fromkeys(out))
def visit(n):
 if n in modules:return
 assert n not in visiting,n;visiting.add(n);p=source(n)
 for dep in headers(p):visit(dep)
 modules[n]=p;visiting.remove(n)
status('resolving-header-closure');visit('StrongRegularFrontierEnds');assert all(n in modules for n in modules_new)
# Source scan plus later kernel-environment ownership inventory.
pat=re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected|unsafe)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)')
public=[];private=[];inventory={};forbidden=[]
for p in sources:
 stack=[];rows=[];body=clean(p.read_text())
 forbidden += [{'source':rel(p),'token':t} for t in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',body)]
 for lineno,raw in enumerate(body.splitlines(),1):
  l=raw.strip()
  if m:=re.match(r'namespace\s+(\S+)',l):stack.append(('namespace',m[1]));continue
  if re.match(r'(?:(?:noncomputable|public)\s+)?section(?:\s|$)',l):stack.append(('section',''));continue
  if re.match(r'end(?:\s|$)',l):
   if stack:stack.pop()
   continue
  if not (m:=pat.match(l)):continue
  n=m['name'];n=n[len('_root_.'):] if n.startswith('_root_.') else '.'.join([v for k,v in stack if k=='namespace']+[n]);d={'name':n,'kind':m['kind'],'private':bool(m['private']),'line':lineno};rows.append(d);(private if d['private'] else public).append(n)
 inventory[rel(p)]=rows
save('declarations.json',inventory);assert len(public)==len(set(public))==17
# Match every reused research module to accepted independent whole-source evidence.
peer7=w.parent/'regular_ends_round7_peer_review';peer6=w.parent/'smooth_barriers_peer_review';strong=w.parent/'proper_strong_end_control_peer_review'
v7=json.loads((peer7/'evidence/verification.json').read_text());v6=json.loads((peer6/'evidence/verification.json').read_text());vs=json.loads((strong/'evidence/verification.json').read_text());assert v7['pass'] and v6['pass'] and vs['pass'];assert all((d/'REPORT.md').is_file() for d in [peer7,peer6,strong])
known={r['module']:r for r in json.loads((peer7/'evidence/reviewed-research-provenance.json').read_text())['objects']}
for n,r in json.loads((strong/'evidence/cache-reuse.json').read_text()).items():
 if 'independent_evidence' in r:known[n]={'source':r['source'],'source_sha256':r['source_sha256'],'object':r['path'],'object_sha256':r['sha256'],'original_peer_verification':r['independent_evidence']}
for d,v in [(peer7,v7),(peer6,v6),(strong,vs)]:
 hashes_path=d/'evidence/fresh-object-hashes.json';hs=json.loads(hashes_path.read_text()) if hashes_path.exists() else {}
 for run in v['runs']:
  if run.get('exit_code')!=0 or '-o' not in run.get('command',[]):continue
  cmd=run['command'];o=Path(cmd[cmd.index('-o')+1]);s=next((Path(a) for a in cmd if a.endswith('.lean')),None)
  if s is None:continue
  module='.'.join(s.relative_to(root/'stable435/differential-geometry').with_suffix('').parts) if s.is_relative_to(root/'stable435/differential-geometry') else '.'.join(s.relative_to(root/'stable435/formal/.lake/packages/mathlib').with_suffix('').parts) if s.is_relative_to(root/'stable435/formal/.lake/packages/mathlib') else s.stem
  known[module]={'source':rel(s),'source_sha256':v['sources'][rel(s)],'object':rel(o),'object_sha256':run.get('object_sha256',hs.get(rel(o))),'original_peer_verification':rel(d/'evidence/verification.json'),'whole_source_command':cmd,'historic_object_hash_available':bool(run.get('object_sha256',hs.get(rel(o))))}
cache={};old={};links=[];reviewcontrols=set();research={}
status('freezing-selected-cache-and-sources',modules=len(modules))
for n,s in modules.items():
 if n in modules_new:continue
 p=Path(*n.split('.')).with_suffix('.olean');o=next((Path(d)/p for d in env['LEAN_PATH'].split(':') if (Path(d)/p).is_file()),None)
 if o is None:raise RuntimeError('missing object '+n)
 o=o.resolve();r={'source':rel(s),'source_sha256':sha(s),'object':rel(o),'object_sha256':sha(o)}
 if str(o).startswith(str(root/'research')):
  assert '_peer_review/evidence/objects/' in str(o),('Non-independent research cache',n,o)
  assert n in known,('Missing review provenance',n)
  k=known[n];assert k['source']==rel(s) and k['source_sha256']==sha(s) and k['object']==rel(o),(n,k,r)
  if k['object_sha256'] is not None:assert k['object_sha256']==sha(o),(n,'historical object hash mismatch')
  rp=root/k['original_peer_verification'];rv=json.loads(rp.read_text());assert rv.get('pass') or rv.get('status')=='PASS';reviewcontrols.add(rp);report=rp.parent.parent/'REPORT.md';assert report.exists();reviewcontrols.add(report)
  r['independent_review']=k;research[n]=r
 else:r['provenance']='Existing pinned library cache, not freshly rebuilt in round8'
 cache[n]=r
 for artifact in [o]+list(o.parent.glob(o.name+'.*'))+list(o.parent.glob(o.stem+'.ir*')):
  if artifact.is_file():old[rel(artifact)]=sha(artifact)
for p in obj.rglob('*'):
 if p.is_symlink():
  q=p.resolve();h=sha(q);old[rel(q)]=h;links.append({'link':str(p.relative_to(w)),'target':rel(q),'sha256':h})
save('cache-reuse.json',cache);save('research-cache-provenance.json',research);save('namespace-overlay-links.json',links);save('selected-old-artifact-hashes-before.json',old)
# Freeze prior worker outputs, including round7 owned sources/objects/evidence.
frozen_path=a/'frozen-earlier-artifacts.json'
frozen=json.loads(frozen_path.read_text())
assert all(sha(a.parent/n)==h for n,h in frozen.items())
author_final_path=a/'FINAL_ARTIFACT_FREEZE.json'
author_final=json.loads(author_final_path.read_text())
assert author_final['status']=='AUTHOR_PASS'
assert all(sha(a/n)==h for n,h in author_final['files'].items())
source_expected=json.loads((a/'source-freeze.json').read_text())
assert all(sha(root/n)==h for n,h in source_expected.items())
for directory in env['LEAN_PATH'].split(':')[1:]:
 assert Path(directory).resolve()!= (a/'objects').resolve()
 assert all(not (Path(directory)/(n+'.olean')).exists() for n in modules_new), ('own fallback',directory)
for n in modules_new: assert not (obj/(n+'.olean')).exists(),('own object not fresh',n)
headers_before={rel(p):sha(p) for p in set(modules.values())}
controls={a.parent/'run-state-round7.json',a/'evidence/preexisting-launcher-artifact-drift.json',Path(__file__),a/'build.py',a/'build_deps.py',parser_path,tool,ev/'environment.json',frozen_path,peer7/'REPORT.md',peer7/'evidence/verification.json',peer7/'evidence/reviewed-research-provenance.json',peer7/'evidence/fresh-object-hashes.json',peer6/'REPORT.md',peer6/'evidence/verification.json',strong/'REPORT.md',strong/'evidence/verification.json',strong/'evidence/cache-reuse.json'}|reviewcontrols
controls.update({author_final_path,a/'source-freeze.json',a/'HANDOFF.md',a/'evidence/verification.json',a/'evidence/pre-final-check-summary.json'})
controls.update(a/n for n in author_final['files'])
for d in [root/'stable435/formal',root/'stable435/differential-geometry']+list((root/'stable435/formal/.lake/packages').iterdir()):
 if d.is_dir():
  controls.update(d/n for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain'] if (d/n).is_file())
controls_before={rel(p):sha(p) for p in controls};save('real-header-source-hashes-before.json',headers_before);save('config-controls-hashes-before.json',controls_before)
freeze={rel(p):sha(p) for p in sources};(w/'source-freeze.json').write_text(json.dumps(freeze,indent=2)+'\n')
runs=[]
def run(stage,p,out=None):
 cmd=[str(tool),'--root='+str(p.parent),str(p)];cmd+=['-o',str(out)] if out else []
 start=time.monotonic();r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True);text=r.stdout+r.stderr;log=ev/(stage+'.log');log.write_text(text)
 rec={'stage':stage,'source':rel(p),'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(text.encode()),'warnings':text.count('warning:'),'seconds':round(time.monotonic()-start,3),'log':rel(log),'source_sha256':sha(p)}
 if out and r.returncode==0:rec.update({'object':rel(out),'object_sha256':sha(out)})
 runs.append(rec);save('runs.json',runs);status('compiled',module=stage,exit=r.returncode,diagnostic_bytes=rec['diagnostic_bytes'])
 if r.returncode:print(text,flush=True);raise SystemExit(r.returncode)
 return text
for p in sources:run(p.stem,p,obj/(p.stem+'.olean'))
probe=ev/'DeclarationInventory.lean';probe.write_text('import StrongRegularFrontierEnds\n\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let targets : Array Name := #['+', '.join('`'+n for n in modules_new)+']\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m then\n        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
actual=[];allactual=[]
for l in run('DeclarationInventory',probe).splitlines():
 if l.startswith('DECL\t'):
  _,m,n,internal,pr=l.split('\t');d={'module':m,'name':n,'internal':internal=='true','private':pr=='true'};allactual.append(d)
  if not d['internal'] and not d['private']:actual.append(n)
save('compiled-module-declarations.json',allactual);generated=sorted(set(actual)-set(public));assert not set(public)-set(actual)
queries=public+generated;audit=ev/'AxiomAudit.lean';audit.write_text('import StrongRegularFrontierEnds\n\n'+''.join('#print axioms '+n+'\n' for n in queries));log=run('AxiomAudit',audit)
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M);axioms=sorted({x.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for x in a.split(',') if x.strip()})
save('generated-public-census.json',{'source_scanned':public,'compiled_public':sorted(actual),'extra_generated':generated,'missing_source_public':sorted(set(public)-set(actual))})
status('rechecking-frozen-inputs',queries=len(queries))
headers_after={p:sha(root/p) for p in headers_before};controls_after={p:sha(root/p) for p in controls_before};old_after={p:sha(root/p) for p in old};earlier_unchanged=all(sha(a.parent/n)==h for n,h in frozen.items());save('real-header-source-hashes-after.json',headers_after);save('config-controls-hashes-after.json',controls_after);save('selected-old-artifact-hashes-after.json',old_after)
save('new-object-hashes.json',{rel(p):sha(p) for p in sorted(obj.rglob('*')) if p.is_file() and not p.is_symlink()});save('source-object-provenance.json',{'new_complete_sources':runs[:4],'reused_research_objects':research,'reused_library_objects':'cache-reuse.json','new_missing_dependencies_built':[],'ported_sources':[],'patches':[]})
unchanged=headers_before==headers_after and controls_before==controls_after and old==old_after and earlier_unchanged
passed=len(runs)==6 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:4]) and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and not forbidden and unchanged and all(sha(root/p)==h for p,h in freeze.items())
result={'pass':passed,'status':'PASS' if passed else 'FAIL','source_count':len(sources),'public_count':len(queries),'source_scanned_public_count':len(public),'generated_public':generated,'private_helpers_count':len(private),'all_public_queries':queries,'axioms':axioms,'runs':runs,'toolchain':subprocess.check_output([str(tool),'--version'],text=True).strip(),'real_header_source_count':len(set(modules.values())),'implicit_Init_included':'Init' in modules,'selected_old_artifact_count':len(old),'overlay_link_count':len(links),'reused_independent_research_objects':len(research),'provisional_author_objects':0,'round6_and_round7_independent_objects_only':True,'frozen_earlier_artifact_count':len(frozen),'earlier_artifacts_unchanged':earlier_unchanged,'hashes_unchanged':unchanged,'forbidden_tokens':forbidden,'new_library_dependencies_built':0,'source_patches':[],'sources':freeze,'author_final_artifacts_unchanged':all(sha(a/n)==h for n,h in author_final['files'].items()),'author_round8_object_fallbacks':[],'literal_existing_frontier_topology':True,'global_frontier_chartedSpace_isManifold_proved':True,'native_boundary_exact_two_height_slices':True,'smooth_ambient_inclusion_injective_differential_closed_proper':True,'same_original_U_W_E_R_S_retained':True,'all_five_controls_retained':True,'smoothing_proved':False,'global_proper_Morse_function_proved':False,'handle_cancellation_proved':False,'proper_product_proved':False,'full_original_theorem_proved':False,'submitted':False,'scope':'Independent semantic review and fresh whole-source check of four new B8 modules. No author B8 proof object is in the loader path. Accepted prior peer objects and pinned reference/package objects reused read-only; not a full transitive rebuild.','utc':datetime.datetime.now(datetime.timezone.utc).isoformat()};save('verification.json',result);status(result['status'],sources=len(sources),public=len(queries),axioms=axioms,unchanged=unchanged);raise SystemExit(0 if passed else 1)
