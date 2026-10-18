from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,time
peer=Path(__file__).resolve().parent;root=peer.parents[1];work=root/'research/finite_kink_retraction'; graph=root/'research/finite_kink_core_graph'; graphpeer=root/'research/finite_kink_core_graph_peer_review'; core=root/'research/finite_kink_core'; corepeer=root/'research/finite_kink_core_peer_review';ev=peer/'evidence';ev.mkdir(exist_ok=True);obj=peer/'objects';obj.mkdir(exist_ok=True)
project=root/'stable435/formal';tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin'
spec=importlib.util.spec_from_file_location('commentparser',root/'research/build435stable/verify-current.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
sources=[work/(n+'.lean') for n in ['FiniteKinkRetraction','FiniteKinkCoreRange','FiniteKinkHomotopyType']]
freeze=json.loads((work/'source-freeze.json').read_text());expected=freeze['sources']
assert freeze['all_public_queries']==28
(ev/'freeze-input.json').write_text(json.dumps(freeze,indent=2)+'\n')
search=[work,core,graph,project,root/'stable435/differential-geometry',project/'.lake/packages/mathlib']+sorted(p for p in (project/'.lake/packages').iterdir() if p.is_dir() and p.name!='mathlib')+[tool.parent/'src/lean',tool.parent/'src/lean/lake']
seen=set();unresolved=set()
def visit(p):
 p=p.resolve()
 if p in seen:return
 seen.add(p)
 for line in m.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line in ['module','prelude']:continue
  match=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not match:break
  for mod in match[1].split():
   rel=Path(*mod.split('.')).with_suffix('.lean');found=next((base/rel for base in search if (base/rel).is_file()),None)
   if found:visit(found)
   else:unresolved.add(mod)
for p in sources:visit(p)
header_count=len(seen)
for folder in [project,root/'stable435/differential-geometry']+sorted(p for p in (project/'.lake/packages').iterdir() if p.is_dir()):
 for config in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (folder/config).is_file():seen.add((folder/config).resolve())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def hashes():return {str(p.relative_to(root)):sha(p) for p in sorted(seen)}
before=hashes();(ev/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
assert all(before[k]==v for k,v in expected.items()),'Frozen source mismatch'
author_snapshot=json.loads((work/'evidence/hashes-after.json').read_text())
assert before==author_snapshot,'Actual complete import-header source closure differs from author freeze'
initial_manifest_sha=sha(work/'source-freeze.json')
core_review=json.loads((corepeer/'evidence/verification.json').read_text()); assert core_review['pass']
assert all(before[k]==v for k,v in core_review['sources'].items())
graph_review=json.loads((graphpeer/'evidence/verification.json').read_text()); assert graph_review['pass']
assert all(before[k]==v for k,v in graph_review['sources'].items())
(ev/'dependency-reviews.json').write_text(json.dumps({'core':core_review,'graph':graph_review},indent=2)+'\n')
declarations=[];byfile={}
for p in sources:
 ns='';local=[]
 for ln,line in enumerate(m.without_comments(p.read_text()).splitlines(),1):
  if a:=re.match(r'namespace (\S+)',line):ns=a[1]
  if a:=re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)',line):
   entry={'name':ns+'.'+a[1],'source':str(p.relative_to(root)),'line':ln};declarations.append(entry);local.append(entry['name'])
 byfile[p.name]=local
(ev/'declarations.json').write_text(json.dumps(declarations,indent=2)+'\n');assert len(declarations)==28
queries=ev/'AxiomAudit.lean';queries.write_text('import FiniteKinkHomotopyType\n\n'+'\n'.join('#print axioms '+d['name'] for d in declarations)+'\n')
env=os.environ.copy();env['PATH']=str(tool)+':'+env['PATH'];base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip();env['LEAN_PATH']=':'.join([str(obj),str(graphpeer/'objects'),str(corepeer/'objects'),str(work),str(core),str(graph),base]);(ev/'environment.json').write_text(json.dumps({'cwd':str(project),'LEAN_PATH':env['LEAN_PATH'],'toolchain':str(tool),'source_search_paths':list(map(str,search))},indent=2)+'\n')
runs=[]
for p in sources+[queries]:
 n=p.stem if p!=queries else 'all-public-axioms';cmd=[str(tool/'lean'),'--root='+str(work if p in sources else ev),str(p)]
 if p in sources:cmd+=['-o',str(obj/(p.stem+'.olean'))]
 t=time.monotonic();q=subprocess.run(cmd,cwd=project,env=env,text=True,capture_output=True);log=q.stdout+q.stderr;(ev/(n+'.log')).write_text(log);runs.append({'stage':n,'command':cmd,'exit_code':q.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:'),'seconds':round(time.monotonic()-t,3)});print(n,q.returncode,flush=True)
 if q.returncode:print(log);break
log=(ev/'all-public-axioms.log').read_text() if (ev/'all-public-axioms.log').exists() else '';axs=sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in b.split(',') if a.strip()});querynames=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
forbidden=[{'source':str(p.relative_to(root)),'token':a} for p in sources for a in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',m.without_comments(p.read_text()))]
after=hashes();(ev/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n');passed=len(runs)==len(sources)+1 and all(a['exit_code']==0 and a['warnings']==0 for a in runs) and all(a['diagnostic_bytes']==0 for a in runs[:-1]) and querynames==[d['name'] for d in declarations] and not forbidden and set(axs)<={'propext','Classical.choice','Quot.sound'} and before==after and not unresolved and all(after[k]==v for k,v in expected.items()) and sha(work/'source-freeze.json')==initial_manifest_sha
result={'reviewer':'Independent geometry_replacement peer review; no authorship or source edits','official_toolchain':subprocess.check_output([str(tool/'lean'),'--version'],env=env,text=True).strip(),'sources':{str(p.relative_to(root)):after[str(p.relative_to(root))] for p in sources},'source_count':len(sources),'independent_objects':str(obj.relative_to(root)),'dependency_independent_objects':[str((corepeer/'objects').relative_to(root)),str((graphpeer/'objects').relative_to(root))],'freeze_matches':all(after[k]==v for k,v in expected.items()),'author_closure_matches':after==author_snapshot,'manifest_sha256':initial_manifest_sha,'all_public_queries':len(querynames),'public_counts_by_file':{k:len(v) for k,v in byfile.items()},'axioms':axs,'forbidden_tokens':forbidden,'transitive_source_hash_count':len(before),'actual_import_header_sources':header_count,'unresolved_imports':sorted(unresolved),'hashes_unchanged':before==after,'runs':runs,'pass':passed,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()};(ev/'verification.json').write_text(json.dumps(result,indent=2)+'\n');(peer/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k] for k in ['source_count','all_public_queries','axioms','transitive_source_hash_count','unresolved_imports','hashes_unchanged','pass']},indent=2));raise SystemExit(0 if passed else 1)
