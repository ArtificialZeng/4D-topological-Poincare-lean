from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,time
work=Path(__file__).resolve().parent;root=work.parents[1];ev=work/'evidence';ev.mkdir(exist_ok=True);obj=ev/'objects';obj.mkdir(exist_ok=True)
project=root/'stable435/formal';tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin';old=root/'research/finite_kink_fundamental_group';oldpeer=root/'research/finite_kink_fundamental_group_peer_review';circles=root/'research/finite_kink_tube_generators'
spec=importlib.util.spec_from_file_location('commentparser',root/'research/build435stable/verify-current.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
sources=[work/(n+'.lean') for n in ['FinitePinchedRecursion','FinitePinchedGenerators','FinitePositiveGenerators']];circle=circles/'FiniteKinkCoreCircles.lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=json.loads((work/'source-freeze.json').read_text());expected=freeze['sources'];manifest_sha=sha(work/'source-freeze.json')
old_review=json.loads((oldpeer/'evidence/verification.json').read_text());assert old_review['pass'] and old_review['all_public_queries']==108
assert all(sha(root/p)==v for p,v in old_review['sources'].items());(ev/'dependency-peer-review.json').write_text(json.dumps(old_review,indent=2)+'\n')
circlefreeze=json.loads((circles/'source-freeze.json').read_text())['sources'];assert sha(circle)==circlefreeze[str(circle.relative_to(root))]
search=[work,old,circles,project,root/'stable435/differential-geometry',project/'.lake/packages/mathlib']+sorted(p for p in (project/'.lake/packages').iterdir() if p.is_dir() and p.name!='mathlib')+[tool.parent/'src/lean',tool.parent/'src/lean/lake']
seen=set();unresolved=set()
def visit(p):
 p=p.resolve()
 if p in seen:return
 seen.add(p)
 for line in m.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line in ['module','prelude']:continue
  a=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not a:break
  for mod in a[1].split():
   rel=Path(*mod.split('.')).with_suffix('.lean');found=next((base/rel for base in search if (base/rel).is_file()),None)
   if found:visit(found)
   else:unresolved.add(mod)
for p in sources:visit(p)
header_count=len(seen)
for folder in [project,root/'stable435/differential-geometry']+sorted(p for p in (project/'.lake/packages').iterdir() if p.is_dir()):
 for config in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (folder/config).is_file():seen.add((folder/config).resolve())
def hashes():return {str(p.relative_to(root)):sha(p) for p in sorted(seen)}
before=hashes();(ev/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n');assert all(before[k]==v for k,v in expected.items())
def decls(files):
 out=[];counts={}
 for p in files:
  ns='';local=[]
  for ln,line in enumerate(m.without_comments(p.read_text()).splitlines(),1):
   if a:=re.match(r'^\s*namespace\s+(\S+)',line):ns=a[1]
   if a:=re.match(r'^\s*(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)',line):
    e={'name':ns+'.'+a[1],'source':str(p.relative_to(root)),'line':ln};out.append(e);local.append(e)
  counts[p.name]=len(local)
 return out,counts
declarations,counts=decls(sources);dependencies,depcounts=decls([circle]);assert len(declarations)==66 and len(dependencies)==15
(ev/'declarations.json').write_text(json.dumps(declarations,indent=2)+'\n');(ev/'dependency-declarations.json').write_text(json.dumps(dependencies,indent=2)+'\n')
queries=ev/'AxiomAudit.lean';queries.write_text('import FinitePositiveGenerators\n\n'+'\n'.join('#print axioms '+d['name'] for d in declarations)+'\n')
depqueries=ev/'DependencyAxiomAudit.lean';depqueries.write_text('import FiniteKinkCoreCircles\n\n'+'\n'.join('#print axioms '+d['name'] for d in dependencies)+'\n')
env=os.environ.copy();env['PATH']=str(tool)+':'+env['PATH'];base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip();env['LEAN_PATH']=':'.join([str(obj),str(oldpeer/'objects'),str(work),str(old),str(circles),base]);(ev/'environment.json').write_text(json.dumps({'cwd':str(project),'LEAN_PATH':env['LEAN_PATH'],'toolchain':str(tool),'source_search_paths':list(map(str,search))},indent=2)+'\n')
runs=[]
for p in [circle]+sources+[depqueries,queries]:
 stage=p.stem;cmd=[str(tool/'lean'),'--root='+str(p.parent),str(p)]
 if p in sources or p==circle:cmd+=['-o',str(obj/(p.stem+'.olean'))]
 t=time.monotonic();q=subprocess.run(cmd,cwd=project,env=env,text=True,capture_output=True);log=q.stdout+q.stderr;(ev/(stage+'.log')).write_text(log);runs.append({'stage':stage,'command':cmd,'exit_code':q.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:'),'seconds':round(time.monotonic()-t,3)});print(stage,q.returncode,flush=True)
 if q.returncode:print(log);break
logs={p.stem:(ev/(p.stem+'.log')).read_text() if (ev/(p.stem+'.log')).exists() else '' for p in [queries,depqueries]}
qn=lambda log:re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axs=sorted({a.strip() for log in logs.values() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in b.split(',') if a.strip()})
forbidden=[{'source':str(p.relative_to(root)),'token':a} for p in sources+[circle] for a in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',m.without_comments(p.read_text()))]
after=hashes();(ev/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n');passed=len(runs)==6 and all(a['exit_code']==0 and a['warnings']==0 for a in runs) and all(a['diagnostic_bytes']==0 for a in runs[:4]) and qn(logs[queries.stem])==[d['name'] for d in declarations] and qn(logs[depqueries.stem])==[d['name'] for d in dependencies] and not forbidden and set(axs)<={'propext','Classical.choice','Quot.sound'} and before==after and not unresolved and sha(work/'source-freeze.json')==manifest_sha
result={'author':'geometry_replacement; actual finite van Kampen recursion and based positive canonical generators','official_toolchain':subprocess.check_output([str(tool/'lean'),'--version'],env=env,text=True).strip(),'sources':{str(p.relative_to(root)):after[str(p.relative_to(root))] for p in sources},'source_count':len(sources),'fresh_objects':str(obj.relative_to(root)),'manifest_sha256':manifest_sha,'freeze_matches':all(after[k]==v for k,v in expected.items()),'all_public_queries':len(qn(logs[queries.stem])),'public_counts_by_file':counts,'additional_dependency_sources':{str(circle.relative_to(root)):after[str(circle.relative_to(root))]},'dependency_public_queries':len(qn(logs[depqueries.stem])),'dependency_peer':'research/finite_kink_fundamental_group_peer_review/evidence/verification.json','dependency_peer_public_queries':108,'axioms':axs,'forbidden_tokens':forbidden,'actual_import_header_sources':header_count,'transitive_source_hash_count':len(before),'unresolved_imports':sorted(unresolved),'hashes_unchanged':before==after,'runs':runs,'pass':passed,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()};(ev/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k] for k in ['source_count','all_public_queries','dependency_public_queries','axioms','transitive_source_hash_count','hashes_unchanged','pass']},indent=2));raise SystemExit(0 if passed else 1)
