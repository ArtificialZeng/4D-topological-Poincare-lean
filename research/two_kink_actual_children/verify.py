from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,time
work=Path(__file__).resolve().parent;peer=work/'evidence';peer.mkdir(exist_ok=True);root=work.parents[1];project=root/'stable435/formal';tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin';obj=peer/'objects';obj.mkdir(exist_ok=True)
spec=importlib.util.spec_from_file_location('commentparser',root/'research/build435stable/verify-current.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
expected=json.loads((work/'source-freeze.json').read_text())['sources'];sources=[root/p for p in expected];(peer/'freeze-input.json').write_text(json.dumps(expected,indent=2)+'\n')
shortdirs=[work,root/'research/two_kink_based_tube_generators',root/'research/two_kink_fundamental_group',root/'research/two_kink_tube_generators']
search=shortdirs+[project,root/'stable435/differential-geometry',project/'.lake/packages/mathlib']+sorted(p for p in (project/'.lake/packages').iterdir() if p.is_dir() and p.name!='mathlib')+[root/'toolchains/lean-4.35.0-darwin_aarch64/src/lean',root/'toolchains/lean-4.35.0-darwin_aarch64/src/lean/lake']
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
independent_header_dependency_count=len(seen)
for folder in [project,root/'stable435/differential-geometry']+sorted(p for p in (project/'.lake/packages').iterdir() if p.is_dir()):
 for config in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (folder/config).is_file():seen.add((folder/config).resolve())
dependency_snapshots={}
for folder in shortdirs[1:]:
 snapshots=folder/'evidence/hashes-after.json'
 if not snapshots.is_file():snapshots=folder/'evidence/source-hashes-after.json'
 for name,freeze in json.loads(snapshots.read_text()).items():
  path=(root/name).resolve()
  assert hashlib.sha256(path.read_bytes()).hexdigest()==freeze, 'Frozen dependency changed: '+name
  seen.add(path)
  dependency_snapshots[name]=freeze
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def hashes():return {str(p.relative_to(root)):sha(p) for p in sorted(seen)}
before=hashes();(peer/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n');assert all(before[k]==v for k,v in expected.items()),'Frozen source mismatch'
declarations=[];byfile={}
for p in sources:
 ns='';local=[]
 for ln,line in enumerate(m.without_comments(p.read_text()).splitlines(),1):
  if a:=re.match(r'namespace (\S+)',line):ns=a[1]
  if a:=re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)',line):
   entry={'name':ns+'.'+a[1],'source':str(p.relative_to(root)),'line':ln};declarations.append(entry);local.append(entry['name'])
 byfile[p.name]=local
assert len(declarations)==26
(peer/'declarations.json').write_text(json.dumps(declarations,indent=2)+'\n');queries=peer/'AxiomAudit.lean';queries.write_text('import TwoKinkChildrenKills\n\n'+'\n'.join('#print axioms '+d['name'] for d in declarations)+'\n')
env=os.environ.copy();env['PATH']=str(tool)+':'+env['PATH'];base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip();env['LEAN_PATH']=':'.join([str(obj),str(root/'research/two_kink_based_tube_generators/evidence/objects'),str(root/'research/two_kink_fundamental_group/evidence/objects'),str(root/'research/two_kink_tube_generators/evidence/objects')]+list(map(str,shortdirs))+[base]);(peer/'environment.json').write_text(json.dumps({'cwd':str(project),'LEAN_PATH':env['LEAN_PATH'],'toolchain':str(tool),'source_search_paths':list(map(str,search))},indent=2)+'\n')
runs=[]
for p in sources+[queries]:
 n=p.stem if p!=queries else 'all-public-axioms';cmd=[str(tool/'lean'),'--root='+str(p.parent),str(p)]
 if p in sources:cmd+=['-o',str(obj/(p.stem+'.olean'))]
 t=time.monotonic();q=subprocess.run(cmd,cwd=project,env=env,text=True,capture_output=True);log=q.stdout+q.stderr;(peer/(n+'.log')).write_text(log);runs.append({'stage':n,'command':cmd,'exit_code':q.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:'),'seconds':round(time.monotonic()-t,3)});print(n,q.returncode,flush=True)
 if q.returncode:print(log);break
log=(peer/'all-public-axioms.log').read_text() if (peer/'all-public-axioms.log').exists() else '';axs=sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in b.split(',') if a.strip()});querynames=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
forbidden=[{'source':str(p.relative_to(root)),'token':a} for p in sources for a in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',m.without_comments(p.read_text()))]
after=hashes();(peer/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n');passed=len(runs)==3 and all(a['exit_code']==0 and a['warnings']==0 for a in runs) and all(a['diagnostic_bytes']==0 for a in runs[:-1]) and querynames==[d['name'] for d in declarations] and not forbidden and set(axs)<={'propext','Classical.choice','Quot.sound'} and before==after and not unresolved
result={'author':'supported_avoidance; actual simultaneous two-child attachment and full parent pi1 killing','official_toolchain':subprocess.check_output([str(tool/'lean'),'--version'],env=env,text=True).strip(),'sources':expected,'source_count':len(sources),'all_public_queries':len(querynames),'public_counts_by_file':{k:len(v) for k,v in byfile.items()},'axioms':axs,'forbidden_tokens':forbidden,'transitive_source_hash_count':len(before),'independent_header_dependency_count':independent_header_dependency_count,'unresolved_imports':sorted(unresolved),'hashes_unchanged':before==after,'freeze_matches':all(after[k]==v for k,v in expected.items()),'dependency_snapshot_hash_count':len(dependency_snapshots),'frozen_dependencies_match':all(after[k]==v for k,v in dependency_snapshots.items()),'runs':runs,'pass':passed,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()};(peer/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k] for k in ['source_count','all_public_queries','axioms','transitive_source_hash_count','unresolved_imports','hashes_unchanged','pass']},indent=2));raise SystemExit(0 if passed else 1)
