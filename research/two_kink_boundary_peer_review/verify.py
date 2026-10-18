from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,time
peer=Path(__file__).resolve().parent;root=peer.parents[1];project=root/'stable435/formal';tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin';obj=peer/'objects';obj.mkdir(exist_ok=True)
spec=importlib.util.spec_from_file_location('commentparser',root/'research/build435stable/verify-current.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
expected=json.loads((peer/'freeze-input.json').read_text());sources=[root/p for p in expected]
shortdirs=[root/'research/two_kink_boundary',root/'research/two_kink_atlas',root/'research/two_kink_ports']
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
author_snapshot={}
for d in shortdirs:
 snap=json.loads((d/'evidence/source-hashes-after.json').read_text())
 for k,v in snap.items():
  if k in author_snapshot:assert author_snapshot[k]==v,'Author freeze snapshots disagree'
  author_snapshot[k]=v
seen.update((root/p).resolve() for p in author_snapshot)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def hashes():return {str(p.relative_to(root)):sha(p) for p in sorted(seen)}
before=hashes();(peer/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n');assert all(before[k]==v for k,v in expected.items()),'Frozen source mismatch'
assert all(before[k]==v for k,v in author_snapshot.items()),'Frozen author dependency changed'
declarations=[];byfile={}
for p in sources:
 ns='';local=[]
 for ln,line in enumerate(m.without_comments(p.read_text()).splitlines(),1):
  if a:=re.match(r'namespace (\S+)',line):ns=a[1]
  if a:=re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)',line):
   entry={'name':ns+'.'+a[1],'source':str(p.relative_to(root)),'line':ln};declarations.append(entry);local.append(entry['name'])
 byfile[p.name]=local
assert len(declarations)==42
(peer/'declarations.json').write_text(json.dumps(declarations,indent=2)+'\n');queries=peer/'AxiomAudit.lean';queries.write_text('import TwoKinkBoundaryAtlas\n\n'+'\n'.join('#print axioms '+d['name'] for d in declarations)+'\n')
env=os.environ.copy();env['PATH']=str(tool)+':'+env['PATH'];base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip();env['LEAN_PATH']=':'.join([str(obj),str(root/'research/two_kink_atlas_peer_review/objects')]+list(map(str,shortdirs))+[base]);(peer/'environment.json').write_text(json.dumps({'cwd':str(project),'LEAN_PATH':env['LEAN_PATH'],'toolchain':str(tool),'source_search_paths':list(map(str,search))},indent=2)+'\n')
runs=[]
for p in sources+[queries]:
 n=p.stem if p!=queries else 'all-public-axioms';cmd=[str(tool/'lean'),'--root='+str(p.parent),str(p)]
 if p in sources:cmd+=['-o',str(obj/(p.stem+'.olean'))]
 t=time.monotonic();q=subprocess.run(cmd,cwd=project,env=env,text=True,capture_output=True);log=q.stdout+q.stderr;(peer/(n+'.log')).write_text(log);runs.append({'stage':n,'command':cmd,'exit_code':q.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:'),'seconds':round(time.monotonic()-t,3)});print(n,q.returncode,flush=True)
 if q.returncode:print(log);break
log=(peer/'all-public-axioms.log').read_text() if (peer/'all-public-axioms.log').exists() else '';axs=sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in b.split(',') if a.strip()});querynames=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
forbidden=[{'source':str(p.relative_to(root)),'token':a} for p in sources for a in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',m.without_comments(p.read_text()))]
after=hashes();(peer/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n');passed=len(runs)==5 and all(a['exit_code']==0 and a['warnings']==0 for a in runs) and all(a['diagnostic_bytes']==0 for a in runs[:-1]) and querynames==[d['name'] for d in declarations] and not forbidden and set(axs)<={'propext','Classical.choice','Quot.sound'} and before==after and not unresolved
result={'reviewer':'independent supported_avoidance peer review; no authorship or editing of these four sources','official_toolchain':subprocess.check_output([str(tool/'lean'),'--version'],env=env,text=True).strip(),'sources':expected,'source_count':len(sources),'all_public_queries':len(querynames),'public_counts_by_file':{k:len(v) for k,v in byfile.items()},'axioms':axs,'forbidden_tokens':forbidden,'transitive_source_hash_count':len(before),'independent_header_dependency_count':independent_header_dependency_count,'author_snapshot_union_count':len(author_snapshot),'unresolved_imports':sorted(unresolved),'hashes_unchanged':before==after,'freeze_matches':all(after[k]==v for k,v in expected.items()),'runs':runs,'pass':passed,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()};(peer/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k] for k in ['source_count','all_public_queries','axioms','transitive_source_hash_count','unresolved_imports','hashes_unchanged','pass']},indent=2));raise SystemExit(0 if passed else 1)
