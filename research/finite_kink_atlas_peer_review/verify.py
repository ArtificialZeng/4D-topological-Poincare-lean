from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,time,ast
peer=Path(__file__).resolve().parent;root=peer.parents[1];project=root/'stable435/formal';tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin';obj=peer/'objects';obj.mkdir(exist_ok=True)
boundary=peer.name=='finite_kink_boundary_peer_review';batch='finite_kink_boundary' if boundary else 'finite_kink_atlas';expected_count=44 if boundary else 74;terminal='FiniteKinkBoundaryAtlas' if boundary else 'FiniteKinkAtlas'
spec=importlib.util.spec_from_file_location('commentparser',root/'research/build435stable/verify-current.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
expected=json.loads((peer/'freeze-input.json').read_text());sources=[root/p for p in expected]
shortdirs=[root/'research'/batch]+([root/'research/finite_kink_atlas'] if boundary else [])
search=shortdirs+[project,root/'stable435/differential-geometry',project/'.lake/packages/mathlib']+sorted(p for p in (project/'.lake/packages').iterdir() if p.is_dir() and p.name!='mathlib')+[tool.parent/'src/lean',tool.parent/'src/lean/lake']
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
header_count=len(seen);author_snapshot={}
for d in shortdirs:
 for k,v in json.loads((d/'evidence/source-hashes-after.json').read_text()).items():
  if k in author_snapshot:assert author_snapshot[k]==v,'Author freeze snapshots disagree'
  author_snapshot[k]=v
seen.update((root/p).resolve() for p in author_snapshot)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def hashes():return {str(p.relative_to(root)):sha(p) for p in sorted(seen)}
before=hashes();(peer/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n');assert all(before[k]==v for k,v in expected.items()),'Frozen source mismatch'
assert all(before[k]==v for k,v in author_snapshot.items()),'Frozen author dependencies changed'
upstream_peer=None
if boundary:
 up=root/'research/finite_kink_atlas_peer_review';upstream_peer=json.loads((up/'verification.json').read_text());assert upstream_peer['pass'];assert all(sha(root/k)==v for k,v in upstream_peer['sources'].items());assert all((up/'objects'/(Path(k).stem+'.olean')).is_file() for k in upstream_peer['sources']);upstream_objects={k:sha(root/k) for k in upstream_peer['fresh_object_hashes']};assert upstream_objects==upstream_peer['fresh_object_hashes']
doc=None
if not boundary:
 docfile=root/'research/finite_kink_atlas/documentation-correction.json';doc=json.loads(docfile.read_text());p=root/'research/finite_kink_atlas/FiniteKinkAtlas.lean';assert sha(p)==doc['final_sha256']
 text=(root/'research/finite_kink_atlas/verify.py').read_text();node=next(x for x in ast.parse(text).body if isinstance(x,ast.FunctionDef) and x.name=='without_comments');local={};exec(compile(ast.Module(body=[node],type_ignores=[]),'author-comment-parser','exec'),local);normalized=hashlib.sha256(re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S).encode()).hexdigest();assert normalized==doc['noncomment_sha256'];doc.update({'independently_recomputed_final_sha256':sha(p),'independently_recomputed_noncomment_sha256':normalized,'normalization':'remove complete block comments, including their internal newlines; this file has no nested comments','newline_preserving_parser_sha256':hashlib.sha256(local['without_comments'](p.read_text()).encode()).hexdigest(),'previous_source_available':False});(peer/'documentation-correction-check.json').write_text(json.dumps(doc,indent=2)+'\n')
declarations=[];byfile={}
for p in sources:
 ns='';local=[]
 for ln,line in enumerate(m.without_comments(p.read_text()).splitlines(),1):
  if a:=re.match(r'namespace (\S+)',line):ns=a[1]
  if a:=re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)',line):
   entry={'name':ns+'.'+a[1],'source':str(p.relative_to(root)),'line':ln};declarations.append(entry);local.append(entry['name'])
 byfile[p.name]=local
assert len(declarations)==expected_count
(peer/'declarations.json').write_text(json.dumps(declarations,indent=2)+'\n');ev=peer/'evidence';ev.mkdir(exist_ok=True);queries=ev/'AxiomAudit.lean';queries.write_text('import '+terminal+'\n\n'+'\n'.join('#print axioms '+d['name'] for d in declarations)+'\n')
env=os.environ.copy();env['PATH']=str(tool)+':'+env['PATH'];base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip();fresh_paths=[obj]+([root/'research/finite_kink_atlas_peer_review/objects'] if boundary else []);env['LEAN_PATH']=':'.join(list(map(str,fresh_paths))+[base]);(peer/'environment.json').write_text(json.dumps({'cwd':str(project),'LEAN_PATH':env['LEAN_PATH'],'toolchain':str(tool),'source_search_paths':list(map(str,search)),'author_research_object_directories_excluded':list(map(str,shortdirs)),'fresh_dependency_objects':list(map(str,fresh_paths))},indent=2)+'\n')
runs=[]
for p in sources+[queries]:
 n=p.stem if p!=queries else 'all-public-axioms';cmd=[str(tool/'lean'),'--root='+str(p.parent),str(p)]
 if p in sources:cmd+=['-o',str(obj/(p.stem+'.olean'))]
 t=time.monotonic();q=subprocess.run(cmd,cwd=project,env=env,text=True,capture_output=True);log=q.stdout+q.stderr;(peer/(n+'.log')).write_text(log);runs.append({'stage':n,'command':cmd,'exit_code':q.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:'),'seconds':round(time.monotonic()-t,3)});print(n,q.returncode,flush=True)
 if q.returncode:print(log);break
log=(peer/'all-public-axioms.log').read_text() if (peer/'all-public-axioms.log').exists() else '';axs=sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in b.split(',') if a.strip()});querynames=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
forbidden=[{'source':str(p.relative_to(root)),'token':a} for p in sources for a in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',m.without_comments(p.read_text()))]
after=hashes();(peer/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n');passed=len(runs)==len(sources)+1 and all(a['exit_code']==0 and a['warnings']==0 for a in runs) and all(a['diagnostic_bytes']==0 for a in runs[:-1]) and querynames==[d['name'] for d in declarations] and not forbidden and set(axs)<={'propext','Classical.choice','Quot.sound'} and before==after and not unresolved
result={'reviewer':'independent cell_stretching peer review; no authorship or edits to the four reviewed sources','official_toolchain':subprocess.check_output([str(tool/'lean'),'--version'],env=env,text=True).strip(),'sources':expected,'source_count':len(sources),'all_public_queries':len(querynames),'public_counts_by_file':{k:len(v) for k,v in byfile.items()},'axioms':axs,'forbidden_tokens':forbidden,'transitive_source_hash_count':len(before),'independent_header_dependency_count':header_count,'author_snapshot_union_count':len(author_snapshot),'unresolved_imports':sorted(unresolved),'hashes_unchanged':before==after,'freeze_matches':all(after[k]==v for k,v in expected.items()),'fresh_atlas_objects_required':boundary,'fresh_atlas_peer_verification':str(root/'research/finite_kink_atlas_peer_review/verification.json') if boundary else None,'documentation_correction_check_passed':doc is not None if not boundary else None,'runs':runs,'pass':passed,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()};result['fresh_object_hashes']={str((obj/(p.stem+'.olean')).relative_to(root)):sha(obj/(p.stem+'.olean')) for p in sources};result['upstream_fresh_object_hashes_unchanged']=upstream_objects=={k:sha(root/k) for k in upstream_objects} if boundary else None;result['pass']=result['pass'] and (result['upstream_fresh_object_hashes_unchanged'] is not False);passed=result['pass'];(peer/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k] for k in ['source_count','all_public_queries','axioms','transitive_source_hash_count','unresolved_imports','hashes_unchanged','pass']},indent=2));raise SystemExit(0 if passed else 1)
