from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
peer=Path(__file__).resolve().parent;w=peer.with_name('proper_boundary_morse_seed');root=w.parents[2];ev=peer/'evidence';obj=ev/'objects';ev.mkdir(exist_ok=True)
assert not obj.exists(), 'Fresh new object prefix required'
obj.mkdir()
authorfile=w/'evidence/verification.json';author=json.loads(authorfile.read_text());assert author['pass'] and author['public_count']==7
conf=json.loads((w/'environment.json').read_text());base=[Path(p) for p in conf['LEAN_PATH'].split(':') if Path(p).resolve()!=(w/'objects').resolve()]
assert all(not (p/'BoundaryCompatibleSeed.olean').exists() for p in base)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=':'.join([str(obj)]+list(map(str,base)));tool=Path(conf['tool']);source=w/'BoundaryCompatibleSeed.lean';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();rel=lambda p:str(p.relative_to(root))
assert author['sources'][rel(source)]==sha(source)
def save(n,x):(ev/n).write_text(json.dumps(x,indent=2)+'\n')
save('environment.json',{'LEAN_PATH':env['LEAN_PATH'],'tool':str(tool),'author_new_objects_excluded':True,'scope':'Fresh own source; accepted previous research caches and pinned normal library caches reused read-only.'})
p=root/'research/build435stable/verify-current.py';spec=importlib.util.spec_from_file_location('headers_only',p);parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser);clean=parser.without_comments
search=[w]+list(map(Path,conf['source_search_paths']));mods={}
def visit(n):
 if n in mods:return
 q=Path(*n.split('.')).with_suffix('.lean');s=next(d/q for d in search if (d/q).is_file()).resolve();body=clean(s.read_text());lines=body.splitlines();deps=[] if any(x.strip()=='prelude' for x in lines[:20]) else ['Init']
 for raw in lines:
  line=raw.strip()
  if not line or line in ['module','prelude']:continue
  m=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  deps+=m[1].split()
 for d in dict.fromkeys(deps):visit(d)
 mods[n]=s
visit('BoundaryCompatibleSeed');print('headers',len(mods),flush=True)
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',clean(source.read_text()));assert not forbidden
cache={};artifacts={};peerpaths=set();known=json.loads((root/'research/parallel_codex/proper_morse_round9_peer_review/evidence/cache-reuse.json').read_text())
for n,s in mods.items():
 if n=='BoundaryCompatibleSeed':continue
 q=Path(*n.split('.')).with_suffix('.olean');o=next(d/q for d in base if (d/q).is_file()).resolve();row={'source':rel(s),'source_sha256':sha(s),'object':rel(o),'object_sha256':sha(o)}
 if o.is_relative_to(root/'research'):
  assert n in known,(n,o);old=known[n];assert old['source']==rel(s) and old['source_sha256']==sha(s) and old['object']==rel(o) and old['object_sha256']==sha(o)
  row['accepted_independent_review']=old['independent_review'];vp=root/old['independent_review']['original_peer_verification'];v=json.loads(vp.read_text());assert v.get('pass') or v.get('status')=='PASS';peerpaths.update([vp,vp.parent.parent/'REPORT.md'])
 cache[n]=row
 for f in [o]+list(o.parent.glob(o.name+'.*'))+list(o.parent.glob(o.stem+'.ir*')):
  if f.is_file():artifacts[rel(f)]=sha(f)
controls={source,w/'environment.json',w/'source-freeze.json',authorfile,w/'verify.py',Path(__file__),tool,p}|peerpaths
for d in [root/'stable435/formal',root/'stable435/differential-geometry']+list((root/'stable435/formal/.lake/packages').iterdir()):
 if d.is_dir():controls.update(d/n for n in ['lakefile.lean','lakefile.toml','lake-manifest.json','lean-toolchain'] if (d/n).is_file())
probe=ev/'DeclarationInventory.lean';probe.write_text('import BoundaryCompatibleSeed\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      if env.header.moduleNames[idx.toNat]! == `BoundaryCompatibleSeed then\n        liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n');controls.add(probe)
header0={rel(s):sha(s) for s in set(mods.values())};control0={rel(s):sha(s) for s in controls};save('header-hashes-before.json',header0);save('control-hashes-before.json',control0);save('cache-artifact-hashes-before.json',artifacts);save('cache-provenance.json',cache)
runs=[]
def run(label,p,out=None):
 cmd=[str(tool),'--root='+str(p.parent),str(p)]+(['-o',str(out)] if out else []);t=time.monotonic();r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True);text=r.stdout+r.stderr;(ev/(label+'.log')).write_text(text);row={'stage':label,'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(text.encode()),'warnings':text.count('warning:'),'seconds':round(time.monotonic()-t,3)}
 if out and r.returncode==0:row['object_sha256']=sha(out)
 runs.append(row);save('runs.json',runs);print(label,r.returncode,len(text.encode()),flush=True)
 if r.returncode:print(text,flush=True);raise SystemExit(r.returncode)
 return text
run('whole-source',source,obj/'BoundaryCompatibleSeed.olean');actual=[];census=[]
for line in run('DeclarationInventory',probe).splitlines():
 if line.startswith('DECL\t'):
  _,n,internal,private=line.split('\t');row={'name':n,'internal':internal=='true','private':private=='true'};census.append(row)
  if not row['internal'] and not row['private']:actual.append(n)
actual.sort();assert len(actual)==7,actual;save('compiled-declarations.json',census)
audit=ev/'AxiomAudit.lean';audit.write_text('import BoundaryCompatibleSeed\n'+''.join('#print axioms '+n+'\n' for n in actual));log=run('all-public-axioms',audit)
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M);axioms=sorted({x.strip() for z in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for x in z.split(',') if x.strip()})
header1={n:sha(root/n) for n in header0};control1={n:sha(root/n) for n in control0};art1={n:sha(root/n) for n in artifacts};save('header-hashes-after.json',header1);save('control-hashes-after.json',control1);save('cache-artifact-hashes-after.json',art1)
passed=all(r['exit_code']==r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and actual==reported and set(axioms)<={'Classical.choice','Quot.sound','propext'} and header0==header1 and control0==control1 and artifacts==art1
record={'pass':passed,'status':'INDEPENDENT_PASS' if passed else 'FAIL','source_count':1,'sources':{rel(source):sha(source)},'public_count':len(actual),'all_public_queries':actual,'axioms':axioms,'runs':runs,'real_header_count':len(header0),'implicit_Init_included':'Init' in mods,'cache_artifact_count':len(artifacts),'control_count':len(control0),'hashes_unchanged':header0==header1 and control0==control1 and artifacts==art1,'forbidden_tokens':forbidden,'author_object_fallbacks':[],'new_library_builds':0,'independent_review':True,'full_original_theorem_proved':False,'scope':'Independent fresh full source + compiled ownership census/all public axioms. Actual recursive header and selected old object/loader sidecars hash checked, older pinned/accepted caches reused, not fully rebuilt.','utc':datetime.datetime.now(datetime.timezone.utc).isoformat()};save('verification.json',record)
if passed:(peer/'source-freeze.json').write_text(json.dumps({'status':'final_author_pass_frozen','sources':record['sources'],'public_count':len(actual),'evidence':'evidence/verification.json'},indent=2)+'\n')
print('FINAL',passed,sha(source),flush=True);raise SystemExit(0 if passed else 1)
