from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess
work=Path(__file__).resolve().parent
root=work.parents[1]
project=root/'stable435/formal'
reference=root/'stable435/differential-geometry'
tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin'
target=reference/'DifferentialGeometry/Topology/Homeomorph/PlanarExtension.lean'
spec=importlib.util.spec_from_file_location('parser',root/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
packages=sorted(p for p in (project/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
search=[project,reference]+packages+[tool.parent/'src/lean',tool.parent/'src/lean/lake']
seen,unresolved=set(),set()
def visit(p):
 p=p.resolve()
 if p in seen:return
 seen.add(p)
 for l in parser.without_comments(p.read_text()).splitlines():
  l=l.strip()
  if not l or l in ['module','prelude']:continue
  m=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  for mod in m[1].split():
   rel=Path(*mod.split('.')).with_suffix('.lean')
   p1=next((s/rel for s in search if (s/rel).is_file()),None)
   if p1:visit(p1)
   else:unresolved.add(mod)
visit(target)
header_count=len(seen)
reference_sources=sorted(p for p in seen if p.is_relative_to(reference))
configs=[]
for folder in [project,reference]+packages:
 for name in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  p=folder/name
  if p.is_file():configs.append(p.resolve());seen.add(p.resolve())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
seen.update([Path(__file__).resolve(),work/'AxiomAudit.lean',root/'research/build435stable/verify-current.py'])
def hashes():return {str(p.relative_to(root)):sha(p) for p in sorted(seen)}
before=hashes()
(work/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
(work/'header-sources.json').write_text(json.dumps({'actual_header_count':header_count,'reference_sources':[str(p.relative_to(root)) for p in reference_sources],'unresolved_imports':sorted(unresolved),'search':list(map(str,search))},indent=2)+'\n')
env=os.environ.copy();env['PATH']=str(tool)+':'+env['PATH']
env['LEAN_PATH']=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip()
(work/'environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'official_toolchain':subprocess.check_output([str(tool/'lean'),'--version'],text=True).strip()},indent=2)+'\n')
runs=[]
for name,p,args in [('direct-source',target,['-o',str(reference/'.lake/build/lib/lean/DifferentialGeometry/Topology/Homeomorph/PlanarExtension.olean')]),('target-axioms',work/'AxiomAudit.lean',[])]:
 cmd=[str(tool/'lean'),'--root='+str(reference if p==target else work),str(p)]+args
 r=subprocess.run(cmd,cwd=project,env=env,capture_output=True,text=True)
 log=r.stdout+r.stderr;(work/(name+'.log')).write_text(log)
 runs.append({'stage':name,'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(log.encode()),'warning_count':log.count('warning:')})
 print(name,r.returncode,flush=True)
 if r.returncode:print(log);break
log=(work/'target-axioms.log').read_text() if (work/'target-axioms.log').is_file() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
expected=['OpenPartialHomeomorph.isJordanCurve_image_of_subset_source','OpenPartialHomeomorph.exists_homeomorph_eqOn_of_isJordanCurve_frontier','OpenPartialHomeomorph.exists_homeomorph_eqOn_closedBall','OpenPartialHomeomorph.exists_homeomorph_eventuallyEq','Schoenflies.jordan_schoenflies_of_homeomorph','Homeomorph.extendById']
axs=sorted({a.strip() for block in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in block.split(',') if a.strip()})
forbidden=[{'source':str(p.relative_to(root)),'token':m[0],'line':m[1]} for p in reference_sources for m in [(x.group(0),i) for i,l in enumerate(parser.without_comments(p.read_text()).splitlines(),1) for x in re.finditer(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',l)]]
after=hashes();(work/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=len(runs)==2 and all(r['exit_code']==0 for r in runs) and reported==expected and set(axs)<={'propext','Classical.choice','Quot.sound'} and before==after and not unresolved and not forbidden
result={'scope':'Focused read-only reference reuse audit; original reference source and configuration unchanged; generated normal-cache objects only. Initial lake dependency build separately recorded in build.log.','target_source':str(target.relative_to(root)),'target_sha256':sha(target),'source_header_count':header_count,'reference_closure_source_count':len(reference_sources),'tracked_hash_count':len(before),'configuration_count':len(configs),'hashes_unchanged':before==after,'unresolved_imports':sorted(unresolved),'reference_forbidden_tokens':forbidden,'axiom_queries':reported,'axioms':axs,'runs':runs,'pass':passed,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(work/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
raise SystemExit(0 if passed else 1)
