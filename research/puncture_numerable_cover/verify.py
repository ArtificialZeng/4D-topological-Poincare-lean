from pathlib import Path
import hashlib,importlib.util,json,os,re,subprocess,time
s=Path(__file__).resolve().parent;r=s.parents[1];e=s/'evidence';e.mkdir(exist_ok=True)
spec=importlib.util.spec_from_file_location('mainverify',r/'research/build435stable/verify-current.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
sources=[s/(n+'.lean') for n in ['CountableChartBallCover','NumerableChartBallCover']]
entries=[]
for p in sources:
 for ln,line in enumerate(m.without_comments(p.read_text()).splitlines(),1):
  a=re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)',line)
  if a:entries.append({'name':'Poincare4D.PunctureNumerableCover.'+a[1],'source':p.name,'line':ln})
assert len(entries)==8
(e/'AxiomAudit.lean').write_text('import NumerableChartBallCover\n\n'+'\n'.join('#print axioms '+d['name'] for d in entries)+'\n')
(e/'public-declarations.json').write_text(json.dumps(entries,indent=2)+'\n')
paths=sources+[r/p for p in ['stable435/formal/Poincare4D/PunctureLocalPrerequisites.lean','stable435/formal/Poincare4D/BasicTopology.lean','stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/EuclideanCellCover.lean','stable435/formal/.lake/packages/mathlib/Mathlib/Topology/Compactness/Paracompact.lean','stable435/formal/.lake/packages/mathlib/Mathlib/Topology/Compactness/SigmaCompact.lean','stable435/formal/.lake/packages/mathlib/Mathlib/Topology/LocallyFinite.lean','stable435/formal/.lake/packages/mathlib/Mathlib/Topology/PartitionOfUnity.lean','stable435/formal/lake-manifest.json','stable435/formal/lean-toolchain']]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
before={str(p.relative_to(r)):sha(p) for p in paths};(e/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
freeze={'new_proof_source_count':2,'source_lines':sum(len(p.read_text().splitlines()) for p in sources),'all_public_queries':8,'sha256':{p.name:sha(p) for p in sources}}
freeze['combined_source_hash']=hashlib.sha256(json.dumps(freeze['sha256'],sort_keys=True,separators=(',',':')).encode()).hexdigest();(s/'source-freeze.json').write_text(json.dumps(freeze,indent=2)+'\n')
env=os.environ.copy();env['PATH']=str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin')+':'+env['PATH'];base=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=r/'stable435/formal',env=env,text=True).strip();env['LEAN_PATH']=str(s)+':'+base
runs=[]
for n,p in [(p.stem,p) for p in sources]+[('all-public-axioms',e/'AxiomAudit.lean')]:
 cmd=[str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),'--root='+str(s),str(p)]
 if p in sources:cmd+=['-o',str(p.with_suffix('.olean'))]
 t=time.monotonic();q=subprocess.run(cmd,cwd=r/'stable435/formal',env=env,text=True,capture_output=True);log=q.stdout+q.stderr;(e/(n+'.log')).write_text(log);runs.append({'stage':n,'exit_code':q.returncode,'warnings':log.count('warning:'),'seconds':round(time.monotonic()-t,3),'command':cmd});print(n,q.returncode,flush=True)
 if q.returncode:print(log);raise SystemExit(q.returncode)
log=(e/'all-public-axioms.log').read_text();axioms=sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in b.split(',') if a.strip()});count=len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)",log,re.M));after={str(p.relative_to(r)):sha(p) for p in paths};(e/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n');forbidden=[{'source':p.name,'token':a} for p in sources for a in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',m.without_comments(p.read_text()))]
ok=before==after and count==8 and not forbidden and set(axioms)<={'propext','Classical.choice','Quot.sound'} and all(a['exit_code']==0 and a['warnings']==0 for a in runs)
report={'official_toolchain':subprocess.check_output(['lean','--version'],env=env,text=True).strip(),'source_count':2,'public_queries':count,'axioms':axioms,'forbidden_tokens':forbidden,'tracked_sources':len(before),'hashes_unchanged':before==after,'hashes':before,'runs':runs,'verification_passed':ok,'scope':'Actual countable locally finite cover by precompact contractible full-chart unit balls, with locally finite closures and a subordinate compactly supported partition of unity on every original benchmark puncture; no good-cover or CW/ANR assertion.'}
(e/'verification.json').write_text(json.dumps(report,indent=2)+'\n');(e/'environment.json').write_text(json.dumps({'cwd':str(r/'stable435/formal'),'PATH_prefix':str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin'),'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n');print(json.dumps({k:report[k] for k in ['public_queries','axioms','tracked_sources','hashes_unchanged','verification_passed']}));raise SystemExit(0 if ok else 1)
