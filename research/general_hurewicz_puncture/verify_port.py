"""Audit only this research port and its actual benchmark consumer."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
study=Path(__file__).resolve().parent
root=study.parents[1]
project=root/'stable435/formal'
port=study/'port'
evidence=study/'evidence'
evidence.mkdir(exist_ok=True)
env=os.environ.copy()
env['PATH']=str(root/'toolchains/lean-4.35.0-darwin_aarch64/bin')+':'+env['PATH']
env['LEAN_PATH']=str(study)+':'+str(port)+((':'+env['LEAN_PATH']) if env.get('LEAN_PATH') else '')
sources=sorted(port.rglob('*.lean'))+[study/'GeneralPunctureHomotopy.lean']
# Exact pre-existing bridge and exact benchmark inputs consumed by this port.
deps=[root/p for p in [
 'stable435/differential-geometry/DifferentialGeometry/Topology/Simplex/Coordinates.lean',
 'stable435/formal/Poincare4D/BasicTopology.lean',
 'stable435/formal/Poincare4D/PunctureLowHomotopy.lean',
 'stable435/differential-geometry/DifferentialGeometry/Topology/Homology/SingularPair.lean',
 'stable435/differential-geometry/DifferentialGeometry/Topology/Homology/Punctures/PuncturedAcyclic.lean',
 'stable435/formal/lake-manifest.json','stable435/formal/lean-toolchain']]
tracked=sources+deps
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
before={str(p.relative_to(root)):sha(p) for p in tracked}
(evidence/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
report={'source_count':len(sources),'port_dependency_count':len(sources)-1,
 'toolchain':subprocess.check_output(['lean','--version'],env=env,text=True).strip(),
 'source_hashes':before,'runs':[],'scope':'Minimal general Hurewicz port and all positive homotopy groups of every benchmark puncture; no contractibility or final Poincare theorem claim.'}
stages=[
 ('consumer',['lake','env','lean','--root='+str(study),str(study/'GeneralPunctureHomotopy.lean'),'-o',str(study/'GeneralPunctureHomotopy.olean')]),
 ('all-public-axioms',['lake','env','lean','--root='+str(study),str(evidence/'AxiomAudit.lean')])]
if '--existing-closure' not in sys.argv:
 stages.insert(0,('fresh-closure',[sys.executable,str(study/'compile_port.py'),'--fresh']))
else:
 report['previous_fresh_closure_log']='evidence/fresh-closure.log'
for name,args in stages:
 start=time.monotonic()
 r=subprocess.run(args,cwd=project,env=env,text=True,capture_output=True)
 output=r.stdout+r.stderr
 (evidence/(name+'.log')).write_text(output)
 report['runs'].append({'name':name,'exit_code':r.returncode,'seconds':round(time.monotonic()-start,3),
  'warnings':len(re.findall('warning:',output)), 'errors':len(re.findall('error:',output))})
 print(name,r.returncode,flush=True)
 if r.returncode:
  (evidence/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
  print(output,flush=True);sys.exit(r.returncode)
 if name=='all-public-axioms':
  blocks=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',output)
  observed={a.strip() for b in blocks for a in b.split(',') if a.strip()}
  report['axioms_observed']=sorted(observed)
  report['nonstandard_axioms']=sorted(observed-{'propext','Classical.choice','Quot.sound'})
  report['public_queries_requested']=len(re.findall('^#print axioms ',(evidence/'AxiomAudit.lean').read_text(),re.M))
  report['public_queries_reported']=len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)",output,re.M))
after={str(p.relative_to(root)):sha(p) for p in tracked}
(evidence/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
report['hashes_unchanged']=before==after
results=json.loads((study/'port-build-results.json').read_text())
report['closure_compilation']={'module_count':len(results),'all_exit_zero':all(r['exit_code']==0 for r in results.values()),
 'warnings':sum(len(re.findall('warning:',(study/r['log']).read_text())) for r in results.values()),
 'all_compiled_source_hashes_match':all(r['sha256']==sha(port/(mod.replace('.','/')+'.lean')) for mod,r in results.items())}
report['verification_passed']=all(r['exit_code']==0 and r['warnings']==0 for r in report['runs']) and before==after and not report['nonstandard_axioms'] and report['public_queries_requested']==report['public_queries_reported'] and report['closure_compilation']['all_exit_zero'] and report['closure_compilation']['warnings']==0 and report['closure_compilation']['all_compiled_source_hashes_match']
(evidence/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['public_queries_reported','nonstandard_axioms','hashes_unchanged','closure_compilation','verification_passed']}),flush=True)
sys.exit(0 if report['verification_passed'] else 1)
