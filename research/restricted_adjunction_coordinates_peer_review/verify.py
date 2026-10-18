from pathlib import Path
import hashlib,json,os,re,subprocess,time
study=Path(__file__).resolve().parent
root=study.parents[1]
source=root/'research/restricted_adjunction_coordinates/RestrictedAdjunctionCoordinates.lean'
expected='103ac71128015918e0e2ce730b02a4b163cd5ce2644c3bbd3894dbf16c85a0b9'
code=source.read_text()
names=re.findall(r'^(?:@\[[^\n]*\]\s*)?(?:theorem|def)\s+(\w+)',code,re.M)
assert len(names)==15 and len(set(names))==15
(study/'AxiomAudit.lean').write_text(code+'\n'+''.join('#print axioms Poincare4D.RestrictedAdjunctionCoordinates.'+n+'\n' for n in names))
paths=[source]+[root/'stable435/differential-geometry'/p for p in [
'DifferentialGeometry/Topology/Manifold/Attachment/AdjunctionSeparation.lean',
'DifferentialGeometry/Topology/Manifold/Attachment/AdjunctionInjectivity.lean',
'DifferentialGeometry/Topology/Attachment/Basic.lean']]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
before={str(p.relative_to(root)):sha(p) for p in paths}
assert sha(source)==expected
(study/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
env=os.environ.copy();env['PATH']=str(root/'toolchains/lean-4.35.0-darwin_aarch64/bin')+':'+env['PATH']
runs=[]
for stage,p in [('fresh-source',source),('all-public-axioms',study/'AxiomAudit.lean')]:
 start=time.monotonic()
 r=subprocess.run(['lake','env','lean','--root='+str(root/'research'),'-DautoImplicit=false',str(p)],cwd=root/'stable435/formal',env=env,text=True,capture_output=True)
 log=r.stdout+r.stderr;(study/(stage+'.log')).write_text(log)
 runs.append({'stage':stage,'exit_code':r.returncode,'warnings':log.count('warning:'),'seconds':round(time.monotonic()-start,3)})
 if r.returncode:print(log);raise SystemExit(r.returncode)
out=(study/'all-public-axioms.log').read_text()
axioms=sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',out) for a in b.split(',') if a.strip()})
count=len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)",out,re.M))
after={str(p.relative_to(root)):sha(p) for p in paths};(study/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
ok=before==after and count==15 and set(axioms)<={'propext','Classical.choice','Quot.sound'} and all(r['exit_code']==0 and r['warnings']==0 for r in runs)
report={'independent_review':True,'source':str(source.relative_to(root)),'sha256':expected,'source_count':len(paths),'runs':runs,'public_count':15,'axiom_query_count':count,'axioms':axioms,'source_hashes_unchanged':before==after,'source_hashes':before,'verification_passed':ok,'source_edits':False,'scope':'Generic restricted ordinary adjunction, whole representative lift and full quotient preimage; no actual manifold gluing claimed.'}
(study/'verification.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2));raise SystemExit(0 if ok else 1)
