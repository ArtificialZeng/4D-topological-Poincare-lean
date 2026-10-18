from pathlib import Path
import json,os,hashlib,subprocess,re
R=Path(__file__).resolve().parents[2];W=Path(__file__).resolve().parent;E=W/'evidence-tangent-range';O=E/'objects';O.mkdir(parents=True,exist_ok=True)
for p in O.glob('*.olean*'):p.unlink()
S=['OrdinaryEndpointSource','BoundaryEndpointSource','EndpointTangentRange'];Q=['parametrization_tangent_range','boundary_germ_first_vector_mem','boundary_germ_transverse']
track=[W/(n+'.lean') for n in S]+[W/'development-environment.json',W/'source-freeze.json',W/'source-freeze-boundary.json',R/'research/core_reembedding/CleanDiskExitArc.lean']
def hashes():return {str(p.relative_to(R)):hashlib.sha256(p.read_bytes()).hexdigest() for p in track}
before=hashes();env=os.environ.copy();env.update(json.loads((W/'development-environment.json').read_text()));env['LEAN_PATH']=str(O)+':'+env['LEAN_PATH'];lean=R/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';runs=[]
for n in S:
 log=E/(n+'.log');cmd=[str(lean),'--root='+str(W),str(W/(n+'.lean')),'-o',str(O/(n+'.olean'))]
 with log.open('w')as f:p=subprocess.run(cmd,cwd=R/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
 runs.append({'source':n+'.lean','exit':p.returncode,'diagnostic_bytes':log.stat().st_size,'command':cmd})
 if p.returncode:break
q=E/'TerminalAxioms.lean';q.write_text('import EndpointTangentRange\n'+''.join('#print axioms Poincare4D.CoreReembedding.OrdinaryEndpointSource.'+n+'\n'for n in Q));log=E/'terminal-axioms.log'
with log.open('w')as f:p=subprocess.run([str(lean),'--root='+str(E),str(q)],cwd=R/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
sets=re.findall(r'depends on axioms:\s*\[([^]]*)\]',log.read_text(),re.S);axs={a.strip()for g in sets for a in g.split(',')if a.strip()};after=hashes();s=(W/'EndpointTangentRange.lean').read_text();sha=hashlib.sha256(s.encode()).hexdigest();bad=re.findall(r'\b(?:sorry|admit)\b|^\s*axiom\s',s,re.M)
r={'scope':'Actual source chart chain rule identifies the global parametrization derivative range with the original tangent plane; shared actual boundary germ fixes the first source vector and noncontainment forces the second source vector outside the disk tangent plane.','own_source_count':1,'fresh_dependency_count':2,'own_public_count':3,'source_sha256':sha,'runs':runs,'selected_terminal_queries':Q,'query_exit':p.returncode,'query_count':len(sets),'axioms':sorted(axs),'tracked_before':before,'tracked_after':after,'hashes_unchanged':before==after,'forbidden':bad}
r['pass']=len(runs)==3 and all(x['exit']==0 and x['diagnostic_bytes']==0 for x in runs) and p.returncode==0 and len(sets)==3 and axs<={'propext','Classical.choice','Quot.sound'} and before==after and not bad
(E/'verification.json').write_text(json.dumps(r,indent=2)+'\n');(W/'source-freeze-tangent-range.json').write_text(json.dumps({'sources':{'EndpointTangentRange.lean':sha},'public_count':3,'dependency':{'OrdinaryEndpointSource.lean':before[str((W/'OrdinaryEndpointSource.lean').relative_to(R))]}},indent=2)+'\n')
print(json.dumps({k:r[k]for k in ['source_sha256','own_public_count','query_count','axioms','hashes_unchanged','pass']},indent=2))
