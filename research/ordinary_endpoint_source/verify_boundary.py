from pathlib import Path
import json,os,hashlib,subprocess,re
R=Path(__file__).resolve().parents[2];W=Path(__file__).resolve().parent;E=W/'evidence-boundary';O=E/'objects';O.mkdir(parents=True,exist_ok=True)
for p in O.glob('*.olean*'):p.unlink()
S=['OrdinaryEndpointSource','BoundaryEndpointSource'];Q=['exists_axis_chart','exists_boundary_endpoint_source']
track=[W/(n+'.lean') for n in S]+[W/'development-environment.json',W/'source-freeze.json']
def hashes():return {str(p.relative_to(R)):hashlib.sha256(p.read_bytes()).hexdigest() for p in track}
before=hashes();env=os.environ.copy();env.update(json.loads((W/'development-environment.json').read_text()));env['LEAN_PATH']=str(O)+':'+env['LEAN_PATH'];lean=R/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';runs=[]
for n in S:
 log=E/(n+'.log');cmd=[str(lean),'--root='+str(W),str(W/(n+'.lean')),'-o',str(O/(n+'.olean'))]
 with log.open('w')as f:p=subprocess.run(cmd,cwd=R/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
 runs.append({'source':n+'.lean','exit':p.returncode,'diagnostic_bytes':log.stat().st_size,'command':cmd})
 if p.returncode:break
q=E/'TerminalAxioms.lean';q.write_text('import BoundaryEndpointSource\n'+''.join('#print axioms Poincare4D.CoreReembedding.BoundaryEndpointSource.'+n+'\n'for n in Q));log=E/'terminal-axioms.log'
with log.open('w')as f:p=subprocess.run([str(lean),'--root='+str(E),str(q)],cwd=R/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
sets=re.findall(r'depends on axioms:\s*\[([^]]*)\]',log.read_text(),re.S);axs={a.strip()for g in sets for a in g.split(',')if a.strip()};after=hashes();s=(W/'BoundaryEndpointSource.lean').read_text();sha=hashlib.sha256(s.encode()).hexdigest();bad=re.findall(r'\b(?:sorry|admit)\b|^\s*axiom\s',s,re.M)
r={'scope':'Actual regular lifted curve determines a source chart with literal inverse real-axis germ, and actual global compact smooth surface parametrization retaining the shared boundary germ.','own_source_count':1,'fresh_dependency_count':1,'own_public_count':2,'source_sha256':sha,'runs':runs,'selected_terminal_queries':Q,'query_exit':p.returncode,'query_count':len(sets),'axioms':sorted(axs),'tracked_before':before,'tracked_after':after,'hashes_unchanged':before==after,'forbidden':bad}
r['pass']=len(runs)==2 and all(x['exit']==0 and x['diagnostic_bytes']==0 for x in runs) and p.returncode==0 and len(sets)==2 and axs<={'propext','Classical.choice','Quot.sound'} and before==after and not bad
(E/'verification.json').write_text(json.dumps(r,indent=2)+'\n');(W/'source-freeze-boundary.json').write_text(json.dumps({'sources':{'BoundaryEndpointSource.lean':sha},'public_count':2,'dependency':{'OrdinaryEndpointSource.lean':before[str((W/'OrdinaryEndpointSource.lean').relative_to(R))]}},indent=2)+'\n')
print(json.dumps({k:r[k]for k in ['source_sha256','own_public_count','query_count','axioms','hashes_unchanged','pass']},indent=2))
