from pathlib import Path
import json,os,hashlib,subprocess,re
ROOT=Path(__file__).resolve().parents[2];W=Path(__file__).resolve().parent;C=ROOT/'research/clean_arc_realization'
E=W/'evidence';O=E/'objects';E.mkdir(exist_ok=True);O.mkdir(exist_ok=True)
for p in O.glob('*.olean*'):p.unlink()
N='OrdinaryEndpointSource';Q=['exists_smooth_germ_extension','exists_parametrization_in_given_chart','exists_ordinary_endpoint_source']
frozen={}
for name in ['source-freeze-current.json','source-freeze-actual-transport.json','source-freeze-actual-whole-move.json','source-freeze-actual-disk-clearing.json','source-freeze-source-disk-chart.json','source-freeze-actual-relative-disk-move.json']:
 frozen.update(json.loads((C/name).read_text())['sources'])
assert all(hashlib.sha256((C/s).read_bytes()).hexdigest()==h for s,h in frozen.items())
track=[W/(N+'.lean'),W/'development-environment.json']+[C/s for s in frozen]
track += [ROOT/'stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/Chart.lean']
def hashes():return {str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in track}
before=hashes();env=os.environ.copy();env.update(json.loads((W/'development-environment.json').read_text()));env['LEAN_PATH']=str(O)+':'+env['LEAN_PATH'];lean=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
cmd=[str(lean),'--root='+str(W),str(W/(N+'.lean')),'-o',str(O/(N+'.olean'))];log=E/'source.log'
with log.open('w') as f:p=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
source_exit=p.returncode
q=E/'TerminalAxioms.lean';q.write_text('import '+N+'\n'+''.join('#print axioms Poincare4D.CoreReembedding.OrdinaryEndpointSource.'+n+'\n' for n in Q));ql=E/'terminal-axioms.log'
with ql.open('w') as f:p=subprocess.run([str(lean),'--root='+str(E),str(q)],cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
sets=re.findall(r'depends on axioms:\s*\[([^]]*)\]',ql.read_text(),re.S);axs={a.strip() for group in sets for a in group.split(',') if a.strip()};after=hashes();s=(W/(N+'.lean')).read_text();public=re.findall(r'^\s*(?:@\[[^\n]*\]\s*)?(?:theorem|def|abbrev)\s+(\w+)',s,re.M)
forbidden=[s[:m.start()].count('\n')+1 for m in re.finditer(r'^\s*(?:axiom\s|sorry\b|admit\b|unsafe\s|opaque\s)',s,re.M)]
r={'scope':'Actual centered ordinary endpoint source chart inside a prescribed open set; actual compact smooth extension agreeing on its entire source and injective derivative at zero. No global smoothness of the original inverse-chart formula is assumed.','source_count':1,'source':N+'.lean','sha256':hashlib.sha256((W/(N+'.lean')).read_bytes()).hexdigest(),'public_declaration_count':len(public),'public_declarations':public,'whole_source_exit':source_exit,'diagnostic_bytes':log.stat().st_size,'command':cmd,'terminal_query_names':Q,'terminal_query_count':len(sets),'terminal_query_exit':p.returncode,'axioms':sorted(axs),'verification_kind':'Fresh own whole-source object and three selected terminal queries, not an all-public or recursive-header audit. Frozen dependencies tracked unchanged.','tracked_before':before,'tracked_after':after,'hashes_unchanged':before==after,'forbidden':forbidden}
r['pass']=source_exit==0 and log.stat().st_size==0 and p.returncode==0 and len(sets)==len(Q) and axs<={'propext','Classical.choice','Quot.sound'} and before==after and not forbidden
(E/'verification.json').write_text(json.dumps(r,indent=2)+'\n');(W/'source-freeze.json').write_text(json.dumps({'source_order':[N+'.lean'],'sources':{N+'.lean':r['sha256']},'public_declaration_count':len(public),'scope':r['scope']},indent=2)+'\n')
print(json.dumps({k:r[k] for k in ['sha256','public_declaration_count','whole_source_exit','diagnostic_bytes','terminal_query_count','axioms','hashes_unchanged','pass']},indent=2))
