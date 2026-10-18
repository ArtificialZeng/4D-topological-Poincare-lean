from pathlib import Path
import os,json,hashlib,subprocess,re
ROOT=Path(__file__).resolve().parents[2];W=Path(__file__).resolve().parent
E=W/'evidence-source-disk-chart';O=E/'objects';E.mkdir(exist_ok=True);O.mkdir(exist_ok=True)
for p in O.glob('*.olean*'):p.unlink()
NAMES=['SourceDiskSide','SourceDiskHalfPlaneChart']
Q=['derivative_pos_of_inside_left','exists_whole_normalized_disk_side','exists_normalized_disk_halfplane_chart']
frozen={}
for name in ['source-freeze-current.json','source-freeze-actual-transport.json','source-freeze-actual-whole-move.json','source-freeze-actual-disk-clearing.json']:
 frozen.update(json.loads((W/name).read_text())['sources'])
track=[W/s for s in frozen]+[W/(n+'.lean') for n in NAMES]+[W/'development-environment.json']
track += [ROOT/'research/core_reembedding'/(n+'.lean') for n in ['StraightArcCassonMove','ChartImmersionMove','StraightArcWholeMove','TransportedMarkedCasson']]
def hashes():return {str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in track}
before=hashes(); assert all(hashlib.sha256((W/s).read_bytes()).hexdigest()==h for s,h in frozen.items())
env=os.environ.copy();env['LEAN_PATH']=str(O)+':'+json.loads((W/'development-environment.json').read_text())['LEAN_PATH']
LEAN=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';runs=[]
for n in NAMES:
 cmd=[str(LEAN),'--root='+str(W),str(W/(n+'.lean')),'-o',str(O/(n+'.olean'))];log=E/(n+'.log')
 with log.open('w') as f:p=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
 runs.append({'module':n,'exit':p.returncode,'diagnostic_bytes':log.stat().st_size,'command':cmd});print(n,p.returncode,log.stat().st_size,flush=True)
 if p.returncode:break
query=E/'TerminalAxioms.lean';query.write_text('import SourceDiskHalfPlaneChart\n'+''.join('#print axioms Poincare4D.CleanArcRealization.'+n+'\n' for n in Q))
log=E/'terminal-axioms.log'
with log.open('w') as f:p=subprocess.run([str(LEAN),'--root='+str(E),str(query)],cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
sets=re.findall(r'depends on axioms:\s*\[([^]]*)\]',log.read_text(),re.S);axs={a.strip() for group in sets for a in group.split(',') if a.strip()}
after=hashes();sources={n+'.lean':hashlib.sha256((W/(n+'.lean')).read_bytes()).hexdigest() for n in NAMES};public={};forbidden=[]
for n in NAMES:
 s=(W/(n+'.lean')).read_text();public[n]=re.findall(r'^\s*(?:@\[[^\n]*\]\s*)?(?:theorem|def|abbrev)\s+(\w+)',s,re.M)
 forbidden.extend((n,s[:m.start()].count('\n')+1) for m in re.finditer(r'^\s*(?:axiom\s|sorry\b|admit\b|unsafe\s|opaque\s)',s,re.M))
result={'scope':'Actual closed-unit-disk side and open partial half-plane source chart constructed from the same actual normalization, interior central arc, literal unit-circle boundary and actual nonzero radial derivative. No side/chart assumption is made at the highest terminal.', 'source_count':2,'sources':sources,'public_declarations':public,'public_declaration_count':sum(map(len,public.values())),'runs':runs,'terminal_query_names':Q,'terminal_query_count':len(sets),'terminal_query_exit':p.returncode,'axioms':sorted(axs),'verification_kind':'Fresh two whole-source objects and three selected terminal axioms, not all-public or recursive-header verification. Prior frozen dependencies tracked unchanged, not recertified.','tracked_before':before,'tracked_after':after,'all_tracked_hashes_unchanged':before==after,'prior_frozen_sources_unchanged':all(hashlib.sha256((W/s).read_bytes()).hexdigest()==h for s,h in frozen.items()),'forbidden':forbidden}
result['pass']=len(runs)==2 and all(x['exit']==0 and x['diagnostic_bytes']==0 for x in runs) and p.returncode==0 and len(sets)==len(Q) and axs<={'propext','Classical.choice','Quot.sound'} and before==after and not forbidden
(E/'verification.json').write_text(json.dumps(result,indent=2)+'\n');(W/'source-freeze-source-disk-chart.json').write_text(json.dumps({'source_order':[n+'.lean' for n in NAMES],'sources':sources,'public_declaration_count':result['public_declaration_count'],'scope':result['scope']},indent=2)+'\n')
print('FINAL',result['pass'],json.dumps(sources),flush=True)
