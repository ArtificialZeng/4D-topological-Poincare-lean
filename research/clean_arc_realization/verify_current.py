from pathlib import Path
import os, subprocess, json, hashlib, re, time
ROOT=Path(__file__).resolve().parents[2]
W=Path(__file__).resolve().parent
NAMES=['PlanarArcStrip','TangentSweepAvoidance','VolumeComplement','WholeArcThickening','EndpointPairCharts','EndpointNormalGauge','EndpointGermPatch','StartEndpointPatch','ExitEndpointPatch','WholeMatchedArc','SourceBoundaryNormalization']
QUERIES=['exists_whole_arc_strip','tangentSweep_measure_zero','volume_normal_transverse','exists_whole_arc_thickening','exists_transverse_pair_chart','exists_boundary_pair_chart','exists_endpoint_normal_gauge','convex_tangent_frames_injective','exists_uniform_endpoint_window','exists_endpoint_germ_patch','exists_starting_sheet_patch','exists_exit_sheet_patch','exists_whole_matched_arc','exists_source_boundary_normalization']
E=W/'evidence-current'; O=E/'objects'; E.mkdir(exist_ok=True);O.mkdir(exist_ok=True)
for p in O.glob('*.olean*'):p.unlink()
def hashes():return {n+'.lean':hashlib.sha256((W/(n+'.lean')).read_bytes()).hexdigest() for n in NAMES}
before=hashes(); env=os.environ.copy();env['LEAN_PATH']=str(O)+':'+json.loads((W/'development-environment.json').read_text())['LEAN_PATH'];lean=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
runs=[]
for n in NAMES:
 log=E/(n+'.log'); cmd=[str(lean),'--root='+str(W),str(W/(n+'.lean')),'-o',str(O/(n+'.olean'))]
 with log.open('w') as f:p=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
 runs.append({'module':n,'exit':p.returncode,'diagnostic_bytes':log.stat().st_size,'command':cmd})
 print(n,p.returncode,log.stat().st_size,flush=True)
 if p.returncode:break
q=W/'current-terminal-axioms.lean';q.write_text('import SourceBoundaryNormalization\n'+''.join('#print axioms Poincare4D.CleanArcRealization.'+n+'\n' for n in QUERIES))
log=E/'terminal-axioms.log'
with log.open('w') as f:p=subprocess.run([str(lean),'--root='+str(W),str(q)],cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
s=log.read_text();sets=re.findall(r'depends on axioms:\s*\[([^]]*)\]',s,re.S);axs={x.strip() for a in sets for x in a.split(',')};after=hashes()
forbidden=[]
for n in NAMES:
 text=(W/(n+'.lean')).read_text()
 for m in re.finditer(r'^\s*(?:axiom\s|sorry\b|admit\b|unsafe\s|opaque\s)',text,re.M):forbidden.append(n+':'+str(text[:m.start()].count('\n')+1))
out={'scope':'11 authored sources: actual Euclidean whole-arc ambient chart, actual endpoint sheet matching, and actual source-boundary arc normalization. Not arbitrary ambient manifold or complete Casson Lemma 3.1.','sources':before,'source_count':len(NAMES),'runs':runs,'terminal_query_count':len(sets),'expected_terminal_query_count':len(QUERIES),'terminal_query_exit':p.returncode,'axioms':sorted(axs),'source_hashes_unchanged':before==after,'forbidden':forbidden,'verification_kind':'fresh whole-source kernel compilation and selected terminal axioms; intentionally not all-public or recursive-header audit','pass':len(runs)==len(NAMES) and all(x['exit']==0 and x['diagnostic_bytes']==0 for x in runs) and p.returncode==0 and len(sets)==len(QUERIES) and axs<={'propext','Classical.choice','Quot.sound'} and before==after and not forbidden}
(E/'verification.json').write_text(json.dumps(out,indent=2)+'\n');(W/'source-freeze-current.json').write_text(json.dumps({'source_order':[n+'.lean' for n in NAMES],'sources':before,'scope':out['scope']},indent=2)+'\n');print('FINAL',out['pass'],flush=True)
