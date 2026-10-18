from pathlib import Path
import os, json, hashlib, subprocess, re
ROOT = Path(__file__).resolve().parents[2]
W = Path(__file__).resolve().parent
E = W / 'evidence-actual-relative-disk-move'
O = E / 'objects'
E.mkdir(exist_ok=True); O.mkdir(exist_ok=True)
for p in O.glob('*.olean*'):
    p.unlink()
N = 'ActualArcRelativeDiskMove'
Q = ['exists_actual_clean_disk_move_within','isOpen_avoiding_auxiliary_boundary','source_center_avoids_auxiliary_boundary']
FROZEN = json.loads((W / 'source-freeze-current.json').read_text())['sources']
TRACK = [W / s for s in FROZEN] + [W / (N + '.lean')]
TRACK += [W/'ActualArcCassonTransport.lean', W/'ActualArcWholeMove.lean', W/'ActualArcDiskClearing.lean', W/'SourceDiskSide.lean', W/'SourceDiskHalfPlaneChart.lean']
TRACK += [ROOT / 'research/core_reembedding' / (n + '.lean') for n in ['StraightArcCassonMove','ChartImmersionMove','StraightArcWholeMove','TransportedMarkedCasson']]
TRACK += [W / 'development-environment.json']
def digest():
    return {str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in TRACK}
before=digest()
assert all(hashlib.sha256((W / s).read_bytes()).hexdigest()==h for s,h in FROZEN.items())
env=os.environ.copy(); env['LEAN_PATH']=str(O)+':'+json.loads((W/'development-environment.json').read_text())['LEAN_PATH']
LEAN=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
cmd=[str(LEAN),'--root='+str(W),str(W/(N+'.lean')),'-o',str(O/(N+'.olean'))]
log=E/'source.log'
with log.open('w') as f:
    p=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
source_exit=p.returncode
q=E/'TerminalAxioms.lean'
q.write_text('import '+N+'\n'+''.join('#print axioms Poincare4D.CoreReembedding.ActualArcDiskClearing.'+n+'\n' for n in Q))
ql=E/'terminal-axioms.log'
with ql.open('w') as f:
    p=subprocess.run([str(LEAN),'--root='+str(E),str(q)],cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
sets=re.findall(r'depends on axioms:\s*\[([^]]*)\]',ql.read_text(),re.S)
axs={x.strip() for a in sets for x in a.split(',') if x.strip()}
after=digest(); s=(W/(N+'.lean')).read_text()
forbidden=[s[:m.start()].count('\n')+1 for m in re.finditer(r'^\s*(?:axiom\s|sorry\b|admit\b|unsafe\s|opaque\s)',s,re.M)]
public=re.findall(r'^\s*(?:@\[[^\n]*\]\s*)?(?:theorem|def|abbrev)\s+(\w+)',s,re.M)
result={'scope':'Relative actual whole-disk move in a given source-open neighborhood, using genuine source restriction before invoking the frozen whole move. Same family and exact whole-disk/fiber conclusions retained, with larger moving source chart contained in that open set. Protected boundary openness and the interior full-fiber-unique center condition are derived.', 'source_count':1, 'source':str((W/(N+'.lean')).relative_to(ROOT)), 'source_sha256':hashlib.sha256((W/(N+'.lean')).read_bytes()).hexdigest(), 'public_declaration_count':len(public), 'public_declarations':public, 'whole_source_exit':source_exit, 'diagnostic_bytes':log.stat().st_size, 'command':cmd, 'terminal_query_names':Q, 'terminal_query_count':len(sets), 'terminal_query_exit':p.returncode, 'axioms':sorted(axs), 'verification_kind':'Fresh single whole-source object and three selected terminal axiom queries; not all-public or recursive-header verification. Previously frozen 11 sources are dependencies, unchanged, not recertified here.', 'tracked_before':before, 'tracked_after':after, 'all_tracked_hashes_unchanged':before==after, 'prior_11_freeze_unchanged':all(hashlib.sha256((W / f).read_bytes()).hexdigest()==h for f,h in FROZEN.items()), 'forbidden':forbidden}
result['pass'] = source_exit==0 and log.stat().st_size==0 and p.returncode==0 and len(sets)==len(Q) and axs<={'propext','Classical.choice','Quot.sound'} and before==after and not forbidden
(E/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
(W/'source-freeze-actual-relative-disk-move.json').write_text(json.dumps({'source_order':[N+'.lean'],'sources':{N+'.lean':result['source_sha256']},'public_declaration_count':len(public),'scope':result['scope']},indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['whole_source_exit','diagnostic_bytes','public_declaration_count','terminal_query_count','terminal_query_exit','axioms','all_tracked_hashes_unchanged','prior_11_freeze_unchanged','pass']},indent=2))
