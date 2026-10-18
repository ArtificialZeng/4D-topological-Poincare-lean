"""Nonauthor DS003 fresh1; exact frozen source and read-only native Mathlib."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,os,re,subprocess,time
W=Path(__file__).resolve().parent
A=Path('/Users/zeng/Lean4D-worktrees/deepseek-3')
S=A/'research/git_deepseek/DS-003-disjoint-corridors/DisjointCorridors.lean'
AUTHOR=A/'coord/milestones/DS-003-DISJOINT-CORRIDORS/20261018T120146Z'
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
C=L/'research/terminal_codex_wave_20261018/proper_flow_review/resume-007'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p)
 assert h is None or h==v,('drift',str(p),h,v)
 assert str(p) not in controls or controls[str(p)]==v
 controls[str(p)]=v
pin(S,'2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda')
assert not re.search(r'\b(sorry|admit|axiom)\b',S.read_text())
for p in AUTHOR.iterdir():
 if p.is_file():pin(p)
authorv=read(AUTHOR/'verification.json')
assert authorv['status']=='AUTHOR_KERNEL_PASS_PENDING_PEER' and len(authorv['sources'])==1
assert authorv['sources'][0]['sha256']==sha(S)
for p in [A/'coord/LOCAL_ENVIRONMENT.json',A/'coord/tasks/DS-003-DISJOINT-CORRIDORS.md',A/'research/git_deepseek/DS-003-disjoint-corridors/TARGET.md',A/'research/git_deepseek/DS-003-disjoint-corridors/REPORT.md',S.with_name('DisjointCorridors_prev.lean'),Path('/Users/zeng/Lean4D-worktrees/integration/coord/tasks/DS-003-DISJOINT-CORRIDORS.md')]:pin(p)
assert read(C/'root-acceptance.json')['status']=='ROOT_ACCEPTED'
for p in [C/'canonical-actual-loader.json',C/'canonical-unchanged-inputs.json',C/'root-acceptance.json']:pin(p)
bank=read(C/'canonical-actual-loader.json');frozen=read(C/'canonical-unchanged-inputs.json')
EV=W/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=False);OBJ.mkdir()
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2)+'\n')
tool=Path(read(A/'coord/LOCAL_ENVIRONMENT.json')['lean']);pin(tool,authorv['tool_sha256'])
paths=[OBJ,tool.parents[1]/'lib/lean']+sorted((L/'stable435/formal/.lake/packages').glob('*/.lake/build/lib/lean'))
assert not any((p/'DisjointCorridors.olean').exists() for p in paths[1:])
assert all(not str(p).startswith(str(A)) for p in paths)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','LANG','LC_ALL','TZ'}}
env['LEAN_PATH']=':'.join(map(str,paths));env['PYTHONDONTWRITEBYTECODE']='1'
version=subprocess.check_output([str(tool),'--version'],env=env,text=True).strip();assert version==authorv['tool_version']
save('environment.json',{'tool':str(tool),'LEAN_PATH':env['LEAN_PATH'],'cwd':str(W),'source':str(S),'scope':'NONAUTHOR fresh1 finalDS003 only, nativeMathlib read-only, no author/development/failedPrev fallback','empty_target_prefix':not list(OBJ.iterdir())})
runs=[]
def run(label,p,out=None):
 cmd=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 cmd+=['--root='+str(S.parent),str(p),'-o',str(out)] if out else ['--stdin']
 t=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else p.read_text(),text=True,capture_output=True,timeout=300)
 s=r.stdout+r.stderr;log=EV/(label+'.log');log.write_text(s)
 runs.append({'label':label,'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-t,'input_sha256':sha(p),'log_sha256':sha(log),'object_sha256':sha(out) if out and out.is_file() else None});save('runs.json',runs)
 print(label,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-9000:]
 if out:assert not s
 return s
prior=EV/'prior-reader.txt'
prior.write_text('''import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Maps.Basic
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
#check Lean.collectAxioms
#check Lean.Compiler.getImplementedBy?
''')
plog=run('prior-loader',prior);old=dict(l.split('\t')[1:] for l in plog.splitlines() if l.startswith('LOAD\t'))
assert not any(m.startswith(('DisjointCorridors','Poincare4D','DifferentialGeometry')) for m in old)
pairs={};extra=[]
for m,sel in old.items():
 obj=Path(sel).resolve(strict=True);rel=m.replace('.','/')+'.lean'
 if '/.lake/build/lib/lean/' in str(obj):src=Path(str(obj).split('/.lake/build/lib/lean/')[0])/rel
 else:
  src=next((p for p in [tool.parents[1]/'src/lean'/rel,tool.parents[1]/'src/lean/lake'/rel] if p.is_file()))
 assert src.is_file(),m
 row={'selected_object':sel,'physical_object':str(obj),'object_sha256':sha(obj),'source':str(src),'source_sha256':sha(src)}
 if m in bank:
  assert str(obj)==bank[m]['physical_object'] and sha(obj)==bank[m]['sha256'],('old object drift',m)
  expected=frozen.get(str(src),frozen.get(str(src.resolve())))
  assert expected is not None and sha(src)==expected,('old source drift',m)
  row['provenance']='EXACT_ACCEPTED860_NATIVE_SOURCE_MAIN_REUSE_NOT_REBUILT'
 else:
  row['provenance']='CURRENT_NATIVE_SOURCE_MAIN_SNAPSHOT_NOT_RECONFIRMED';extra.append(m)
 pin(src);pin(obj)
 for suffix in ['.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  q=obj.with_suffix(suffix)
  if q.is_file():pin(q)
 pairs[m]=row
save('inherited-source-object-pairs.json',pairs);save('native-current-only-provenance.json',{m:pairs[m] for m in extra})
reader=EV/'audit-reader.txt'
reader.write_text('''import DisjointCorridors
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `DisjointCorridors then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe target {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#check @DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings
#check @DisjointCorridors.exists_disjoint_corridors_of_isClosedEmbedding
''')
for p in [Path(__file__),W/'PRE_REVIEW.md',EV/'environment.json',prior,reader]:pin(p)
save('hashes-before.json',controls)
run('DisjointCorridors',S,OBJ/'DisjointCorridors.olean')
s=run('native-all-owned',reader);actual={};decls=[]
for l in s.splitlines():
 if l.startswith('LOAD\t'):
  _,m,p=l.split('\t');assert m not in actual;actual[m]=p
 elif l.startswith('DECL\t'):
  _,m,n,i,p,a=l.split('\t');decls.append({'module':m,'name':n,'internal':i=='true','private':p=='true','axioms':a})
assert set(actual)==set(old)|{'DisjointCorridors'}
assert actual['DisjointCorridors']==str(OBJ/'DisjointCorridors.olean')
assert all(actual[m]==p for m,p in old.items())
assert len({d['name'] for d in decls})==len(decls) and len(decls)>0
save('actual-loader.json',actual);save('all-owned.json',decls)
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
v={'status':'NONAUTHOR_FRESH1_ALL_OWNED_PASS','task':'DS-003-DISJOINT-CORRIDORS','reviewer':'Codex internal nonauthor source review, not DeepSeek or Claude reciprocal acceptance','finished_utc':datetime.now(timezone.utc).isoformat(),'source':str(S),'source_sha256':sha(S),'source_lines':len(S.read_text().splitlines()),'tool_version':version,'fresh_whole_sources':1,'source_zero_diagnostics':True,'all_owned_count':len(decls),'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'private':sum(d['private'] for d in decls),'generated_internal':sum(d['internal'] for d in decls),'standard_three_axioms_only':True,'strict_safety':True,'all_private_generated_included':True,'actual_loader_count':len(actual),'old_source_main_pairs':len(old),'accepted860_old_pairs':len(old)-len(extra),'current_native_not_reconfirmed':extra,'hash_controls':len(controls),'all_hashes_fixed':True,'empty_fresh_target_prefix':True,'author_target_fallback':False,'failed_prev_imported_or_compiled':False,'no_research_prerequisites':True,'old_library_rebuilt':False,'old_all_owned_reaudited':False,'closed_embedding_LF_disjoint_image_hypotheses_explicit':True,'local_flatness_normal_tubes_B_S2_claimed':False,'author_receipt_verified_source_not_blind_status':True,'objects':{'DisjointCorridors':{'source':str(S),'source_sha256':sha(S),'path':str(OBJ/'DisjointCorridors.olean'),'sha256':sha(OBJ/'DisjointCorridors.olean')}},'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','ordinary_public','private','generated_internal','actual_loader_count','hash_controls','current_native_not_reconfirmed']},indent=2),flush=True)
