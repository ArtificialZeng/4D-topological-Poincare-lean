"""Codex internal nonauthor fresh3/all-owned; accepted old loader pairs reused read-only.
No old proof rebuild/all-declaration recensus; no development target fallback.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
LEGACY=Path(json.loads((ROOT/'coord/LOCAL_ENVIRONMENT.json').read_text())['legacy_root'])
AUTHOR=ROOT/'research/parallel_codex/regular_family_time_pasting'
OLD_AUTHOR=LEGACY/'research/parallel_codex/regular_family_time_pasting'
P=LEGACY/'research/terminal_codex_wave_20261018/periodic_lift/resume-016'
EV=W/'evidence';OBJ=EV/'objects'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).resolve())
def full(p,base=ROOT):
 p=Path(p)
 return p if p.is_absolute() else LEGACY/p if str(p).startswith(('research/','stable435/','toolchains/')) else base/p
def clean(s):
 out=[];i=0;depth=0
 while i<len(s):
  if s.startswith('/-',i):depth+=1;i+=2
  elif depth and s.startswith('-/',i):depth-=1;i+=2
  elif depth:i+=1
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s)if j<0 else j;out.append('\n')
  else:out.append(s[i]);i+=1
 return ''.join(out)
def imports(p):
 out=[];pre=False
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out.extend(m[1].split())
 if not pre and 'Init'not in out:out.insert(0,'Init')
 return out
assert not EV.exists()
aff=read(OLD_AUTHOR/'FINAL_FREEZE.json')
assert aff['status']=='AUTHOR_FINAL_FROZEN'
author_files={OLD_AUTHOR/n:h for n,h in aff['files'].items()}
assert all(sha(p)==h for p,h in author_files.items()), 'Historical author manifest changed'
assert sha(OLD_AUTHOR/'evidence/verification.json')==aff['verification_sha256']
assert sha(AUTHOR/'FINAL_FREEZE.json')==sha(OLD_AUTHOR/'FINAL_FREEZE.json')
sf=read(W/'SOURCE_FREEZE.json');MODS=sf['source_order']
assert MODS==['ParameterBaseChange','ClosedCoverLocalHomeomorph','RegularFamilyTimePasting']
receipt=read(P/'root-acceptance.json');assert receipt['status']=='ROOT_ACCEPTED'
assert sha(P/'verification.json')==receipt['verification_sha256']
assert sha(P/'REPORT.md')==receipt['report_sha256']
assert sha(P/'FINAL_REVIEW_FREEZE.json')==receipt['final_freeze_sha256']
ff=read(P/'FINAL_REVIEW_FREEZE.json');inv=ff.get('files',ff.get('artifacts'))
fixed={full(n,P).resolve():(h['sha256']if isinstance(h,dict)else h)for n,h in inv.items()}
controls={Path(__file__),W/'SOURCE_FREEZE.json',W/'PRE_REVIEW.md',W/'environment.json',AUTHOR/'SOURCE_FREEZE.json',AUTHOR/'FINAL_FREEZE.json',AUTHOR/'REPORT.md',AUTHOR/'HANDOFF.md',ROOT/'coord/LOCAL_ENVIRONMENT.json',
 P/'root-acceptance.json',P/'verification.json',P/'REPORT.md',P/'FINAL_REVIEW_FREEZE.json'}
for n in ['evidence/real-headers.json','evidence/actual-loader.json','evidence/hashes-before.json','evidence/hashes-after.json']:
 p=(P/n).resolve();assert sha(p)==fixed[str(p)]if str(p)in fixed else sha(p)==fixed[p]
 controls.add(p)
assert read(P/'evidence/hashes-before.json')==read(P/'evidence/hashes-after.json')
bank={full(n).resolve():h for n,h in read(P/'evidence/hashes-after.json').items()};bank.update(fixed)
headers=read(P/'evidence/real-headers.json');prior=read(P/'evidence/actual-loader.json')
sources={m:LEGACY/d['source']for m,d in headers.items()}
for m,d in sf['sources'].items():
 p=ROOT/d['source'];assert sha(p)==d['sha256']
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',clean(p.read_text()))
 sources[m]=p
resolved={};edges={}
def visit(m):
 if m in resolved:return
 p=sources[m].resolve();resolved[m]=p;edges[m]=imports(p)
 for d in edges[m]:visit(d)
for m in MODS:visit(m)
cfg=read(W/'environment.json');base=list(map(Path,cfg['LEAN_PATH'].split(':')))
assert all(p.is_dir()for p in base)
assert all(not(p/(m+'.olean')).exists()for p in base for m in MODS)
assert not any(p.is_relative_to(W)for p in base)
tracked=set(resolved.values())|controls|set(author_files)|{OLD_AUTHOR/'FINAL_FREEZE.json',Path(cfg['tool'])};matched={}
for m in MODS:
 assert resolved[m].is_relative_to(ROOT) and not resolved[m].is_relative_to(LEGACY), 'New target must be actual own-worktree source'
for m,s in resolved.items():
 if m in MODS:continue
 frag=Path(*m.split('.')).with_suffix('.olean')
 p=next((d/frag for d in base if(d/frag).is_file()),None);assert p,('no object',m)
 q=p.resolve();d=prior[m]
 assert q==Path(d.get('physical_object',d.get('resolved_path',d['selected_path']))).resolve(),('accepted path',m)
 assert sha(q)==d['sha256']==bank[q],('accepted object hash',m)
 assert sha(s)==bank[s],('accepted source hash',m)
 tracked.add(q);artifacts={rel(q):sha(q)}
 # Old native companion digests remain authenticated by the accepted peer; only
 # actual research object companions are rehashed, not the whole old native cache.
 if '/research/'in str(q):
  for a in {q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}:
   if a.is_file():
    a=a.resolve();assert sha(a)==bank[a],('research companion',m,str(a));tracked.add(a);artifacts[rel(a)]=sha(a)
 matched[m]=dict(source=rel(s),source_sha256=sha(s),selected_path=str(p),physical_object=str(q),sha256=sha(q),
  accepted_peer=rel(P),artifacts_rehashed=artifacts,reused_readonly_not_freshly_built=True)
for d in [ROOT/'stable435/formal',LEGACY/'stable435/formal',LEGACY/'stable435/differential-geometry',*[p for p in(LEGACY/'stable435/formal/.lake/packages').iterdir()if p.is_dir()]]:
 for n in ['lean-toolchain','lakefile.lean','lakefile.toml','lake-manifest.json']:
  if(d/n).is_file():tracked.add((d/n).resolve())
EV.mkdir();OBJ.mkdir();assert not list(OBJ.iterdir())
save=lambda n,d:(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
cfg['LEAN_PATH']=':'.join(map(str,[OBJ,*base]));save('environment.json',cfg);tracked.add(EV/'environment.json')
env=os.environ.copy()
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
env['LEAN_PATH']=cfg['LEAN_PATH']
version=subprocess.check_output([cfg['tool'],'--version'],env=env,text=True).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
(EV/'compiler-version.log').write_text(version+'\n');tracked.add(EV/'compiler-version.log')
save('real-headers.json',{m:dict(source=rel(p),imports=edges[m])for m,p in resolved.items()})
save('accepted-prerequisite-pairs.json',matched)
save('accepted-receipt.json',dict(peer=rel(P),receipt_sha256=sha(P/'root-acceptance.json'),verification_sha256=sha(P/'verification.json'),final_freeze_sha256=sha(P/'FINAL_REVIEW_FREEZE.json')))
loader='''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 liftIO do
  for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
prior_input=EV/'PriorLoader.lean';deps=list(dict.fromkeys(d for m in MODS for d in edges[m]if d not in MODS))
prior_input.write_text(''.join('import '+m+'\n'for m in deps)+loader)
audit=EV/'AllOwned.lean';audit.write_text(''.join('import '+m+'\n'for m in MODS)+loader+'''
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`ParameterBaseChange, `ClosedCoverLocalHomeomorph, `RegularFamilyTimePasting]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    let impl := (Lean.Compiler.getImplementedBy? env n).isSome
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || impl then throwError "Rejected {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
''')
sig=EV/'Signatures.lean';sig.write_text('import RegularFamilyTimePasting\n'+''.join('#check @'+n+'\n'for n in [
 'LashofHandleContract.RegularFamily.reparam','LashofHandleContract.RegularFamily.atTime',
 'LashofHandleContract.RegularFamily.concatAt','LashofHandleContract.RegularFamily.concatAt_eval_of_le',
 'LashofHandleContract.RegularFamily.concatAt_eval_of_ge','LashofHandleContract.RegularFamily.concatAt_zero',
 'LashofHandleContract.RegularFamily.concatAt_one','LashofRegularTimePasting.leftTime_coe_of_le',
 'LashofRegularTimePasting.rightTime_coe_of_ge']))
tracked.update([prior_input,audit,sig]);snapshot=lambda:{rel(p):sha(p)for p in sorted(tracked)}
before=snapshot();save('hashes-before.json',before);runs=[]
def run(stage,p,out=None):
 cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 if out:cmd+=['--root='+str(p.parent),str(p),'-o',str(out)]
 else:cmd+=['--stdin']
 t=time.monotonic();r=subprocess.run(cmd,input=None if out else p.read_text(),cwd=cfg['cwd'],env=env,capture_output=True,text=True)
 log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 d=dict(stage=stage,command=cmd,exit_code=r.returncode,output_bytes=len(log.encode()),warning_count=log.count('warning:'),seconds=time.monotonic()-t)
 if out:d.update(source=rel(p),source_sha256=sha(p),object=rel(out),object_sha256=sha(out)if out.exists()else None)
 runs.append(d);save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 assert r.returncode==0 and not d['warning_count']and 'error:'not in log,log[-10000:]
 if out:assert not log
 return log
def loads(log):
 out={}
 for line in log.splitlines():
  if line.startswith('LOAD\t'):
   _,m,p=line.split('\t');assert m not in out
   out[m]=dict(selected_path=p,physical_object=str(Path(p).resolve()),sha256=sha(p))
 return out
old=loads(run('prior-loader',prior_input));assert set(old)==set(matched)
for m,d in old.items():assert all(d[k]==matched[m][k]for k in d)
save('prior-loader.json',old)
for m in MODS:run(m,resolved[m],OBJ/(m+'.olean'))
fresh={rel(p):sha(p)for p in OBJ.rglob('*')if p.is_file()and not p.is_symlink()};save('fresh-artifacts.json',fresh)
log=run('all-owned',audit);actual=loads(log);assert set(actual)==set(resolved)
for m,d in old.items():assert actual[m]==d
for m in MODS:assert actual[m]['selected_path']==actual[m]['physical_object']==str(OBJ/(m+'.olean'))
rows=[]
for line in log.splitlines():
 if line.startswith('DECL\t'):
  _,m,n,i,p,a=line.split('\t');axs=[q.strip()for q in a.strip('[]').split(',')if q.strip()]
  assert set(axs)<={'propext','Classical.choice','Quot.sound'}
  rows.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=axs))
assert rows and len(rows)==len({d['name']for d in rows})and all(any(d['module']==m for d in rows)for m in MODS)
counts={m:dict(all=sum(d['module']==m for d in rows),public=sum(d['module']==m and not d['internal']and not d['private']for d in rows),private=sum(d['module']==m and d['private']for d in rows),internal=sum(d['module']==m and d['internal']for d in rows))for m in MODS}
save('all-compiled-declarations.json',rows);save('module-census.json',counts);save('actual-loader.json',actual)
run('signatures',sig)
after=snapshot();save('hashes-after.json',after);assert before==after
for p,h in fresh.items():assert sha(ROOT/p)==h
v=dict(status='CODEX_INTERNAL_NONAUTHOR_FRESH3_ALL_OWNED_PASS_PENDING_CLAUDE_REVIEW',pass_=True,author_verification=False,independent_verification=True,codex_internal_review=True,claude_reciprocal_review=False,root_acceptance_claimed=False,
 recorded_utc=datetime.now(timezone.utc).isoformat(),mathematical_author='geometry_replacement',toolchain=version,
 source_order=MODS,fresh_whole_sources=3,whole_source_zero_diagnostics=True,all_compiled_declarations=len(rows),module_census=counts,
 public_count=sum(not d['internal']and not d['private']for d in rows),private_count=sum(d['private']for d in rows),internal_count=sum(d['internal']for d in rows),
 all_owned_private_generated_checked=True,own_axiom_unsafe_partial_implemented_by_rejected=True,allowed_axioms=['propext','Classical.choice','Quot.sound'],
 actual_loader_count=len(actual),real_source_headers=len(resolved),recursive_headers_exact_loader_match=True,accepted_old_pairs=len(old),
 accepted_research_modules=[m for m,d in old.items()if '/research/'in d['physical_object']],initially_empty_own_prefix=True,development_target_fallback=False,
 tracked_hash_count=len(before),hashes_unchanged=True,fresh_artifacts_unchanged=True,selected_old_source_and_main_object_pairs_rehashed=True,
 old_native_companions_rehashed=False,old_native_companions_bound_by_accepted_peer=True,old_proofs_rebuilt=False,old_declarations_recensused=False,
 generic_arbitrary_topological_parameter_source_target=True,arbitrary_continuous_parameter_base_change_produced=True,endpoint_slice_total_regularity_produced=True,
 arbitrary_cut_between_zero_and_one=True,whole_joining_face_equality_required=True,pasted_total_local_homeomorphism_produced=True,
 new_manifold_or_boundaryless_assumption=False,desired_pasted_regularity_assumed=False,actual_initial_patch_spatial_cover_proved=False,
 LashofB_proved=False,S2_proved=False,original_poincare_complete=False,source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),runs=runs)
v['pass']=v.pop('pass_');save('verification.json',v)
print('CODEX INTERNAL FINAL PASS',len(rows),len(actual),len(before),flush=True)
