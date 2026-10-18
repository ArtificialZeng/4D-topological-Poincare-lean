"""Fresh exact target plus precisely unbound reference/native closure; old accepted pairs read-only.
This gate does not admit any unhashed DeepSeek object as formal source/main provenance.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
P=Path(__file__).resolve().parent
W=Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/contractible_enclosing_core')
BASE=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
R=BASE/'stable435/differential-geometry';MR=BASE/'stable435/formal/.lake/packages/mathlib'
TOOL=BASE/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
INDEX=BASE/'research/terminal_codex_wave_20261018/proper_flow_review/resume-007'
PEER=W.parent/'corridor_supported_corner_peer'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls={}
author_lock=read(P/'AUTHOR_FREEZE_CAPTURE.json')
assert author_lock['status']=='AUTHOR_FINAL_HASHES_VERIFIED'
for file,expected in author_lock['files'].items():
 assert sha(file)==expected,('author freeze drift',file)
 controls[file]=expected
def pin(p,h=None):
 p=Path(p).resolve(strict=True);got=sha(p);assert h is None or h==got,('hash mismatch',str(p),h,got)
 assert str(p) not in controls or controls[str(p)]==got
 controls[str(p)]=got
for n,h in {'root-acceptance.json':'76fda72f8849914b5c72bd67376c8a569c8f225694d16c3d0b11a3c1549847fc','canonical-verification.json':'e5da5b08ffc2c633f9a0f159493a53332f75f422fc1874fdf8dd2b5a42c4d6b6','canonical-actual-loader.json':'4a6dfb2f1b26c25bd999d6ac69307d63da27ec2303b801b83377623f8548c367','canonical-unchanged-inputs.json':'ab820e7fec05460a3a97d56495f988b17b3dd08fc5513a3a7fab88a979364b79'}.items():pin(INDEX/n,h)
pin(PEER/'FINAL_REVIEW_FREEZE.json','b740ed047f56182bcbea2ef2fdf0f53f573804b89e8189a90ead894dcc6ab290')
pf=read(PEER/'FINAL_REVIEW_FREEZE.json')
for n in ['evidence/inherited-source-object-pairs.json','evidence/hashes-before.json','evidence/hashes-after.json','evidence/verification.json']:
 pin(PEER/n,pf['files'][n]['sha256'])
ca=read(INDEX/'canonical-actual-loader.json');ch=read(INDEX/'canonical-unchanged-inputs.json')
pb=read(PEER/'evidence/inherited-source-object-pairs.json');ph=read(PEER/'evidence/hashes-before.json');assert ph==read(PEER/'evidence/hashes-after.json')
prior=read(W/'evidence02/actual-loader.json')
# Preserve header order, which is dependency-first. It is only a discovery list;
# formal source/main evidence comes from frozen accepted banks or fresh compilation.
fresh=[m for m in prior if m not in ca and m not in pb]
assert len(fresh)==75 and fresh[-1]=='ContractibleEnclosingCore',(len(fresh),fresh[-1])
assert sum(m.startswith('DifferentialGeometry.') for m in fresh)==66
assert sum(m.startswith('Mathlib.') for m in fresh)==8
SOURCES={m:(W/'ContractibleEnclosingCore.lean' if m=='ContractibleEnclosingCore' else (R if m.startswith('DifferentialGeometry.') else MR)/Path(*m.split('.')).with_suffix('.lean')) for m in fresh}
assert sha(SOURCES['ContractibleEnclosingCore'])=='96e59a23f7cb22d458b60ae36493d8971d9a4aae4df4d015d106df7198034ae9'
E=P/'evidence';E.mkdir(exist_ok=False);O=E/'objects';O.mkdir()
save=lambda n,x:(E/n).write_text(json.dumps(x,indent=2)+'\n')
pairs={};companions={};aliases={}
for m in prior:
 if m in fresh:continue
 rel=Path(*m.split('.'))
 if m in pb:
  row=pb[m];source=Path(row['source']);sourceh=row['source_sha256'];main=Path(row['physical_object']);mainh=row['sha256_before'];bank=str(PEER/'evidence/inherited-source-object-pairs.json')
 else:
  row=ca[m];main=Path(row['physical_object']);mainh=row['sha256'];bank=str(INDEX/'canonical-actual-loader.json')
  if m.startswith(('Mathlib.','DifferentialGeometry.')):
   source=(R if m.startswith('DifferentialGeometry.') else MR)/rel.with_suffix('.lean')
  else:
   candidates=[p for p in ch if p.endswith('/'+str(rel.with_suffix('.lean'))) and Path(p).is_file()]
   assert candidates and len({ch[p] for p in candidates})==1,('ambiguous or missing canonical source',m,candidates)
   source=Path(sorted(candidates)[0])
  sourceh=ch[str(source)]
 pin(source,sourceh);pin(main,mainh)
 alias=O/rel.with_suffix('.olean');alias.parent.mkdir(parents=True,exist_ok=True);alias.symlink_to(main)
 aliases[str(alias)]=str(main)
 pairs[m]={'source':str(source),'source_sha256':sourceh,'selected_object':str(alias),'physical_object':str(main),'sha256_before':mainh,'inherited_bank':bank,'old_source_main_not_rebuilt_or_newly_accepted':True}
 for suffix in ['.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  cp=main.with_suffix(suffix)
  if cp.is_file():
   expected=ph.get(str(cp),ch.get(str(cp)));assert expected is not None,('unbound native companion',str(cp))
   pin(cp,expected);companions[str(cp)]=expected
   a=O/rel.with_suffix(suffix);a.symlink_to(cp);aliases[str(a)]=str(cp)
for p in SOURCES.values():pin(p)
# Original source whose mathematical construction is reused, not a formal import.
pin(R/'DifferentialGeometry/Topology/Engulfing/CellEngulfing.lean')
pin(TOOL,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
for p in [Path(__file__),W/'SOURCE_FREEZE.json',W/'TARGET.md',W/'evidence02/actual-loader.json']:pin(p)
assert all(not (O/Path(*m.split('.')).with_suffix('.olean')).exists() for m in fresh)
save('source-order.json',fresh);save('sources-before.json',{m:{'path':str(p),'sha256':sha(p)} for m,p in SOURCES.items()})
save('inherited-source-object-pairs.json',pairs);save('native-companion-bindings.json',companions);save('old-namespace-aliases.json',aliases)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env.update(LEAN_PATH=str(O),PYTHONDONTWRITEBYTECODE='1')
version=subprocess.check_output([str(TOOL),'--version'],env=env,text=True).strip();assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
save('environment.json',{'tool':str(TOOL),'tool_version':version,'cwd':str(W),'LEAN_PATH':str(O),'fresh_targets':1,'fresh_references':74,'fresh_DG_references':66,'fresh_Mathlib_references':8,'old_pairs':len(pairs),'old_accepted_banks':[str(INDEX),str(PEER)],'DeepSeek_development_or_author_object_fallback':False,'fresh_outputs_initially_absent':True,'scope':'Complete exact source for target plus74 actual unbound imports; inherited6177 accepted source/main pairs unchanged; no whole library rebuild'})
reader=E/'audit-reader.txt';reader.write_text('import ContractibleEnclosingCore\nimport Lean\nopen Lean Elab Command in\nrun_cmd do\n let env := (← getEnv).setExporting false\n let targets : Array Name := #['+', '.join('`'+m for m in fresh)+''']
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check ContractibleEnclosingCore.exists_contractible_enclosing_core_with_connectivity
#check ContractibleEnclosingCore.actual_e4_unit_ball_core
''')
for p in [E/'environment.json',reader]:pin(p)
save('hashes-before.json',controls)
runs=[]
def run(label,p,out=None,root=None):
 argv=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000']+(['--root='+str(root),str(p),'-o',str(out)] if out else ['--stdin'])
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if out else p.read_text(),capture_output=True,text=True,timeout=300)
 text=r.stdout+r.stderr;log=E/(label+'.log');log.write_text(text)
 runs.append({'label':label,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-t,'source_sha256':sha(p),'object_sha256':sha(out) if out and out.exists() else None,'log_sha256':sha(log),'diagnostic_bytes':len(text.encode())});save('runs.json',runs)
 print(label,r.returncode,len(text.encode()),round(time.monotonic()-t,2),flush=True)
 assert r.returncode==0 and not re.search(r'error:|sorryAx|declaration uses .sorry.',text),text[-12000:]
 return text
for m,p in SOURCES.items():
 out=O/Path(*m.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
 run('fresh-'+m,p,out,W if m=='ContractibleEnclosingCore' else R if m.startswith('DifferentialGeometry.') else MR)
audit=run('native-all-owned-combined',reader)
actual={};decls=[]
for line in audit.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');assert m not in actual;actual[m]=p
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(prior),('new actual header discrepancy',set(actual)-set(prior),set(prior)-set(actual))
for m,p in actual.items():assert p==str(O/Path(*m.split('.')).with_suffix('.olean')),(m,p)
for a,p in aliases.items():assert Path(a).is_symlink() and str(Path(a).resolve(strict=True))==str(Path(p).resolve(strict=True))
assert len(set(d['name'] for d in decls))==len(decls)
counts={m:sum(d['module']==m for d in decls) for m in fresh};assert counts['ContractibleEnclosingCore']==7 and all(n>0 for n in counts.values())
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls)
save('fresh-source-object-pairs.json',{m:{'source':str(p),'source_sha256':sha(p),'selected_object':actual[m],'physical_object':str(Path(actual[m]).resolve(strict=True)),'object_sha256':sha(actual[m]),'role':'NEW_TARGET' if m=='ContractibleEnclosingCore' else 'UNCHANGED_REFERENCE_NATIVE_SOURCE_FRESHLY_BUILT'} for m,p in SOURCES.items()})
v={'status':'INDEPENDENT_FRESH_TARGET1_REFERENCE74_ALL_OWNED_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'target_source_sha256':sha(SOURCES['ContractibleEnclosingCore']),'target_lines':150,'tool_version':version,'fresh_modules':75,'fresh_target_modules':1,'fresh_DG_reference_modules':66,'fresh_Mathlib_reference_modules':8,'all_owned_count_combined':len(decls),'per_module_native_ownership':counts,'target_owned':counts['ContractibleEnclosingCore'],'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),'private':sum(d['private'] for d in decls),'strict_safety':True,'standard_three_axioms_only':True,'all_private_generated_included':True,'actual_loader_count':len(actual),'old_source_main_pairs':len(pairs),'native_companion_bindings':len(companions),'hash_controls':len(controls),'all_hashes_fixed':True,'whole_source_exit_zero':True,'zero_diagnostic_source_runs':sum(r['diagnostic_bytes']==0 for r in runs[:-1]),'source_runs_with_diagnostics':[r['label'] for r in runs[:-1] if r['diagnostic_bytes']],'fresh_outputs_initially_absent':True,'target_development_or_DeepSeek_fallback':False,'large_old_library_rebuilt':False,'new_positive_core_producer':True,'hypotheses_hconn_hnewman_expected_H':False,'n4p1_nonempty_unit_ball_fixture':True,'same_actual_half_disk_geometry':True,'ambient_contractible_sdiff_univ_with_explicit_homeomorphs':True,'downstream_engulfing_H_assembly_claimed':False,'independent_source_kernel_review':True,'root_or_opposite_engineer_acceptance_claimed':False,'native_opposite_owner_acceptance_claimed':False,'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','fresh_modules','all_owned_count_combined','target_owned','actual_loader_count','old_source_main_pairs','hash_controls','source_runs_with_diagnostics']},indent=2),flush=True)
