from pathlib import Path
import os,json,hashlib,subprocess
w=Path(__file__).resolve().parents[2];d=w/'development/local';out=d/'final';out.mkdir(exist_ok=False);obj=out/'objects';obj.mkdir();cfg=json.loads((d/'environment.json').read_text());tool=cfg['tool']
paths=cfg['LEAN_PATH'].split(':');paths=[str(obj)]+[p for p in paths if Path(p).resolve()!= (d/'objects').resolve()];env=os.environ.copy();env['LEAN_PATH']=':'.join(paths);env.pop('LEAN_SYSROOT',None)
cfg.update(LEAN_PATH=env['LEAN_PATH'],scope='Fresh exact new5 sources only, empty own5 target prefix, all owned private/generated constants audited. Import-only compat source/proof text hashes locked. Old normalized sample prerequisites are provisional/author checked, not promoted by this gate. Accepted local ambient factorization peer cache reused read-only; no whole old closure rebuild.');(out/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
mods=['FlatSourceOpenTransport','FlatCollarGermCompression','FlatCollarGermTransport','CompactModelWindow','ParameterLocalGermExtension'];sources={m: w/'compat'/f'{m}.lean' if m.startswith('Flat') else w/f'{m}.lean' for m in mods};sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();srcsha={str(p):sha(p) for p in sources.values()};runs=[]
for m,p in sources.items():
 cmd=[tool,'-DmaxHeartbeats=2000000','--root='+str(p.parent),str(p),'-o',str(obj/f'{m}.olean')];r=subprocess.run(cmd,cwd=p.parent,env=env,text=True,capture_output=True);log=r.stdout+r.stderr;(out/f'{m}.log').write_text(log);runs.append({'module':m,'source':str(p),'argv':cmd,'exit_code':r.returncode,'diagnostics':log})
 if r.returncode or log.strip():print(log);raise SystemExit('Fresh whole compile failed or has diagnostics: '+m)
code=''.join('import '+m+'\n' for m in mods)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`FlatSourceOpenTransport, `FlatCollarGermCompression, `FlatCollarGermTransport, `CompactModelWindow, `ParameterLocalGermExtension]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
'''
(out/'AllOwned.lean').write_text(code);a=subprocess.run([tool,'--stdin'],input=code,cwd=w,env=env,text=True,capture_output=True);(out/'axioms.log').write_text(a.stdout+a.stderr)
if a.returncode:print(a.stdout+a.stderr);raise SystemExit(a.returncode)
loaders=[l.split('\t',2)[1:] for l in a.stdout.splitlines() if l.startswith('LOAD\t')];decl=[l.split('\t')[1:] for l in a.stdout.splitlines() if l.startswith('DECL\t')];lm=dict(loaders)
(out/'actual-loader.json').write_text(json.dumps(loaders,indent=2)+'\n');(out/'all-owned.json').write_text(json.dumps(decl,indent=2)+'\n')
for m in mods:assert lm[m]==str(obj/f'{m}.olean'),(m,lm[m])
assert 'Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract' not in lm
assert 'LashofHandleContract' in lm
for p,h in srcsha.items():assert sha(Path(p))==h
compat=json.loads((w/'compat/IMPORT_ONLY_MANIFEST.json').read_text())
for rec in compat['files']:
 assert sha(Path(rec['original']))==rec['original_sha256'];assert sha(Path(rec['compat']))==rec['compat_sha256']
 body=lambda p:''.join(x for x in Path(p).read_text().splitlines(True) if not x.startswith('import '))
 assert body(rec['original'])==body(rec['compat'])
legacy=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');codex=Path('/Users/zeng/Lean4D-worktrees/codex')
deps={
 'NormalizedHandleExtension':(codex/'research/git_codex/normalized_handle_extension/NormalizedHandleExtension.lean','CX001 actual author proof; peer acceptance still open'),
 'LocalRegularAmbientFactorization':(legacy/'research/terminal_codex_wave_20261018/parametric_compactification/resume-017/LocalRegularAmbientFactorization.lean','ROOT_ACCEPTED nonauthor peer cache'),
 'SampleCollarRegions':(legacy/'research/parallel_codex/lashof_initial_collar_patch/SampleCollarRegions.lean','original author fresh sample; peer acceptance still open'),
 'TwoStageHandleExtension':(legacy/'research/parallel_codex/lashof_two_stage_handle_extension/TwoStageHandleExtension.lean','frozen development producer; acceptance still open'),
 'SeamGoodPosition':(legacy/'research/parallel_codex/lashof_seam_good_position/SeamGoodPosition.lean','frozen development producer; acceptance still open'),
 'ParameterBaseChange':(legacy/'research/parallel_codex/regular_family_time_pasting/ParameterBaseChange.lean','author fresh time-pasting batch; peer acceptance not claimed'),
 'RegularFamilyTimePasting':(legacy/'research/parallel_codex/regular_family_time_pasting/RegularFamilyTimePasting.lean','author fresh time-pasting batch; peer acceptance not claimed'),
 'LashofHandleContract':(legacy/'research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean','original accepted flat contract identity, not duplicate canonical-qualified module')}
records={}
for m,(s,role) in deps.items():
 if m not in lm:continue
 p=Path(lm[m]);records[m]={'source':str(s),'source_sha256':sha(s),'selected_object':str(p),'physical_object':str(p.resolve()),'object_sha256':sha(p),'role':role}
counts={m:sum(x[0]==m for x in decl) for m in mods};v={'status':'AUTHOR_FRESH5_ALL_OWNED_PASS_PENDING_PEER_AND_PROVISIONAL_PREREQUISITES','tool':tool,'tool_version':subprocess.check_output([tool,'--version'],text=True).strip(),'source_order':mods,'source_sha256':srcsha,'fresh_targets':5,'runs':runs,'whole_zero_diagnostics':True,'all_owned_count':len(decl),'per_module_owned':counts,'public_count':sum(x[2]=='false' and x[3]=='false' for x in decl),'all_axioms_exit':a.returncode,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'all_owned_safe':True,'actual_loader_count':len(loaders),'new5_exact_fresh_loader':True,'single_flat_contract_identity':True,'direct_reused_dependencies':records,'compat_nonimport_bodies_byte_identical':True,'source_hashes_unchanged':True,'old_closure_rebuilt':False,'objects':str(obj),'proof_target_object_sha256':sha(obj/'ParameterLocalGermExtension.olean'),'peer_review_complete':False,'full_global_CX101_proved':False,'commit':None}
(out/'verification.json').write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n');print(json.dumps({'status':v['status'],'all_owned':len(decl),'per_module_owned':counts,'public':v['public_count'],'verification':str(out/'verification.json')},ensure_ascii=False,indent=2))
