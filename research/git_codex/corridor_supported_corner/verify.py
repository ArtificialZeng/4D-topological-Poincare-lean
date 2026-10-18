"""AUTHOR actual original-corridor corner, fresh target1 + unchanged referenceCompactExtension1.
No old large closure rebuild. Full native ownership including private/generated.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent;B=W.parent
REFROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
REFMOD='DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension'
MODS=[REFMOD,'CorridorSupportedCorner']
SOURCES={REFMOD:REFROOT/'DifferentialGeometry/Topology/Homeomorph/CompactSupportExtension.lean','CorridorSupportedCorner':W/'CorridorSupportedCorner.lean'}
PEER=B/'supported_corner_shear_peer'
PF_SHA='e4ba5964614161086bc21421fb15292ac8ba814eeac8a2de4d112c4292b2d44a'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls={}
def pin(p,expected=None):
 p=Path(p).resolve(strict=True);h=sha(p)
 assert expected is None or h==expected,('SHA',str(p),h,expected)
 assert str(p) not in controls or controls[str(p)]==h
 controls[str(p)]=h
sf=read(W/'SOURCE_FREEZE.json')
assert sf['sources']=={str(SOURCES['CorridorSupportedCorner']):sha(SOURCES['CorridorSupportedCorner'])}
assert sf['reference_sources']=={str(SOURCES[REFMOD]):sha(SOURCES[REFMOD])}
pf=PEER/'FINAL_REVIEW_FREEZE.json';pin(pf,PF_SHA)
for rel,row in read(pf)['files'].items():
 p=Path(rel) if Path(rel).is_absolute() else PEER/rel
 pin(p,row['sha256'] if isinstance(row,dict) else row)
pv=read(PEER/'evidence/verification.json')
assert pv['whole_source_zero_diagnostics'] and pv['standard_three_axioms_only'] and pv['strict_safety']
bankfile=PEER/'evidence/inherited-source-object-pairs.json';pin(bankfile);bank=read(bankfile)
# Exactly two newly reached native imports use the existing ROOT_ACCEPTED
# canonical loader/source inventory; no blanket new cache admission.
NATIVEINDEX=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/proper_flow_review/resume-007')
indexhashes={'root-acceptance.json':'76fda72f8849914b5c72bd67376c8a569c8f225694d16c3d0b11a3c1549847fc','canonical-verification.json':'e5da5b08ffc2c633f9a0f159493a53332f75f422fc1874fdf8dd2b5a42c4d6b6','canonical-actual-loader.json':'4a6dfb2f1b26c25bd999d6ac69307d63da27ec2303b801b83377623f8548c367','canonical-unchanged-inputs.json':'ab820e7fec05460a3a97d56495f988b17b3dd08fc5513a3a7fab88a979364b79'}
for n,h in indexhashes.items():pin(NATIVEINDEX/n,h)
ni=read(NATIVEINDEX/'canonical-actual-loader.json');nh=read(NATIVEINDEX/'canonical-unchanged-inputs.json')
extra_native=[]
pl=read(PEER/'evidence/actual-loader.json')
for smap in [pv['sources'],pv['reference_sources']]:
 for src,h in smap.items():
  p=Path(src);m='DifferentialGeometry.Topology.Homeomorph.Graph' if p.stem=='Graph' else p.stem
  obj=pl[m]
  bank[m]={'source':src,'source_sha256':h,'selected_object':obj,'physical_object':str(Path(obj).resolve(strict=True)),'sha256_before':sha(obj),'inherited_bank':str(pf),'role':'FROZEN_INTERNAL_NONAUTHOR_PEER_TARGET; prior K author role disclosed'}
for p in SOURCES.values():
 pin(p);assert not re.search(r'\b(sorry|admit|axiom)\b',p.read_text())
EV=W/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=False);OBJ.mkdir()
save=lambda n,x:(EV/n).write_text(json.dumps(x,indent=2)+'\n')
cfg=read(PEER/'evidence/environment.json')
paths=list(dict.fromkeys(p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W)))
assert all(not (Path(p)/Path(*m.split('.'))).with_suffix('.olean').exists() for p in paths for m in MODS)
graphmod='DifferentialGeometry.Topology.Homeomorph.Graph'
graphalias=(OBJ/Path(*graphmod.split('.'))).with_suffix('.olean');graphalias.parent.mkdir(parents=True,exist_ok=True)
graphalias.symlink_to(bank[graphmod]['physical_object'])
save('namespace-aliases.json',{graphmod:{'selected_alias':str(graphalias),'physical_object':bank[graphmod]['physical_object'],'sha256':bank[graphmod]['sha256_before'],'fresh_output':False}})
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='AUTHOR actual original-corridor supported corner; fresh target1+unchanged referenceCompactExtension1/all-owned; exact NONAUTHOR K+Graph binding, one OLD Graph namespace alias; old closure not rebuilt',own_prefix_initially_empty=True,target_fallback=False,referenceCompactExtension_freshly_built=True,prior_K_author_role_disclosed=True,old_Graph_namespace_alias_only=True)
save('environment.json',cfg)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env.update(LEAN_PATH=cfg['LEAN_PATH'],PYTHONDONTWRITEBYTECODE='1')
tool=Path(cfg['tool']).resolve(strict=True);version=subprocess.check_output([str(tool),'--version'],env=env,text=True,timeout=30).strip()
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
runs=[]
def run(label,p,out=None,root=None):
 argv=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 argv+=['--root='+str(root or p.parent),str(p),'-o',str(out)] if out else ['--stdin']
 start=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if out else p.read_text(),text=True,capture_output=True,timeout=300)
 txt=r.stdout+r.stderr;log=EV/(label+'.log');log.write_text(txt)
 runs.append({'label':label,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'input_sha256':sha(p),'log_sha256':sha(log),'object_sha256':sha(out) if out and out.exists() else None});save('runs.json',runs)
 print(label,r.returncode,len(txt.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',txt),txt[-12000:]
 if out:assert txt==''
 return txt
imports=list(dict.fromkeys(l for p in SOURCES.values() for l in p.read_text().splitlines() if l.startswith('import ') and l!='import '+REFMOD))
priorreader=EV/'prior-reader.txt';priorreader.write_text('\n'.join(imports)+'''\nimport Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
priorlog=run('prior-loader',priorreader)
prior=dict(l.split('\t')[1:] for l in priorlog.splitlines() if l.startswith('LOAD\t'))
assert not set(MODS).intersection(prior)
assert 'PolygonalCorner' in prior
pairs={}
for m,selected in prior.items():
 if m not in bank:
  assert m.startswith('Mathlib.') and m in ni,('unbound old module',m)
  nr=ni[m];obj=nr['physical_object']
  src=str(REFROOT.parent/'formal/.lake/packages/mathlib'/Path(*m.split('.')).with_suffix('.lean'))
  assert nh[obj]==nr['sha256']
  bank[m]={'source':src,'source_sha256':nh[src],'physical_object':obj,'sha256_before':nr['sha256'],'inherited_bank':str(NATIVEINDEX),'role':'EXACT newly reached native source/main from ROOT_ACCEPTED index; not rebuilt'}
  extra_native.append(m)
 row=bank[m];physical=str(Path(selected).resolve(strict=True))
 assert physical==row['physical_object'],('changed old selection',m,physical,row['physical_object'])
 pin(physical,row['sha256_before']);pin(row['source'],row['source_sha256'])
 pairs[m]={**row,'selected_object':selected,'old_source_main_snapshot_not_rebuilt_or_newly_accepted':True}
save('inherited-source-object-pairs.json',pairs)
def audittext(imports,targets):
 return '\n'.join('import '+m for m in imports)+'''\nimport Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #['''+', '.join('`'+m for m in targets)+''']
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
'''
reader=EV/'audit-reader.txt';reader.write_text(audittext(['CorridorSupportedCorner'],MODS)+'''#check LashofCorridorSupportedCorner.exists_scale_box_in_open
#check LashofCorridorSupportedCorner.rescale
#check LashofCorridorSupportedCorner.exists_corridor_supported_corner
''')
refreader=EV/'reference-standalone-audit-reader.txt';refreader.write_text(audittext([REFMOD],[REFMOD]))
calib=EV/'calibration-reader.txt';calib.write_text((W/'development/calibration-reader.txt').read_text())
for p in [W/'SOURCE_FREEZE.json',W/'TARGET.md',W/'PROOF_NOTES.md',Path(__file__),tool,EV/'environment.json',priorreader,reader,refreader,calib,EV/'namespace-aliases.json']:pin(p)
save('hashes-before.json',controls)
for m,p in SOURCES.items():
 out=(OBJ/Path(*m.split('.'))).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
 run('fresh-'+m,p,out,REFROOT if m==REFMOD else W)
audit=run('native-all-owned-combined',reader)
refaudit=run('native-all-owned-reference-standalone',refreader)
run('actual-tiny-original-corridor-calibration',calib)
def parse(txt):
 actual={};decls=[]
 for line in txt.splitlines():
  if line.startswith('LOAD\t'):
   _,m,p=line.split('\t');assert m not in actual;actual[m]=p
  elif line.startswith('DECL\t'):
   _,m,n,internal,private,axs=line.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
 return actual,decls
actual,decls=parse(audit);refactual,refdecls=parse(refaudit)
assert set(actual)==set(prior)|set(MODS)
for m in MODS:assert actual[m]==str((OBJ/Path(*m.split('.'))).with_suffix('.olean'))
for m,p in prior.items():assert actual[m]==p
for m,p in refactual.items():assert actual[m]==p
assert len({d['name'] for d in decls})==len(decls) and len(decls)>0
counts={m:sum(d['module']==m for d in decls) for m in MODS}
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls);save('reference-standalone-all-owned.json',refdecls)
save('fresh-source-object-pairs.json',{m:{'source':str(p),'source_sha256':sha(p),'selected_object':actual[m],'physical_object':str(Path(actual[m]).resolve()),'object_sha256':sha(actual[m]),'role':'AUTHOR_NEW_TARGET' if m=='CorridorSupportedCorner' else 'UNCHANGED_REFERENCE_REBUILT_IN_EMPTY_PREFIX'} for m,p in SOURCES.items()})
v={'status':'AUTHOR_CORRIDOR_TARGET1_REFERENCE1_FRESH_ALL_OWNED_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'sources':sf['sources'],'reference_sources':sf['reference_sources'],'source_order':MODS,'new_source_lines':sf['source_lines'],'reference_lines':sf['reference_lines'],'fresh_new_targets':1,'fresh_unchanged_reference_modules':1,'whole_source_zero_diagnostics':True,'tool_version':version,'all_owned_count_combined':len(decls),'per_module_combined_native_ownership':counts,'new_target_owned':counts['CorridorSupportedCorner'],'reference_standalone_owned':len(refdecls),'ordinary_public_combined':sum(not d['internal'] and not d['private'] for d in decls),'private_combined':sum(d['private'] for d in decls),'internal_including_private_combined':sum(d['internal'] for d in decls),'standard_three_axioms_only':True,'strict_safety':True,'all_private_generated_included':True,'actual_loader_count':len(actual),'old_source_main_pairs':len(pairs),'hash_controls':len(controls),'all_old_exact_match_prior_frozen_bank_or_accepted_native_index':True,'all_hashes_fixed':True,'fresh_target_outputs_initially_absent':True,'only_prior_object_in_new_namespace_is_exact_Graph_symlink':True,'target_or_reference_fallback':False,'old_large_dependency_closure_rebuilt':False,'old_bank':str(bankfile),'extra_native_pairs_exactly_matched_ROOT_ACCEPTED_index':extra_native,'prior_root_native_index':str(NATIVEINDEX),'K_internal_nonauthor_peer_frozen':str(pf),'prior_K_current_engineer_author_disclosed':True,'actual_tiny_original_corridor_nonidentity_calibration':True,'new_fresh_object_hashes':{m:sha(actual[m]) for m in MODS},'historical_acceptance_limits_unchanged':True,'epsilon_from_actual_compact_tube_not_fit_input':True,'original_j_z_u_v_O_unchanged':True,'compact_moved_closure_subset_original_O':True,'whole_original_incoming_halfspace_fixed':True,'entire_small_segment_exact_for_all_t':True,'H_nonidentity_proved_for_every_allowed_input':True,'only_TopologicalSpace_T2_on_M_no_manifold_metric_added':True,'lower_exact_existing_compact_extension_reused_no_simplex_prism_closure':True,'arbitrary_existing_TOP_frame_or_normal_tube_claimed':False,'global_ray_S2_Poincare_claimed':False,'nonauthor_or_opposite_acceptance_claimed':False,'author_role':'Codex new consumer author; unchanged reference CompactSupportExtension freshly compiled/all-owned; earlier K author consumes exact frozen NONAUTHOR peer K+Graph only; old native bindings read-only','runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count_combined','per_module_combined_native_ownership','reference_standalone_owned','actual_loader_count','hash_controls']},indent=2),flush=True)
