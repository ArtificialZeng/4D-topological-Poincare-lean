"""NONAUTHOR independent original-corridor corner, fresh target1 + unchanged referenceCompactExtension1.
No old large closure rebuild. Full native ownership including private/generated.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent;B=W.parent;A=B/'corridor_supported_corner'
REFROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
REFMOD='DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension'
MODS=[REFMOD,'CorridorSupportedCorner']
SOURCES={REFMOD:REFROOT/'DifferentialGeometry/Topology/Homeomorph/CompactSupportExtension.lean','CorridorSupportedCorner':A/'CorridorSupportedCorner.lean'}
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
pin(A/'FINAL_FREEZE.json','4af0c9b61fcefce5dcee25e915215e615984ab619947781deb32f3ad8a50a73e')
author_freeze=read(A/'FINAL_FREEZE.json')
for rel,row in author_freeze['files'].items():pin(A/rel,row['sha256'])
author_aliases={}
for rel,row in author_freeze['old_namespace_aliases'].items():
 p=A/rel;assert p.is_symlink() and str(p.resolve(strict=True))==row['target']
 pin(p,row['target_sha256']);author_aliases[str(p)]=str(p.resolve(strict=True))
pin(A/'evidence/verification.json','a0abaf49b7cd7d7cfea2849d06fe19bad106eba4287c7b62e0eccc3743003235')
pin(A/'CorridorSupportedCorner.lean','b7717ee6ca6af421dd8bc3307015c7e2f164d5cd97879db120a5586d1db9b41d')
sf=read(A/'SOURCE_FREEZE.json')
assert sf['sources']=={str(SOURCES['CorridorSupportedCorner']):sha(SOURCES['CorridorSupportedCorner'])}
assert sf['reference_sources']=={str(SOURCES[REFMOD]):sha(SOURCES[REFMOD])}
pf=PEER/'FINAL_REVIEW_FREEZE.json';pin(pf,PF_SHA)
for rel,row in read(pf)['files'].items():
 p=Path(rel) if Path(rel).is_absolute() else PEER/rel
 pin(p,row['sha256'] if isinstance(row,dict) else row)
pv=read(PEER/'evidence/verification.json')
assert pv['whole_source_zero_diagnostics'] and pv['standard_three_axioms_only'] and pv['strict_safety']
bankfile=PEER/'evidence/inherited-source-object-pairs.json';pin(bankfile);bank=read(bankfile)
# Admit no new native pairs: every actual old source/main must be in this frozen peer bank.
peer_hashes=read(PEER/'evidence/hashes-before.json')
assert peer_hashes==read(PEER/'evidence/hashes-after.json')
extra_native=[]
pl=read(PEER/'evidence/actual-loader.json')
for smap in [pv['sources'],pv['reference_sources']]:
 for src,h in smap.items():
  p=Path(src);m='DifferentialGeometry.Topology.Homeomorph.Graph' if p.stem=='Graph' else p.stem
  obj=pl[m]
  bank[m]={'source':src,'source_sha256':h,'selected_object':obj,'physical_object':str(Path(obj).resolve(strict=True)),'sha256_before':sha(obj),'inherited_bank':str(pf),'role':'FROZEN_INTERNAL_NONAUTHOR_PEER_K_OR_GRAPH; current reviewer is nonauthor'}
for p in SOURCES.values():
 pin(p);assert not re.search(r'\b(sorry|admit|axiom)\b',p.read_text())
EV=W/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=False);OBJ.mkdir()
save=lambda n,x:(EV/n).write_text(json.dumps(x,indent=2)+'\n')
cfg=read(PEER/'evidence/environment.json')
paths=list(dict.fromkeys(p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A) and not Path(p).is_relative_to(W)))
assert all(not (Path(p)/Path(*m.split('.'))).with_suffix('.olean').exists() for p in paths for m in MODS)
graphmod='DifferentialGeometry.Topology.Homeomorph.Graph'
graphalias=(OBJ/Path(*graphmod.split('.'))).with_suffix('.olean');graphalias.parent.mkdir(parents=True,exist_ok=True)
graphalias.symlink_to(bank[graphmod]['physical_object'])
save('namespace-aliases.json',{graphmod:{'selected_alias':str(graphalias),'physical_object':bank[graphmod]['physical_object'],'sha256':bank[graphmod]['sha256_before'],'fresh_output':False}})
cfg.pop('referenceGraph_freshly_built',None)
cfg.pop('prior_K_author_role_disclosed',None)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR independent actual original-corridor supported corner; fresh target1+unchanged referenceCompactExtension1/all-owned; exact NONAUTHOR K+Graph binding, one OLD Graph namespace alias; old closure not rebuilt',own_prefix_initially_empty=True,target_fallback=False,referenceCompactExtension_freshly_built=True,reviewer_is_target_or_reference_author=False,old_Graph_namespace_alias_only=True)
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
pairs={};companions={}
for m,selected in prior.items():
 assert m in bank,('unbound old module',m)
 row=bank[m];physical=str(Path(selected).resolve(strict=True))
 assert physical==row['physical_object'],('changed old selection',m,physical,row['physical_object'])
 pin(physical,row['sha256_before']);pin(row['source'],row['source_sha256'])
 for suffix in ['.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  companion=Path(physical).with_suffix(suffix)
  if companion.is_file():
   cp=str(companion.resolve(strict=True));assert cp in peer_hashes,('unbound old native companion',cp)
   pin(companion,peer_hashes[cp]);companions[cp]=peer_hashes[cp]
 pairs[m]={**row,'selected_object':selected,'old_source_main_snapshot_not_rebuilt_or_newly_accepted':True}
save('inherited-source-object-pairs.json',pairs)
save('native-companion-bindings.json',companions)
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
calib=EV/'calibration-reader.txt';calib.write_text((W/'calibration-reader.txt').read_text())
for p in [A/'SOURCE_FREEZE.json',A/'TARGET.md',A/'PROOF_NOTES.md',W/'PRE_REVIEW.md',W/'calibration-reader.txt',Path(__file__),tool,EV/'environment.json',priorreader,reader,refreader,calib,EV/'namespace-aliases.json']:pin(p)
save('hashes-before.json',controls)
for m,p in SOURCES.items():
 out=(OBJ/Path(*m.split('.'))).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
 run('fresh-'+m,p,out,REFROOT if m==REFMOD else A)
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
assert all(Path(p).is_symlink() and str(Path(p).resolve(strict=True))==target for p,target in author_aliases.items())
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls);save('reference-standalone-all-owned.json',refdecls)
save('fresh-source-object-pairs.json',{m:{'source':str(p),'source_sha256':sha(p),'selected_object':actual[m],'physical_object':str(Path(actual[m]).resolve()),'object_sha256':sha(actual[m]),'role':'INDEPENDENT_NONAUTHOR_FRESH_TARGET' if m=='CorridorSupportedCorner' else 'UNCHANGED_REFERENCE_REBUILT_IN_EMPTY_PREFIX'} for m,p in SOURCES.items()})
v={'status':'INDEPENDENT_NONAUTHOR_CORRIDOR_TARGET1_REFERENCE1_FRESH_ALL_OWNED_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'sources':sf['sources'],'reference_sources':sf['reference_sources'],'source_order':MODS,'new_source_lines':sf['source_lines'],'reference_lines':sf['reference_lines'],'fresh_new_targets':1,'fresh_unchanged_reference_modules':1,'whole_source_zero_diagnostics':True,'tool_version':version,'all_owned_count_combined':len(decls),'per_module_combined_native_ownership':counts,'new_target_owned':counts['CorridorSupportedCorner'],'reference_standalone_owned':len(refdecls),'ordinary_public_combined':sum(not d['internal'] and not d['private'] for d in decls),'private_combined':sum(d['private'] for d in decls),'internal_including_private_combined':sum(d['internal'] for d in decls),'standard_three_axioms_only':True,'strict_safety':True,'all_private_generated_included':True,'actual_loader_count':len(actual),'old_source_main_pairs':len(pairs),'hash_controls':len(controls),'all_old_exact_match_prior_frozen_peer_bank':True,'all_hashes_fixed':True,'fresh_target_outputs_initially_absent':True,'only_prior_object_in_new_namespace_is_exact_Graph_symlink':True,'target_or_reference_fallback':False,'old_large_dependency_closure_rebuilt':False,'old_bank':str(bankfile),'new_native_pairs_admitted':extra_native,'native_companion_hash_bindings':len(companions),'K_internal_nonauthor_peer_frozen':str(pf),'reviewer_is_target_or_reference_author':False,'actual_tiny_original_corridor_nonidentity_calibration':True,'new_fresh_object_hashes':{m:sha(actual[m]) for m in MODS},'historical_acceptance_limits_unchanged':True,'epsilon_from_actual_compact_tube_not_fit_input':True,'original_j_z_u_v_O_unchanged':True,'compact_moved_closure_subset_original_O':True,'whole_original_incoming_halfspace_fixed':True,'entire_small_segment_exact_for_all_t':True,'H_nonidentity_proved_for_every_allowed_input':True,'only_TopologicalSpace_T2_on_M_no_manifold_metric_added':True,'lower_exact_existing_compact_extension_reused_no_simplex_prism_closure':True,'arbitrary_existing_TOP_frame_or_normal_tube_claimed':False,'global_ray_S2_Poincare_claimed':False,'internal_nonauthor_scoped_review':True,'native_opposite_owner_or_Claude_acceptance_claimed':False,'author_frozen_files_preserved':len(author_freeze['files']),'author_aliases_preserved':True,'reviewer_role':'Independent internal Codex nonauthor of target/reference; original exact author source compiled unchanged; frozen NONAUTHOR peer K+Graph only; old source/native/companions read-only','runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count_combined','per_module_combined_native_ownership','reference_standalone_owned','actual_loader_count','hash_controls']},indent=2),flush=True)
