"""NONAUTHOR independent compactly supported shear, empty fresh target1 + referenceGraph1.
No old large closure rebuild. Full native ownership including private/generated.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent;B=W.parent;A=B/'supported_corner_shear'
REFROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
REFMOD='DifferentialGeometry.Topology.Homeomorph.Graph'
MODS=[REFMOD,'SupportedCornerShear']
SOURCES={REFMOD:REFROOT/'DifferentialGeometry/Topology/Homeomorph/Graph.lean','SupportedCornerShear':A/'SupportedCornerShear.lean'}
PEER=B/'polygonal_corner_straightening_peer'
PF_SHA='8796ae2b95554e15962c7330ad9c2f27e62e23b46e7362054061caae425e32cb'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls={}
def pin(p,expected=None):
 p=Path(p).resolve(strict=True);h=sha(p)
 assert expected is None or h==expected,('SHA',str(p),h,expected)
 assert str(p) not in controls or controls[str(p)]==h
 controls[str(p)]=h
pin(A/'FINAL_FREEZE.json','5de505bbddaa1a2875fca2c63fc2920adc0a36926e5a9a13d4487ae9b82e394f')
for rel,row in read(A/'FINAL_FREEZE.json')['files'].items():
 pin(A/rel,row['sha256'] if isinstance(row,dict) else row)
pin(A/'evidence/verification.json','fd5e55e2547a30a213a39de7b5f7e39be769bf4f491a8c176e0602dad19eb05f')
pin(A/'SupportedCornerShear.lean','25fcf7da8d7b2bfb716138f91bb4415614f7b5e1810787fb461f6f2e5567be7c')
sf=read(A/'SOURCE_FREEZE.json')
assert sf['sources']=={str(SOURCES['SupportedCornerShear']):sha(SOURCES['SupportedCornerShear'])}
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
extra_native=['Mathlib.Algebra.Order.Monoid.Canonical.Basic','Mathlib.Topology.Instances.Real.Lemmas']
for m in extra_native:
 row=ni[m];obj=row['physical_object']
 src=str(REFROOT.parent/'formal/.lake/packages/mathlib'/Path(*m.split('.')).with_suffix('.lean'))
 assert nh[obj]==row['sha256']
 bank[m]={'source':src,'source_sha256':nh[src],'physical_object':obj,'sha256_before':row['sha256'],'inherited_bank':str(NATIVEINDEX),'role':'EXACT_NEWLY_REACHED_NATIVE_PAIR_FROM_PRIOR_ROOT_ACCEPTED_INDEX; not rebuilt'}
pl=read(PEER/'evidence/actual-loader.json')
for s,h in read(PEER/'SOURCE_FREEZE.json')['sources'].items():
 p=Path(s);m=p.stem;obj=pl[m]
 bank[m]={'source':s,'source_sha256':h,'selected_object':obj,'physical_object':str(Path(obj).resolve(strict=True)),'sha256_before':sha(obj),'inherited_bank':str(pf),'role':'FROZEN_INTERNAL_NONAUTHOR_PEER_TARGET; current engineer prior author'}
for p in SOURCES.values():
 pin(p);assert not re.search(r'\b(sorry|admit|axiom)\b',p.read_text())
EV=W/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=False);OBJ.mkdir()
save=lambda n,x:(EV/n).write_text(json.dumps(x,indent=2)+'\n')
cfg=read(PEER/'evidence/environment.json')
paths=list(dict.fromkeys(p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A) and not Path(p).is_relative_to(W)))
assert all(not (Path(p)/Path(*m.split('.'))).with_suffix('.olean').exists() for p in paths for m in MODS)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR independent compactly supported actual E4 shear; emptyfresh target1+verbatim Graph1/all-owned; exact distinct Corner-peer/native provenance reused; no large old rebuild',own_prefix_initially_empty=True,target_fallback=False,referenceGraph_freshly_built=True,target_author_prior_corner_author_role_disclosed=True,reviewer_target_or_reference_author=False)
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
 assert m in bank,('unbound old module',m)
 row=bank[m];physical=str(Path(selected).resolve(strict=True))
 assert physical==row['physical_object'],('changed old selection',m,physical,row['physical_object'])
 pin(physical,row['sha256_before']);pin(row['source'],row['source_sha256'])
 for suffix in ['.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  companion=Path(physical).with_suffix(suffix)
  if companion.is_file():pin(companion)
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
reader=EV/'audit-reader.txt';reader.write_text(audittext(['SupportedCornerShear'],MODS)+'''#check LashofSupportedCornerShear.supportedShear
#check LashofSupportedCornerShear.supportedShear_fixed_nonpos
#check LashofSupportedCornerShear.supportedShear_axis_agreement
#check LashofSupportedCornerShear.supportedShear_fixed_outside
#check LashofSupportedCornerShear.isBounded_box
#check LashofSupportedCornerShear.isCompact_moved_closure
''')
refreader=EV/'reference-standalone-audit-reader.txt';refreader.write_text(audittext([REFMOD],[REFMOD]))
calib=EV/'calibration-reader.txt';calib.write_text((A/'evidence/calibration-reader.txt').read_text())
for p in [A/'SOURCE_FREEZE.json',A/'TARGET.md',A/'PROOF_NOTES.md',A/'REUSE_SNAPSHOT.json',W/'PRE_REVIEW.md',Path(__file__),tool,EV/'environment.json',priorreader,reader,refreader,calib]:pin(p)
save('hashes-before.json',controls)
for m,p in SOURCES.items():
 out=(OBJ/Path(*m.split('.'))).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
 run('fresh-'+m,p,out,REFROOT if m==REFMOD else A)
audit=run('native-all-owned-combined',reader)
refaudit=run('native-all-owned-reference-standalone',refreader)
run('actual-t1-nonidentity-exterior-incoming-calibration',calib)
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
save('fresh-source-object-pairs.json',{m:{'source':str(p),'source_sha256':sha(p),'selected_object':actual[m],'physical_object':str(Path(actual[m]).resolve()),'object_sha256':sha(actual[m]),'role':'INDEPENDENT_NONAUTHOR_FRESH_TARGET' if m=='SupportedCornerShear' else 'UNCHANGED_REFERENCE_REBUILT_IN_EMPTY_PREFIX'} for m,p in SOURCES.items()})
v={'status':'INDEPENDENT_NONAUTHOR_TARGET1_REFERENCE1_FRESH_ALL_OWNED_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'sources':sf['sources'],'reference_sources':sf['reference_sources'],'source_order':MODS,'new_source_lines':sf['source_lines'],'reference_lines':sf['reference_lines'],'fresh_new_targets':1,'fresh_unchanged_reference_modules':1,'whole_source_zero_diagnostics':True,'tool_version':version,'all_owned_count_combined':len(decls),'per_module_combined_native_ownership':counts,'new_target_owned':counts['SupportedCornerShear'],'reference_standalone_owned':len(refdecls),'ordinary_public_combined':sum(not d['internal'] and not d['private'] for d in decls),'private_combined':sum(d['private'] for d in decls),'internal_including_private_combined':sum(d['internal'] for d in decls),'standard_three_axioms_only':True,'strict_safety':True,'all_private_generated_included':True,'actual_loader_count':len(actual),'old_source_main_pairs':len(pairs),'hash_controls':len(controls),'all_old_exact_match_prior_frozen_bank':True,'all_hashes_fixed':True,'own_prefix_initially_empty':True,'target_or_reference_fallback':False,'old_large_dependency_closure_rebuilt':False,'old_bank':str(bankfile),'two_newly_reached_native_pairs_bound_to_prior_root_index':extra_native,'prior_root_native_index':str(NATIVEINDEX),'corner_internal_nonauthor_peer_frozen':str(pf),'target_author_prior_corner_authorship_disclosed':True,'reviewer_is_target_or_reference_author':False,'actual_t1_nonidentity_calibration':True,'actual_both_incoming_and_exterior_fixed_calibrations':True,'new_fresh_object_hashes':{m:sha(actual[m]) for m in MODS},'historical_acceptance_limits_unchanged':True,'complete_original_four_coordinate_box':True,'actual_forward_inverse_continuity_produced_by_reference':True,'exact_axis_and_x1_zero_cross_section_positiveShear_agreement':True,'full_open_collar_positiveShear_agreement_claimed':False,'compact_moved_closure_forward_inverse_and_bounded_box':True,'global_ray_tube_or_arbitrary_incoming_frame_claimed':False,'full_B_S2_Poincare_claimed':False,'internal_nonauthor_scoped_review':True,'root_or_opposite_Claude_acceptance_claimed':False,'DS_finite_shear_sequence_not_duplicated':True,'reviewer_role':'Codex internal NONAUTHOR of target/reference; whole unchanged Graph independently freshly compiled with target; earlier Corner distinct nonauthor peer reused; historical closure not upgraded','runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count_combined','per_module_combined_native_ownership','reference_standalone_owned','actual_loader_count','hash_controls']},indent=2),flush=True)
