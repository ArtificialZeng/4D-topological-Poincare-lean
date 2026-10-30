#!/usr/bin/env python3
"""Bounded source/receipt/object verification of exact finite planar whole-disk motion."""
from pathlib import Path
import json,hashlib,re,subprocess
root=Path(__file__).resolve().parent
repo=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
epath=root/'environment/environment.json';e=json.loads(epath.read_text())
pepath=root/'environment/parent_environment.json';pe=json.loads(pepath.read_text())
parent=root.parent/'actual_original_finite_source_foot_normalization'
rawreceipt=parent/'build/ActualFiniteSourceFootTarget-003.json';rd=json.loads(rawreceipt.read_text())
assert pepath.read_bytes()==Path(rd['environment_snapshot']).read_bytes()
assert e['LEAN_PATH']==str(root/'objects')+':'+pe['LEAN_PATH']
assert {k:v for k,v in e.items() if k!='LEAN_PATH'}=={k:v for k,v in pe.items() if k!='LEAN_PATH'}
assert sha(root/'environment/build.py')==rd['wrapper_sha256']=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==8589934592
assert not (root/'objects/DifferentialGeometry').exists()
assert all(not p.is_symlink() for p in (root/'objects').iterdir())
raw='e4b1c177ee83b33fbf5d0739351b67ee4f4623c6'
rawpath='research/git_codex/actual_original_finite_source_foot_normalization/source/ActualFiniteSourceFootTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+rawpath],cwd=repo)==(parent/'source/ActualFiniteSourceFootTarget.lean').read_bytes()
manifest=json.loads((root/'EXPLICIT_PROVIDERS.json').read_text())
assert manifest['frontier_differences']==[] and len(manifest['new'])==17 and len(manifest['frontier'])==29
motion=['PlanarProtectedRooms','PlanarTranslationLocal','PlanarTranslationMotion','PlanarDisjointCenters','PlanarCenterFamilies','PlanarBallScaling','PlanarWholeDiskMotion','FinitePlanarClosedDiskMain']
gates=['PlanarReferenceAuditA','PlanarReferenceAuditB','PlanarMotionAudit','FinitePlanarClosedDiskAudit']
mods=manifest['local_build_order']+motion+gates
assert set(mods)=={p.stem for p in (root/'source').glob('*.lean')}
final=[];attempts=[]
for m in mods:
 rs=sorted((root/'build').glob(m+'-*.json'));assert rs,m
 for f in rs:
  d=json.loads(f.read_text())
  assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']==sha(Path(d['source_snapshot']))
  assert sha(Path(d['log_path']))==d['log_sha256']
  assert sha(epath)==d['environment_sha256']==d['environment_sha256_after']==sha(Path(d['environment_snapshot']))
  assert sha(root/'environment/build.py')==d['wrapper_sha256']
  assert d['command'][0]==e['lean'] and '-DmaxHeartbeats=8000000' in d['command']
  attempts.append({'receipt':str(f.relative_to(root)),'receipt_sha256':sha(f),'exit_code':d['exit_code'],'source_snapshot_log_environment_wrapper_bound':True,'watchdog_reason':d.get('watchdog_reason')})
 f=rs[-1];d=json.loads(f.read_text());assert d['exit_code']==0 and not d.get('watchdog_reason'),m
 src=root/'source'/(m+'.lean')
 assert sha(src)==d['source_sha256']
 assert sha(Path(d['olean_path']))==d['olean_sha256']
 assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text()),m
 assert not re.search(r'\bsorry\b|\badmit\b|\baxiom\b|set_option\s+(maxHeartbeats|maxRecDepth)',src.read_text()),m
 final.append({'module':m,'receipt':str(f.relative_to(root)),'receipt_sha256':sha(f),'source_sha256':d['source_sha256'],'object_sha256':d['olean_sha256'],'exit_code':0,'warnings':0})
# Every freshly compiled unique provider preserves the validated mathematical body.
ports=[]
for x in manifest['new']:
 src=repo/x['source'];rp=repo/x['receipt'];obj=repo/x['object'];local=repo/x['local_source']
 assert sha(src)==x['source_sha256'] and sha(rp)==x['receipt_sha256'] and sha(obj)==x['object_sha256']
 old=json.loads(rp.read_text());assert old['exit_code']==0 and not old.get('watchdog_reason')
 assert old['source_sha256']==sha(src)==sha(Path(old['source_snapshot']))
 assert old['olean_sha256']==sha(obj) and old['command'][0]==e['lean']
 assert sha(Path(old['log_path']))==old['log_sha256']
 assert not re.search(r'warning:|error:|sorryAx',Path(old['log_path']).read_text())
 expected=src.read_text()
 for a,b in manifest['module_renames'].items():expected=expected.replace('import '+a+'\n','import '+b+'\n')
 assert local.read_text()==expected and sha(local)==x['local_source_sha256']
 ports.append({'original_module':x['module'],'local_module':x['local_module'],'original_source_sha256':sha(src),'original_receipt_sha256':sha(rp),'local_source_sha256':sha(local),'exact_import_only_rewrite':True,'fresh_official_local_compile':True})
def effective(m):
 rel=Path(*m.split('.')).with_suffix('.olean')
 return next(Path(p)/rel for p in e['LEAN_PATH'].split(':') if (Path(p)/rel).exists())
frontier=[]
for x in manifest['frontier']:
 obj=effective(x['module'])
 assert sha(obj)==x['object_sha256']==sha(Path(x['object']))
 frontier.append({'module':x['module'],'effective_object':str(obj),'object_sha256':sha(obj),'matches_validated_frontier':True})
assert rd['exit_code']==0 and not rd.get('watchdog_reason')
assert sha(parent/'source/ActualFiniteSourceFootTarget.lean')==rd['source_sha256']==sha(Path(rd['source_snapshot']))
assert sha(Path(rd['log_path']))==rd['log_sha256']
assert not re.search(r'warning:|error:|sorryAx',Path(rd['log_path']).read_text())
assert sha(effective('ActualFiniteSourceFootTarget'))==rd['olean_sha256']
rawbinding={'freeze':raw,'source':rawpath,'source_sha256':rd['source_sha256'],'receipt':str(rawreceipt),'receipt_sha256':sha(rawreceipt),'object':str(effective('ActualFiniteSourceFootTarget')),'object_sha256':rd['olean_sha256'],'source_log_object_frozen_bound':True}
# Primary mathlib inputs for the genuine finite-point room and compact ball collars.
ml=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
libs=[]
for m in ['Mathlib.Analysis.Normed.Module.Connected','Mathlib.Analysis.Normed.Module.Ball.Homeomorph','Mathlib.Analysis.Normed.Module.Ball.Pointwise','Mathlib.Topology.MetricSpace.Thickening','Mathlib.Topology.Separation.Connected','Mathlib.Data.Fintype.EquivFin']:
 src=ml/Path(*m.split('.')).with_suffix('.lean');obj=effective(m)
 libs.append({'module':m,'source':str(src),'source_sha256':sha(src),'effective_object':str(obj),'object_sha256':sha(obj),'fresh_compile':False})
packets=[];owned_names=set();totals=[0,0,0]
for m in gates:
 r=json.loads((root/next(x['receipt'] for x in final if x['module']==m)).read_text());log=Path(r['log_path']).read_text()
 g=re.search(r'ALL (\d+) private (\d+) generated (\d+)(?: CLOSURE (\d+))? STD3',log);assert g,m
 for j in range(3):totals[j]+=int(g[j+1])
 for line in log.splitlines():
  if line.startswith('AUDIT '):
   name=line.split()[2];assert name not in owned_names,name;owned_names.add(name)
 packets.append({'module':m,'all':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'closure':int(g[4]) if g[4] else None})
assert len(owned_names)==totals[0]
finalLog=Path(json.loads((root/next(x['receipt'] for x in final if x['module']=='FinitePlanarClosedDiskAudit')).read_text())['log_path']).read_text()
assert 'NO_REJECTED_NATIVE_INTERIOR_ALIAS' in finalLog
assert 'SUPPLIED Poincare4D.ActualFinitePlanarClosedDiskMotion.finitePlanarClosedDiskTarget_holds Poincare4D.ActualOriginalFiniteSourceFootNormalization.finitePlanarClosedDiskTarget' in finalLog
closure=packets[-1]['closure'];assert closure
out={'status':'AUTHOR_VERIFIED_EXACT_FINITE_PLANAR_WHOLE_CLOSED_DISK_MOTION','producer':'Poincare4D.ActualFinitePlanarClosedDiskMotion.finitePlanarClosedDiskTarget_holds','exact_frozen_target':'Poincare4D.ActualOriginalFiniteSourceFootNormalization.finitePlanarClosedDiskTarget','raw_binding':rawbinding,'all_owned':f'ALL{totals[0]}/private{totals[1]}/generated{totals[2]}/closure{closure}/std3','owned_packet_audits':packets,'actual_supplier_edges':len(re.findall(r'^USES ',finalLog,re.M)),'allowed_axioms':['propext','Classical.choice','Quot.sound'],'final_builds':final,'preserved_attempts':attempts,'explicit_provider_ports':ports,'unchanged_validated_frontier_objects':frontier,'native_library_bindings':libs,'parent_environment_snapshot_sha256':sha(pepath),'parent_aliases_provider_order_and_guards_preserved':True,'resource_limits':e['watchdog'],'all_labelled_closed_parameters':True,'literal_conjugating_exterior':True,'empty_label_case':True,'crossing_or_permuted_center_case':True,'actual_finite_protected_point_motions':True,'whole_ball_shrink_translate_expand':True,'assumed_successful_motion_or_corridor_or_PL_ball':False,'original_G_assembly_or_Whitney_framing_or_finite_block_standardness_claimed':False,'independent_review':'root pending; author validation only','verifier_sha256':sha(Path(__file__))}
(root/'VERIFICATION.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['all_owned'],len(final),'zero-warning modules',out['actual_supplier_edges'],'actual supplier edges; 17 faithful unique providers, 29 unchanged frontier objects')
