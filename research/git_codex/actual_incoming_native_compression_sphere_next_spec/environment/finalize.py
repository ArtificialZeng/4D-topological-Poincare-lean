#!/usr/bin/env python3
"""Validate only exact owned receipts and named direct suppliers; no dependency rebuild."""
from pathlib import Path
import datetime, hashlib, json, re
b=Path(__file__).resolve().parent.parent
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
config=json.loads((b/'environment/environment.json').read_text())
accepted={'JointCollarTarget':'002','JointCollarScalar':'002','JointCollarGeometry':'006','JointCollarSeparation':'002','IncomingJointCollarCore':'002','JointCollarConsumer':'001','RoundedCompressionTarget':'003','JointCollarAudit':'001'}
owned=[];warnings=0
for m,a in accepted.items():
 p=b/'build'/f'{m}-{a}.json';r=json.loads(p.read_text());s=b/'source'/f'{m}.lean';o=b/'objects'/f'{m}.olean'
 assert r['exit_code']==0 and not r['watchdog_reason']
 assert H(s)==r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
 assert H(o)==r['olean_sha256']
 assert H(Path(r['source_snapshot']))==r['source_snapshot_sha256']
 assert H(Path(r['log_path']))==r['log_sha256']
 assert H(Path(r['environment_snapshot']))==r['environment_sha256']
 assert H(b/'environment/build.py')==r['wrapper_sha256']
 w=len(re.findall(r': warning:',Path(r['log_path']).read_text()));warnings+=w
 owned.append({'module':m,'source':str(s),'source_sha256':H(s),'object':str(o),'object_sha256':H(o),'receipt':str(p),'receipt_sha256':H(p),'accepted_warnings':w})
s=(b/'source/JointCollarTarget.lean').read_text();c=(b/'source/JointCollarConsumer.lean').read_text()
a=s.split('def jointCollarTarget : Prop :=\n',1)[1].split('\n\n/-- Original-data consumer',1)[0]
z=s.split('def actualIncomingJointCollarTarget : Prop :=\n',1)[1].split('\nend Poincare4D.ActualIncomingJointCollar',1)[0]
assert a==c.split('theorem joint_collar_expanded_raw_consumer :\n',1)[1].split(' := by\n',1)[0]
assert z==c.split('theorem incoming_joint_collar_expanded_raw_consumer :\n',1)[1].split(' := by\n',1)[0]
frozen=json.loads((b/'TARGET_FREEZE.json').read_text());assert H(b/'source/JointCollarTarget.lean')==frozen['source_sha256']
gate=(b/'build/JointCollarAudit-001.log').read_text();assert 'COUNT\t44' in gate and 'ACTUAL_INCOMING_JOINT_COLLAR_ALL_OWNED_STD3_SAFETY_PASS' in gate
lines=[l.split('\t') for l in gate.splitlines() if l.startswith('OWNED\t')]
counts={q.split('\t')[1]:int(q.split('\t')[2]) for q in gate.splitlines() if q.startswith('MODULE\t')}
assert len(lines)==44
private=sum(x[3]=='true' for x in lines);generated=sum(x[4]=='true' for x in lines)
allr=[json.loads(p.read_text()) for p in sorted((b/'build').glob('*.json'))]
assert all(x['source_sha256']==x['source_sha256_after'] for x in allr)
cd=b.parents[2]; L=cd.parent/'claude'; C=cd.parent/'codex'
sources={
 'IncomingImmersedCapCore':(cd/'research/git_codex/actual_incoming_immersed_cap_next_spec/source/IncomingImmersedCapCore.lean','8af1298fde82611db7b5daebcde404fd33eefcfd'),
 'IncomingMarkedCut':(L/'research/git_claude/actual_incoming_native_cut_nullity/source/IncomingMarkedCut.lean','4a0dad20c31a432c039f2bc4e056725755e4e219'),
 'IncomingMarkedChartConsumer':(L/'research/git_claude/actual_incoming_native_cut_nullity/source/IncomingMarkedChartConsumer.lean','cf491aa76'),
 'CapCollarify':(L/'research/git_claude/native_torus_generator_immersed_cap/source/CapCollarify.lean','77d5c990f92501b4528867885720352fd025d806'),
 'ImmersedCap':(L/'research/git_claude/native_torus_generator_immersed_cap/source/ImmersedCap.lean','77d5c990f92501b4528867885720352fd025d806'),
 'CompressionSphereTarget':(L/'research/git_claude/actual_torus_compression_sphere/source/CompressionSphereTarget.lean','00515ffac1fa5949477958800fd55a04276ea2c7'),
 'CompressionSphere':(L/'research/git_claude/actual_torus_compression_sphere/source/CompressionSphere.lean','00515ffac1fa5949477958800fd55a04276ea2c7'),
 'CanonicalCellSphere':(C/'research/git_codex/actual_smooth_morse_normal_products/CanonicalCellSphere.lean','existing canonical source-sphere supplier')}
pins=[]
for m,(p,sha) in sources.items():
 assert p.exists(),p
 hits=[Path(q)/f'{m}.olean' for q in config['LEAN_PATH'].split(':') if (Path(q)/f'{m}.olean').exists()]
 assert hits,m
 pins.append({'module':m,'source':str(p),'source_sha256':H(p),'object_first_resolution':str(hits[0]),'object_sha256':H(hits[0]),'supplier_commit_locator':sha,'reuse_only_no_rebuild':True})
(b/'SOURCE_PINS.json').write_text(json.dumps({'recorded_at':now,'owned':owned,'direct_named_suppliers_only':pins,'no_whole_bank_audit':True},indent=2)+'\n')
rr=b/'build/RoundedCompressionTarget-003.json'
(b/'ROUNDED_TARGET_FREEZE.json').write_text(json.dumps({'recorded_at':now,'status':'NEXT_TARGET_UNPROVED','source':str(b/'source/RoundedCompressionTarget.lean'),'source_sha256':H(b/'source/RoundedCompressionTarget.lean'),'receipt':str(rr),'receipt_sha256':H(rr),'target':'Poincare4D.ActualIncomingJointCollar.actualRoundedCompressionSphereTarget','no_producer_claimed':True},indent=2)+'\n')
v={'status':'PROVED_ORIGINAL_NATIVE_JOINT_COLLAR_FAMILY_AND_TWO_DISJOINT_MARKED_COLLARS;ROUNDED_SPHERE_TARGET_ONLY', 'verified_at':now,'official_lean':'4.35.0','producer':'Poincare4D.ActualIncomingJointCollar.actualIncomingJointCollarTarget_holds','generic_leaf':'Poincare4D.ActualIncomingJointCollar.jointCollarTarget_holds','raw_consumer':'Poincare4D.ActualIncomingJointCollar.incoming_joint_collar_expanded_raw_consumer','target_frozen_before_core':True,'expanded_generic_raw_byte_equal':True,'expanded_original_raw_byte_equal':True,'all_owned':len(lines),'logical_math_modules':7,'module_counts':counts,'private':private,'internal_generated':generated,'accepted_warnings':warnings,'compiler_attempts':len(allr),'successes':sum(q['exit_code']==0 for q in allr),'failures_preserved':sum(q['exit_code']!=0 for q in allr),'watchdog_kills':sum(bool(q['watchdog_reason']) for q in allr),'gate_receipt':'build/JointCollarAudit-001.json','gate_receipt_sha256':H(b/'build/JointCollarAudit-001.json'),'axiom_allowlist':['propext','Classical.choice','Quot.sound'],'reject_owned_axiom_unsafe_partial_implementedBy':True,'watchdog':config['watchdog'],'no_dependency_rebuild':True,'no_model_dispatch':True,'no_foreign_source_writes':True,'not_proved':['whole smooth immersed compression sphere','two cap interiors separated','embedded cap/sphere','prescribed normal framing','algebraic dual/DET/Casson/final Poincare']}
(b/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
(b/'HANDOFF.json').write_text(json.dumps({'status':'AUTHOR_VERIFIED_READY_FOR_EXACT_SCOPE_COMMIT','namespace':'Poincare4D.ActualIncomingJointCollar','import':'IncomingJointCollarCore','objects':str(b/'objects'),'producer':v['producer'],'receipt':'build/IncomingJointCollarCore-002.json','gate':'build/JointCollarAudit-001.json','next_target_unproved':'RoundedCompressionTarget.lean:actualRoundedCompressionSphereTarget','sourcepins':'SOURCE_PINS.json','verification':'VERIFICATION.json','all_writers_stopped_after_seal':True,'index_not_used':True},indent=2)+'\n')
paths=sorted(p for p in b.rglob('*') if p.is_file() and not any(x in p.relative_to(b).parts for x in ['objects','__pycache__']) and p.name not in ['HOST_COMMIT_FILES.txt','READY_FOR_COMMIT.json'])
rel=lambda p:str(p.relative_to(cd))
manifest=b/'HOST_COMMIT_FILES.txt'; ready=b/'READY_FOR_COMMIT.json'
manifest.write_text('\n'.join(sorted([rel(p) for p in paths]+[rel(manifest),rel(ready)]))+'\n')
ready.write_text(json.dumps({'status':'READY_FOR_EXACT_SCOPE_HOST_COMMIT','count':len(paths)+2,'scope':rel(b),'files':[{'path':rel(p),'sha256':H(p),'bytes':p.stat().st_size} for p in paths+[manifest]],'self_manifest_exclusion':'READY_FOR_COMMIT excludes itself only; HOST_COMMIT_FILES includes itself and READY','exclude':['objects','__pycache__'],'no_git_executed':True},indent=2)+'\n')
print(json.dumps({'all_owned':len(lines),'private':private,'generated':generated,'accepted_warnings':warnings,'attempts':len(allr),'failures':v['failures_preserved'],'manifest_files':len(paths)+2,'ready_sha256':H(ready)}))
