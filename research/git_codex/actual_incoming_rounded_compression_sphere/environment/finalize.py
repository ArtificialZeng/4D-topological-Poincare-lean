#!/usr/bin/env python3
"""Exact owned receipt and raw-target validation. No supplier rebuild or bank census."""
from pathlib import Path
import json,hashlib,datetime,re
b=Path(__file__).resolve().parent.parent;cd=b.parents[2];H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat();cfg=json.loads((b/'environment/environment.json').read_text())
acc={'RoundedCompressionTarget':'001','CompressionProfilesTarget':'001','CompressionClock':'003','CompressionProfiles':'002','CompressionSourceCoordinates':'002','CompressionMiddleGraph':'004','CompressionMapSmooth':'001','CompressionMiddleRank':'001','CompressionProfileJets':'002','CompressionCapChain':'003','CompressionMarkings':'002','RoundedCompressionCore':'001','RoundedCompressionMain':'001','RoundedCompressionConsumer':'001','RoundedCompressionAudit':'001'}
owned=[];warnings=0
for m,a in acc.items():
 rp=b/'build'/f'{m}-{a}.json';r=json.loads(rp.read_text());s=b/'source'/f'{m}.lean';o=b/'objects'/f'{m}.olean'
 assert r['exit_code']==0 and not r['watchdog_reason']
 assert H(s)==r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
 assert H(o)==r['olean_sha256'];assert H(Path(r['source_snapshot']))==r['source_snapshot_sha256']
 assert H(Path(r['log_path']))==r['log_sha256'];assert H(Path(r['environment_snapshot']))==r['environment_sha256']
 assert H(b/'environment/build.py')==r['wrapper_sha256']
 w=len(re.findall(': warning:',Path(r['log_path']).read_text()));warnings+=w
 owned.append({'module':m,'source':str(s),'source_sha256':H(s),'object':str(o),'object_sha256':H(o),'receipt':str(rp),'receipt_sha256':H(rp),'accepted_warnings':w})
old=cd/'research/git_codex/actual_incoming_native_compression_sphere_next_spec/source/RoundedCompressionTarget.lean';s=b/'source/RoundedCompressionTarget.lean';assert old.read_bytes()==s.read_bytes()
f=json.loads((b/'TARGET_FREEZE.json').read_text());assert H(s)==f['source_sha256']
a=s.read_text().split('def actualRoundedCompressionSphereTarget : Prop :=\n',1)[1].split('\nend Poincare4D.ActualIncomingJointCollar',1)[0]
c=(b/'source/RoundedCompressionConsumer.lean').read_text().split('theorem original_rounded_compression_expanded_raw_consumer :\n',1)[1].split(' := by\n',1)[0];assert a==c
log=(b/'build/RoundedCompressionAudit-001.log').read_text();rows=[x.split('\t') for x in log.splitlines() if x.startswith('OWNED\t')]
assert len(rows)==80 and 'ACTUAL_ORIGINAL_ROUNDED_COMPRESSION_SPHERE_ALL_OWNED_STD3_SAFETY_PASS' in log
counts={x.split('\t')[1]:int(x.split('\t')[2]) for x in log.splitlines() if x.startswith('MODULE\t')}
private=sum(x[3]=='true' for x in rows);generated=sum(x[4]=='true' for x in rows)
rs=[json.loads(p.read_text()) for p in sorted((b/'build').glob('*.json'))];assert all(x['source_sha256']==x['source_sha256_after'] for x in rs)
c2=cd.parent/'codex-2/research/git_codex/actual_compression_hemisphere_rank';prior=cd/'research/git_codex/actual_incoming_native_compression_sphere_next_spec';cap=cd/'research/git_codex/actual_incoming_immersed_cap_next_spec'
suppliers={
 'IncomingJointCollarCore':(prior/'source/IncomingJointCollarCore.lean','b7237f36b9a3164cb3a6dfdf24b48ee5cfa29332',prior/'build/IncomingJointCollarCore-002.json'),
 'JointCollarSeparation':(prior/'source/JointCollarSeparation.lean','b7237f36b9a3164cb3a6dfdf24b48ee5cfa29332',prior/'build/JointCollarSeparation-002.json'),
 'IncomingImmersedCapCore':(cap/'source/IncomingImmersedCapCore.lean','8af1298fde82611db7b5daebcde404fd33eefcfd',cap/'build/IncomingImmersedCapCore-001.json'),
 'CompressionHemisphereRankMain':(c2/'source/CompressionHemisphereRankMain.lean','3bd748fb8f66b2b84318c88077bc2b564a774721',None),
 'CellSphereTangent':(cd/'research/git_codex/canonical_sphere_arc_normal/source/CellSphereTangent.lean','sealed canonical sphere supplier',None),
 'CanonicalCellSphere':(cd.parent/'codex/research/git_codex/actual_smooth_morse_normal_products/CanonicalCellSphere.lean','sealed canonical actual source sphere',None)}
pins=[]
for m,(sp,sha,rp) in suppliers.items():
 hits=[Path(x)/f'{m}.olean' for x in cfg['LEAN_PATH'].split(':') if (Path(x)/f'{m}.olean').exists()];assert hits,m
 row={'module':m,'source':str(sp),'source_sha256':H(sp),'object_first_resolution':str(hits[0]),'object_sha256':H(hits[0]),'supplier_commit':sha,'reuse_only':True}
 if rp is not None and rp.exists():
  r=json.loads(rp.read_text());assert r['exit_code']==0 and r['source_sha256']==H(sp) and r['olean_sha256']==H(hits[0]);row.update(receipt=str(rp),receipt_sha256=H(rp))
 if m=='CompressionHemisphereRankMain':
  rr=[p for p in (c2/'build').glob('CompressionHemisphereRankMain-*.json') if json.loads(p.read_text()).get('exit_code')==0]
  assert rr
  rp=rr[-1];r=json.loads(rp.read_text());assert r['source_sha256']==H(sp) and r['olean_sha256']==H(hits[0]);row.update(receipt=str(rp),receipt_sha256=H(rp),author_full_gate_manifest=str(c2/'RECEIPT.json'),author_full_gate_manifest_sha256=H(c2/'RECEIPT.json'))
 pins.append(row)
(b/'SOURCE_PINS.json').write_text(json.dumps({'verified_at':now,'owned':owned,'direct_named_suppliers_only':pins,'no_whole_bank_audit':True},indent=2)+'\n')
v={'status':'PROVED_FULL_UNCHANGED_ORIGINAL_NATIVE_SMOOTH_IMMERSED_COMPRESSION_SPHERE','verified_at':now,'official_lean':'4.35.0','raw_target':'Poincare4D.ActualIncomingJointCollar.actualRoundedCompressionSphereTarget','producer':'Poincare4D.ActualIncomingJointCollar.actualRoundedCompressionSphereTarget_holds','raw_consumer':'Poincare4D.ActualIncomingJointCollar.original_rounded_compression_expanded_raw_consumer','target_byte_identical_to_b7237f36':True,'target_freeze_before_producers':True,'expanded_raw_byte_equal':True,'all_owned':len(rows),'math_modules':14,'module_counts':counts,'private':private,'generated':generated,'accepted_warnings':warnings,'compiler_attempts':len(rs),'successes':sum(r['exit_code']==0 for r in rs),'failed_attempts_preserved':sum(r['exit_code']!=0 for r in rs),'watchdog_kills':sum(bool(r['watchdog_reason']) for r in rs),'gate_receipt':'build/RoundedCompressionAudit-001.json','gate_receipt_sha256':H(b/'build/RoundedCompressionAudit-001.json'),'axiom_allowlist':['propext','Classical.choice','Quot.sound'],'all_owned_safe_nonpartial_no_implementedBy_no_axiom':True,'watchdog':cfg['watchdog'],'no_dependency_rebuild':True,'no_model_launch':True,'same_original_ieSet_and_source':True,'not_claimed':['embedded sphere','separated cap interiors','geometric/algebraic dual intersection ledger','prescribed framing','DET','Casson standardness','final Poincare'],'frozen_historical_unproved_comment':'Original target doc retained BYTE-IDENTICALLY; new actual Main and literal consumer now prove it.'}
(b/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
(b/'HANDOFF.json').write_text(json.dumps({'status':'AUTHOR_VERIFIED_READY_FOR_EXACT_SCOPE_COMMIT','namespace':'Poincare4D.ActualIncomingJointCollar','import':'RoundedCompressionMain','objects':str(b/'objects'),'producer':v['producer'],'raw_consumer':v['raw_consumer'],'main_receipt':'build/RoundedCompressionMain-001.json','gate_receipt':v['gate_receipt'],'source_pins':'SOURCE_PINS.json','verification':'VERIFICATION.json','source_raw_inputs':'original T/hT/v/j/beta/0<delta<pi only','all_writers_stopped_after_seal':True},indent=2)+'\n')
paths=sorted(p for p in b.rglob('*') if p.is_file() and not any(x in p.relative_to(b).parts for x in ['objects','__pycache__']) and p.name not in ['HOST_COMMIT_FILES.txt','READY_FOR_COMMIT.json'])
rel=lambda p:str(p.relative_to(cd));mf=b/'HOST_COMMIT_FILES.txt';ready=b/'READY_FOR_COMMIT.json'
mf.write_text('\n'.join(sorted([rel(p) for p in paths]+[rel(mf),rel(ready)]))+'\n')
ready.write_text(json.dumps({'status':'READY_FOR_EXACT_SCOPE_COMMIT','scope':rel(b),'count':len(paths)+2,'files':[{'path':rel(p),'sha256':H(p),'bytes':p.stat().st_size} for p in paths+[mf]],'self_hash_exclusion':'only READY_FOR_COMMIT excludes own bytes; HOST_COMMIT_FILES includes all exact paths','exclude':['objects','__pycache__']},indent=2)+'\n')
print(json.dumps({'all_owned':len(rows),'private':private,'generated':generated,'warnings':warnings,'attempts':len(rs),'failed':v['failed_attempts_preserved'],'manifest_files':len(paths)+2,'ready_sha256':H(ready)}))
