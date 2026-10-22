import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
load=lambda p:json.loads(p.read_text())
tc=load(root/'environment/toolchain.json');assert tc['exit_code']==0 and 'version 4.35.0,' in tc['stdout'];assert sha(pathlib.Path(tc['command'][0]))==tc['lean_sha256']
task=load(root/'environment/task.json')
for f in task['files'].values(): assert sha(pathlib.Path(f['snapshot']))==f['sha256']
for entry in load(root/'environment/upstream-snapshot/SOURCE_PINS.json')['pins']:
 assert sha(pathlib.Path(entry['path']))==entry['sha256']
# Bind every locally compiled orientation prerequisite to its unchanged official bytes.
plan=load(root/'environment/dependency-plan.json')
for m,h in plan['source_hashes'].items():
 relative=m.replace('.','/')+'.lean'
 assert sha(root/'dependency_sources'/relative)==h
 assert sha(pathlib.Path(plan['official_source_root'])/relative)==h
import os
for relative,target in load(root/'environment/dependency-namespace-links.json').items():
 p=root/relative
 assert p.is_symlink() and os.readlink(p)==target and p.exists(),relative
freezes={}
for name in ['frozen-target.json','frozen-supported-target.json']:
 f=load(root/'environment'/name);assert sha(pathlib.Path(f['source']))==f['sha256'];assert sha(pathlib.Path(f['compiled_receipt']))==f['receipt_sha256'];assert load(pathlib.Path(f['compiled_receipt']))['exit_code']==0;freezes[name]=f
wrappers={sha(p) for p in (root/'environment').glob('*build*.py')}
receipts=[]
for p in sorted((root/'build').glob('*.json')):
 r=load(p)
 for name,key in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]: assert sha(pathlib.Path(r[name]))==r[key],(p,name)
 assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256'],p
 assert r['environment_sha256']==r['environment_sha256_after'],p
 assert r['wrapper_sha256'] in wrappers,p
 assert r['command'][0]==tc['command'][0] and '-DautoImplicit=false' in r['command'] and '-DmaxHeartbeats=8000000' in r['command'],p
 cfg=load(pathlib.Path(r['environment_snapshot']));assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==5*1024**3
 receipts.append((p,r))
owned_sources=list((root/'source').glob('*.lean'))+list((root/'dependency_sources').rglob('*.lean'))
for p in owned_sources:
 m=p.stem if p.parent==root/'source' else '.'.join(p.relative_to(root/'dependency_sources').with_suffix('').parts)
 matches=[(q,r) for q,r in receipts if r['module']==m and r['exit_code']==0 and r['source_sha256']==sha(p)];assert matches,p
 q,r=max(matches,key=lambda x:x[1]['finished_at']);assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256']
 if p.parent==root/'source' and not p.stem.startswith('Audit'): assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|Boundaryless)\b',p.read_text()),p
for s in load(root/'environment/reference-inputs.json'):
 for key in ['source','receipt','olean']:
  assert sha(pathlib.Path(s[key]))==s[key+'_sha256'];assert sha(pathlib.Path(s[key+'_snapshot']))==s[key+'_sha256']
 rr=load(pathlib.Path(s['receipt']));assert rr['exit_code']==0 and rr['source_sha256']==s['source_sha256'] and rr['olean_sha256']==s['olean_sha256']
 cfg=load(root/'environment/environment.json');first=next(pathlib.Path(p)/(s['module']+'.olean') for p in cfg['LEAN_PATH'].split(':') if (pathlib.Path(p)/(s['module']+'.olean')).exists());assert first.resolve()==pathlib.Path(s['olean']).resolve()
pred=load(root/'environment/predecessor-preservation.json');pm=pathlib.Path(pred['manifest']);assert sha(pm)==pred['manifest_sha256'];entries=load(pm)
for p,h in entries.items():assert sha(pm.parent/p)==h,p
checkpoints={}
for p in sorted(root.glob('CP*.json')):
 cp=load(p);assert cp['status']=='ACTUAL_COMPILED_STD3_SAFETY_PASS'
 for m,r in cp['records'].items():
  rp=pathlib.Path(r['receipt']);rr=load(rp);assert sha(rp)==r['receipt_sha256'];assert sha(pathlib.Path(r['source']))==r['source_sha256'];assert sha(pathlib.Path(rr['olean_path']))==r['olean_sha256']
 checkpoints[p.stem]=cp['audited_declarations']
gate='AuditOrientedSupported';gp=sorted((root/'build').glob(gate+'-*.json'))[-1];gr=load(gp);assert gr['exit_code']==0;log=pathlib.Path(gr['log_path']).read_text()
mods=set(re.findall(r'^MODULE\t([^\t]+)\t\d+$',log,re.M));expected={p.stem for p in (root/'source').glob('*.lean') if not p.stem.startswith('Audit')}|{'.'.join(p.relative_to(root/'dependency_sources').with_suffix('').parts) for p in (root/'dependency_sources').rglob('*.lean')};assert mods==expected,mods^expected
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1]);assert len(re.findall(r'^AUDIT\t',log,re.M))==count
assert 'GATE_CURRENT\t'+gate+'\t0' in log and 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
for p in (root/'source').glob('Audit*.lean'):
 if p.stem!=gate:assert 'GATE_IMPORTED\t'+p.stem+'\t0' in log
literal=[]
for file,target,consumer in [('OrientedPlumbingTarget.lean','actualOrientedPlumbingSignsTarget','rawActualOrientedSignsConsumer'),('OrientedSupportedTarget.lean','actualOrientedSupportedTarget','rawOrientedSupportedConsumer')]:
 s=(root/'source'/file).read_text().split('def '+target+' : Prop :=',1)[1].split('\nend ',1)[0].strip()
 c=(root/'source/RawOrientedConsumers.lean').read_text().split('theorem '+consumer+' :',1)[1].split(' := '+target+'_holds',1)[0].strip();assert s.split()==c.split(),consumer;literal.append(consumer)
firstcore=min(r['started_at'] for p,r in receipts if r['module']=='TriangularDeterminant');assert load(pathlib.Path(freezes['frozen-target.json']['compiled_receipt']))['finished_at']<firstcore
firstsupport=min(r['started_at'] for p,r in receipts if r['module']=='OrientedSupported');assert load(pathlib.Path(freezes['frozen-supported-target.json']['compiled_receipt']))['finished_at']<firstsupport
for e in load(root/'environment/named-model-inputs.json'):
 assert sha(pathlib.Path(e['source']))==e['source_sha256']
 assert sha(pathlib.Path(e['olean']))==e['olean_sha256']
 assert sha(pathlib.Path(e['receipt']))==e['receipt_sha256']
 assert load(pathlib.Path(e['receipt']))['exit_code']==0
result=dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='VERIFIED_ACTUAL_ORIENTED_SIGNS_AND_SAME_SUPPORTED_WITNESSES',receipts=len(receipts),successes=sum(r['exit_code']==0 for _,r in receipts),failures=sum(r['exit_code']!=0 for _,r in receipts),watchdog_failures=sum(bool(r['watchdog_reason']) for _,r in receipts),heartbeat_failures=sum('maximum number of heartbeats' in pathlib.Path(r['log_path']).read_text() for _,r in receipts),predecessor_files_verified=len(entries),pinned_supplier_triples=len(load(root/'environment/reference-inputs.json')),locally_recompiled_orientation_prerequisites=len(plan['modules']),checkpoints=checkpoints,all_owned_modules=len(expected),all_owned_declarations=count,literal_expanded_consumers=literal,gate_receipt=str(gp),ambient_orientation_explicit=True,positive_product_of_actual_normal_determinants_proved=True,same_signs_and_reflections_proved=True,literal_standard_signedSwap_proved=True,same_existing_supported_witnesses_retained=True,actual_regular_level_orientation_produced=False,source_disk_relocation_produced=False,finite_standard_pair_produced=False,original_theorem_complete=False)
(root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
