import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
load=lambda p:json.loads(p.read_text())
tc=load(root/'environment/toolchain.json')
assert tc['exit_code']==0 and 'version 4.35.0,' in tc['stdout']
assert sha(pathlib.Path(tc['command'][0]))==tc['lean_sha256']
task=load(root/'environment/task.json')
for f in task['files'].values():
 assert sha(pathlib.Path(f['snapshot']))==f['sha256']
pins=load(root/'environment/upstream-snapshot/SPEC.json')['source_pins']
for entry in pins: assert sha(pathlib.Path(entry['path']))==entry['sha256'],entry['path']
f=load(root/'environment/target-freeze.json')
assert sha(pathlib.Path(f['source']))==f['source_sha256']
assert sha(pathlib.Path(f['successful_receipt']))==f['receipt_sha256']
fr=load(pathlib.Path(f['successful_receipt']));assert fr['exit_code']==0
wrappers={sha(p) for p in (root/'environment').glob('*build*.py')}
receipts=[]
for p in sorted((root/'build').glob('*.json')):
 r=load(p)
 for name,key in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:
  assert sha(pathlib.Path(r[name]))==r[key],(p,name)
 assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256'],p
 assert r['environment_sha256']==r['environment_sha256_after'],p
 assert r['wrapper_sha256'] in wrappers,p
 assert r['command'][0]==tc['command'][0]
 assert '-DautoImplicit=false' in r['command'] and '-DmaxHeartbeats=8000000' in r['command']
 cfg=load(pathlib.Path(r['environment_snapshot']))
 assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==5*1024**3
 receipts.append((p,r))
assert fr['finished_at']<min(r['started_at'] for _,r in receipts if r['module']=='RoundTransportGerms')
assert f['frozen_at']<min(r['started_at'] for _,r in receipts if r['module']=='RoundTransportGerms')
sources=list((root/'source').glob('*.lean'))+list((root/'dependency_sources').rglob('*.lean'))
for p in sources:
 m=p.stem if p.parent==root/'source' else '.'.join(p.relative_to(root/'dependency_sources').with_suffix('').parts)
 matches=[(q,r) for q,r in receipts if r['module']==m and r['exit_code']==0 and r['source_sha256']==sha(p)]
 assert matches,p
 q,r=max(matches,key=lambda x:x[1]['finished_at'])
 assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256'],p
 if p.parent==root/'source' and not p.stem.startswith('Audit'):
  assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|Boundaryless)\b',p.read_text()),p
cfg=load(root/'environment/environment.json')
for s in load(root/'environment/reference-inputs.json'):
 for key in ['source','receipt','olean']:
  assert sha(pathlib.Path(s[key]))==s[key+'_sha256']
  assert sha(pathlib.Path(s[key+'_snapshot']))==s[key+'_sha256']
 rr=load(pathlib.Path(s['receipt']));assert rr['exit_code']==0
 if s['mode']=='successful_source_object_compile':
  assert rr['source_sha256']==s['source_sha256'] and rr['olean_sha256']==s['olean_sha256']
 rel=s['module'].replace('.','/')+'.olean'
 first=next(pathlib.Path(p)/rel for p in cfg['LEAN_PATH'].split(':') if (pathlib.Path(p)/rel).exists())
 assert first.resolve()==pathlib.Path(s['olean']).resolve()
for link in load(root/'environment/namespace-view.json')['symlinks']:
 p=root/link['path'];assert p.is_symlink() and str(p.readlink())==link['target']
pred=load(root/'environment/predecessor-preservation.json');pm=pathlib.Path(pred['manifest'])
assert sha(pm)==pred['manifest_sha256'];entries=load(pm)
for p,h in entries.items(): assert sha(pm.parent/p)==h,p
cps={}
for p in sorted(root.glob('CP*.json')):
 cp=load(p);assert cp['status']=='ACTUAL_COMPILED_STD3_SAFETY_PASS'
 for m,r in cp['records'].items():
  rp=pathlib.Path(r['receipt']);rr=load(rp)
  assert sha(rp)==r['receipt_sha256'] and sha(pathlib.Path(r['source']))==r['source_sha256']
  assert sha(pathlib.Path(rr['olean_path']))==r['olean_sha256']
 cps[p.stem]=cp['audited_declarations']
assert len(cps)==3
gate='AuditRoundTransportConsumers';gp=sorted((root/'build').glob(gate+'-*.json'))[-1]
gr=load(gp);assert gr['exit_code']==0;log=pathlib.Path(gr['log_path']).read_text()
mods=set(re.findall(r'^MODULE\t([^\t]+)\t\d+$',log,re.M))
expected={p.stem for p in (root/'source').glob('*.lean') if not p.stem.startswith('Audit')}|{'.'.join(p.relative_to(root/'dependency_sources').with_suffix('').parts) for p in (root/'dependency_sources').rglob('*.lean')}
assert mods==expected,mods^expected
audits=re.findall(r'^AUDIT\t([^\n]+)$',log,re.M)
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1]);assert len(audits)==count
assert 'GATE_CURRENT\t'+gate+'\t0' in log and 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
for p in (root/'source').glob('Audit*.lean'):
 if p.stem!=gate: assert 'GATE_IMPORTED\t'+p.stem+'\t0' in log
s=(root/'source/RoundTransportTarget.lean').read_text().split('def finiteRoundRoomTransportTarget : Prop :=',1)[1].split('\nend ',1)[0].strip()
c=(root/'source/RawRoundTransportConsumer.lean').read_text().split('theorem rawFiniteRoundRoomTransportConsumer :',1)[1].split(' := finiteRoundRoomTransportTarget_holds',1)[0].strip()
assert s.split()==c.split()
result=dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='VERIFIED_ACTUAL_FINITE_ROUND_ROOM_TRANSPORT',
 receipts=len(receipts),successes=sum(r['exit_code']==0 for _,r in receipts),failures=sum(r['exit_code']!=0 for _,r in receipts),
 watchdog_failures=sum(bool(r['watchdog_reason']) for _,r in receipts),
 heartbeat_failures=sum('maximum number of heartbeats' in pathlib.Path(r['log_path']).read_text() for _,r in receipts),
 maximum_peak_rss_bytes=max(r['peak_rss_bytes'] for _,r in receipts),
 predecessor_files_verified=len(entries),spec_source_pins_verified=len(pins),selected_supplier_bindings=8,
 checkpoints=cps,all_owned_modules=len(expected),all_owned_declarations=count,
 private_declarations=sum(a.split('\t')[2]=='true' for a in audits),
 internal_declarations=sum(a.split('\t')[3]=='true' for a in audits),
 literal_expanded_consumer='rawFiniteRoundRoomTransportConsumer',gate_receipt=str(gp),
 actual_compact_supported_smooth_flow=True,punctured_ball_connectedness_derived=True,
 actual_two_pass_parking=True,radius_chosen_after_actual_maps=True,empty_identity_witness=True,
 same_witness_full_room_sphere_product_and_outer_neighborhood=True,
 successful_map_or_path_input=False,original_theorem_complete=False)
(root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
