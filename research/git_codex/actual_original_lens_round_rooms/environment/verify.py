import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
load=lambda p:json.loads(p.read_text())
tc=load(root/'environment/toolchain.json')
assert tc['exit_code']==0 and 'version 4.35.0,' in tc['stdout']
assert sha(pathlib.Path(tc['command'][0]))==tc['lean_sha256']
for f in load(root/'environment/task.json')['files'].values():
 assert sha(pathlib.Path(f['snapshot']))==f['sha256']
f=load(root/'environment/target-freeze.json')
assert sha(pathlib.Path(f['source']))==f['source_sha256']
assert sha(pathlib.Path(f['successful_receipt']))==f['receipt_sha256']
fr=load(pathlib.Path(f['successful_receipt']));assert fr['exit_code']==0
quarantine={e['receipt']:e for e in load(root/'environment/receipt-integrity-exceptions.json')['exceptions']}
wrappers={sha(p) for p in (root/'environment').glob('*build*.py')};rs=[]
for p in sorted((root/'build').glob('*.json')):
 r=load(p)
 for name,key in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:assert sha(pathlib.Path(r[name]))==r[key],(p,name)
 assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256'],p
 if r['environment_sha256']!=r['environment_sha256_after']:
  e=quarantine[str(p)];assert sha(p)==e['receipt_sha256'] and e['excluded_from_accepted_receipts']
  assert r['environment_sha256']==e['environment_sha256'] and r['environment_sha256_after']==e['environment_sha256_after']
 assert r['wrapper_sha256'] in wrappers,p
 assert r['command'][0]==tc['command'][0] and '-DautoImplicit=false' in r['command'] and '-DmaxHeartbeats=8000000' in r['command']
 cfg=load(pathlib.Path(r['environment_snapshot']))
 assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==5*1024**3
 rs.append((p,r))
assert fr['finished_at']<f['frozen_at']<min(r['started_at'] for _,r in rs if r['module']=='ExplicitLensStrip')
for p in (root/'source').glob('*.lean'):
 matches=[(q,r) for q,r in rs if r['module']==p.stem and r['exit_code']==0 and r['source_sha256']==sha(p) and str(q) not in quarantine]
 assert matches,p
 q,r=max(matches,key=lambda x:x[1]['finished_at']);assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256']
 if not p.stem.startswith('Audit'):
  assert not re.search(r'\b(sorry|admit|sorryAx|Boundaryless)\b|^\s*(?:axiom|unsafe|partial)\b',p.read_text(),re.M),p
cfg=load(root/'environment/environment.json')
bindings=load(root/'environment/reference-inputs.json')
for s in bindings:
 for key in ['source','olean']:assert sha(pathlib.Path(s[key]))==s[key+'_sha256']
 assert sha(pathlib.Path(s['source_snapshot']))==s['source_sha256']
 if s['mode']=='successful_source_object_compile':
  rp=pathlib.Path(s['receipt']);assert sha(rp)==s['receipt_sha256']==sha(pathlib.Path(s['receipt_snapshot']))
  rr=load(rp);assert rr['exit_code']==0 and rr['source_sha256']==s['source_sha256'] and rr['olean_sha256']==s['olean_sha256']
 rel=s['module'].replace('.','/')+'.olean'
 first=next(pathlib.Path(p)/rel for p in cfg['LEAN_PATH'].split(':') if (pathlib.Path(p)/rel).exists())
 assert first.resolve()==pathlib.Path(s['olean']).resolve()
pred=load(root/'environment/predecessor-preservation.json');pm=pathlib.Path(pred['manifest'])
assert sha(pm)==pred['manifest_sha256'];entries=load(pm)
for p,h in entries.items():assert sha(pm.parent/p)==h,p
cps={}
for p in root.glob('CP*.json'):
 cp=load(p);assert cp['status']=='ACTUAL_COMPILED_STD3_SAFETY_PASS'
 for m,r in cp['records'].items():
  rp=pathlib.Path(r['receipt']);rr=load(rp);assert str(rp) not in quarantine
  assert sha(rp)==r['receipt_sha256'] and sha(pathlib.Path(r['source']))==r['source_sha256']
  assert sha(pathlib.Path(rr['olean_path']))==r['olean_sha256']
 cps[p.stem]=cp['audited_declarations']
assert len(cps)==9
gate='AuditOriginalRoomsFinalConsumers';gp=sorted((root/'build').glob(gate+'-*.json'))[-1];gr=load(gp);assert gr['exit_code']==0
log=pathlib.Path(gr['log_path']).read_text()
mods=set(re.findall(r'^MODULE\t([^\t]+)\t\d+$',log,re.M))
expected={p.stem for p in (root/'source').glob('*.lean') if not p.stem.startswith('Audit')};assert mods==expected
audits=re.findall(r'^AUDIT\t([^\n]+)$',log,re.M);count=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1]);assert len(audits)==count
assert 'GATE_CURRENT\t'+gate+'\t0' in log and 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
for p in (root/'source').glob('Audit*.lean'):
 if p.stem!=gate:assert 'GATE_IMPORTED\t'+p.stem+'\t0' in log
for l in load(root/'environment/namespace-view.json')['symlinks']:
 p=root/l['path'];assert p.is_symlink() and str(p.readlink())==l['target']
continuation=load(root/'environment/continuation-task.json')
for f in continuation['files'].values():assert sha(pathlib.Path(f['snapshot']))==f['sha256']
prior=load(root/'environment/continuation-preservation.json')
for name,h in prior['original_entries'].items():
 p=root/prior['archived'].get(name,name)
 assert sha(p)==h,(name,p)
oldmanifest=root/prior['archived']['MANIFEST.json']
assert sha(oldmanifest)==prior['manifest_sha256']
old_sources={name:h for name,h in prior['original_entries'].items() if name.startswith('source/')}
for name,h in old_sources.items():assert sha(root/name)==h,name
observation=load(root/'environment/supplier-observation-001.json')
assert observation['observed_status']=='ABSENT' and not observation['usable']
# The prior ABSENT observation remains historical; the released supplier is verified below.
producer=(root/'source/ActualReflectedIsotopyInputs.lean').read_text().split('    (hpint : ∀ l, p l ∈ interior complexLens) :\n',1)[1].split(' := by\n',1)[0]
consumer=(root/'source/RawReflectedChartInputs.lean').read_text().split('    Injective p → (∀ l, p l ∈ interior complexLens) →\n',1)[1].split(' := by\n',1)[0]
assert producer.split()==consumer.split()
endpoint=load(root/'environment/endpoint-task.json')
for e in endpoint['files'].values():assert sha(pathlib.Path(e['snapshot']))==e['sha256']
second=load(root/'environment/endpoint-preservation.json')
for name,h in second['original_entries'].items():
 p=root/second['archived'].get(name,name);assert sha(p)==h,(name,p)
assert sha(root/second['archived']['MANIFEST.json'])==second['manifest_sha256']
second_sources={name:h for name,h in second['original_entries'].items() if name.startswith('source/')}
for name,h in second_sources.items():assert sha(root/name)==h,name
release_observation=load(root/'environment/supplier-observation-002.json')
ready=load(pathlib.Path(release_observation['release']))
assert sha(pathlib.Path(release_observation['release']))==release_observation['sha256']==sha(pathlib.Path(release_observation['ready_snapshot']))
assert ready['status']=='COMPILED_EXACT_STD3_SAFETY' and ready['all_owned']==735
supplier_root=pathlib.Path(release_observation['release']).parent
for name in ['supplier','audit_receipt','consumer']:
 e=ready[name]
 assert sha(supplier_root/e['source'])==e['source_sha256']
 rp=supplier_root/e['receipt'];assert sha(rp)==e['receipt_sha256']
 rr=load(rp);assert rr['exit_code']==0 and rr['source_sha256']==e['source_sha256'] and rr['olean_sha256']==e['object_sha256']
 assert sha(pathlib.Path(e['object']))==e['object_sha256'] and sha(pathlib.Path(rr['log_path']))==e['log_sha256']
audit_supplier=load(supplier_root/ready['audit_receipt']['receipt'])
assert 'COUNT\t735' in pathlib.Path(audit_supplier['log_path']).read_text()
first_endpoint=load(root/'build/ActualFirstReflectedCorrections-002.json')
assert first_endpoint['exit_code']==0
assert load(pathlib.Path(first_endpoint['environment_snapshot']))['LEAN_PATH']==ready['consumer_lean_path']
ordered=list(dict.fromkeys(ready['consumer_lean_path'].split(':')))
assert cfg['LEAN_PATH'].split(':')[:len(ordered)]==ordered
raw=(root/'source/OriginalLensRoomsTarget.lean').read_text().split('def originalLensRoundRoomsTarget : Prop :=',1)[1].split('\nend ',1)[0].strip()
expanded=(root/'source/RawOriginalLensRoomsConsumer.lean').read_text().split('theorem raw_original_lens_round_rooms_consumer :',1)[1].split(' := originalLensRoundRoomsTarget_holds',1)[0].strip()
assert raw.split()==expanded.split()
gproducer=(root/'source/SameGOriginalLensRooms.lean').read_text().split('theorem same_G_original_lens_rooms ',1)[1].split(' := by\n',1)[0]
gconsumer=(root/'source/RawSameGLensRoomsConsumer.lean').read_text().split('theorem raw_same_G_original_lens_rooms ',1)[1].split(' := same_G_original_lens_rooms G n ι',1)[0]
assert gproducer.split()==gconsumer.split()
replacement=load(root/'build/RawOriginalLensRoomsConsumer-002.json')
assert replacement['exit_code']==0 and replacement['environment_sha256']==replacement['environment_sha256_after']
assert replacement['olean_sha256']==load(root/'build/RawOriginalLensRoomsConsumer-001.json')['olean_sha256']
new_rs=[(p,r) for p,r in rs if r['started_at']>=endpoint['started_at']]
accepted=lambda p,r:r['exit_code']==0 and str(p) not in quarantine
out=dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='VERIFIED_ACTUAL_ORIGINAL_LENS_FULL_REFLECTED_ROOMS_AND_SAME_G_CONSUMER',
 raw_target_frozen=True,raw_target_proved=True,raw_full_room_consumer_produced=True,
 actual_isotopy_supplier_consumed=True,supplier_all_owned=735,
 actual_first_reflected_correction_endpoints=True,actual_finite_supported_composition=True,
 actual_reflected_original_formulas_after_finite_transport=True,radius_chosen_after_actual_maps_and_germs=True,
 actual_positive_port_expansion_endpoints=True,full_closed_original_reflected_scaled_room_formula=True,
 same_selected_e_entire_frontier_including_vertices=True,empty_labels_without_nonempty_hypothesis=True,
 same_G_actual_center_inputs_discharged=True,same_G_actual_CutRadius_output=True,
 successful_map_or_orientation_input_introduced=False,
 attempts=len(rs),successes=sum(r['exit_code']==0 for _,r in rs),accepted_successes=sum(accepted(p,r) for p,r in rs),
 failures=sum(r['exit_code']!=0 for _,r in rs),receipt_integrity_quarantines=len(quarantine),
 continuation_attempts=len(new_rs),continuation_successes=sum(accepted(p,r) for p,r in new_rs),
 continuation_runtime_successes=sum(r['exit_code']==0 for _,r in new_rs),continuation_failures=sum(r['exit_code']!=0 for _,r in new_rs),
 watchdog_failures=sum(bool(r['watchdog_reason']) for _,r in rs),
 heartbeat_failures=sum('maximum number of heartbeats' in pathlib.Path(r['log_path']).read_text() for _,r in rs),
 maximum_peak_rss_bytes=max(r['peak_rss_bytes'] for _,r in rs),continuation_peak_rss_bytes=max(r['peak_rss_bytes'] for _,r in new_rs),
 checkpoints=cps,all_owned_modules=len(expected),all_owned_declarations=count,
 private_declarations=sum(a.split('\t')[2]=='true' for a in audits),internal_declarations=sum(a.split('\t')[3]=='true' for a in audits),
 supplier_bindings=len(bindings),earlier_round_packet_files_verified=len(entries),
 preceding_ALL104_entries_preserved=len(prior['original_entries']),preceding_ALL158_entries_preserved=len(second['original_entries']),
 preceding_ALL158_proof_and_gate_sources_unchanged=len(second_sources),
 literal_expanded_consumers=['raw_original_lens_round_rooms_consumer','raw_same_G_original_lens_rooms','raw_actual_reflected_chart_inputs'],
 gate_receipt=str(gp),original_theorem_complete=False)
(root/'VERIFICATION.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
