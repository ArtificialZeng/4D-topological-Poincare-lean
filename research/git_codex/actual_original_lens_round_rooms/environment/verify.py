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
wrappers={sha(p) for p in (root/'environment').glob('*build*.py')};rs=[]
for p in sorted((root/'build').glob('*.json')):
 r=load(p)
 for name,key in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:assert sha(pathlib.Path(r[name]))==r[key],(p,name)
 assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256'],p
 assert r['environment_sha256']==r['environment_sha256_after'] and r['wrapper_sha256'] in wrappers,p
 assert r['command'][0]==tc['command'][0] and '-DautoImplicit=false' in r['command'] and '-DmaxHeartbeats=8000000' in r['command']
 cfg=load(pathlib.Path(r['environment_snapshot']))
 assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==5*1024**3
 rs.append((p,r))
assert fr['finished_at']<f['frozen_at']<min(r['started_at'] for _,r in rs if r['module']=='ExplicitLensStrip')
for p in (root/'source').glob('*.lean'):
 matches=[(q,r) for q,r in rs if r['module']==p.stem and r['exit_code']==0 and r['source_sha256']==sha(p)]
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
  rp=pathlib.Path(r['receipt']);rr=load(rp)
  assert sha(rp)==r['receipt_sha256'] and sha(pathlib.Path(r['source']))==r['source_sha256']
  assert sha(pathlib.Path(rr['olean_path']))==r['olean_sha256']
 cps[p.stem]=cp['audited_declarations']
assert len(cps)==6
gate='AuditReflectedContinuationConsumers';gp=sorted((root/'build').glob(gate+'-*.json'))[-1];gr=load(gp);assert gr['exit_code']==0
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
assert not any('LensIsotopySupplier' in p.read_text() for p in (root/'source').glob('*.lean'))
producer=(root/'source/ActualReflectedIsotopyInputs.lean').read_text().split('    (hpint : ∀ l, p l ∈ interior complexLens) :\n',1)[1].split(' := by\n',1)[0]
consumer=(root/'source/RawReflectedChartInputs.lean').read_text().split('    Injective p → (∀ l, p l ∈ interior complexLens) →\n',1)[1].split(' := by\n',1)[0]
assert producer.split()==consumer.split()
new_start=continuation['started_at']
new_rs=[(p,r) for p,r in rs if r['started_at']>=new_start]
out=dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='VERIFIED_CONTINUATION_INDEPENDENT_REFLECTED_GEOMETRY_SUPPLIER_NOT_CONSUMED',
 raw_target_frozen=True,raw_target_proved=False,raw_full_room_consumer_produced=False,
 actual_reflected_chart_inverse_derivative_and_negative_determinant=True,
 actual_positive_product_of_two_negative_chart_determinants=True,
 actual_common_positive_source_radius_and_both_chart_image_bounds=True,
 actual_pairwise_disjoint_target_neighborhoods_inside_outer_disk=True,
 actual_disjoint_original_source_rooms_below_ceiling=True,
 actual_finite_supported_composition_with_entire_room_equations=True,
 inverse_room_equations_and_whole_outer_circle_fixed=True,
 actual_positive_port_expansion_chart_inputs=True,
 euclidean_compact_support_and_entire_ball_action_transport=True,
 actual_isotopy_endpoints_constructed=False,nonempty_exact_reflected_rooms_proved=False,
 successful_map_or_orientation_input_introduced=False,
 attempts=len(rs),successes=sum(r['exit_code']==0 for _,r in rs),failures=sum(r['exit_code']!=0 for _,r in rs),
 continuation_attempts=len(new_rs),continuation_successes=sum(r['exit_code']==0 for _,r in new_rs),continuation_failures=sum(r['exit_code']!=0 for _,r in new_rs),
 watchdog_failures=sum(bool(r['watchdog_reason']) for _,r in rs),
 heartbeat_failures=sum('maximum number of heartbeats' in pathlib.Path(r['log_path']).read_text() for _,r in rs),
 maximum_peak_rss_bytes=max(r['peak_rss_bytes'] for _,r in rs),
 continuation_peak_rss_bytes=max(r['peak_rss_bytes'] for _,r in new_rs),checkpoints=cps,
 all_owned_modules=len(expected),all_owned_declarations=count,
 private_declarations=sum(a.split('\t')[2]=='true' for a in audits),internal_declarations=sum(a.split('\t')[3]=='true' for a in audits),
 supplier_bindings=len(bindings),earlier_round_packet_files_verified=len(entries),
 preceding_lens_packet_entries_preserved=len(prior['original_entries']),
 prior_proof_and_gate_sources_unchanged=len(old_sources),
 external_supplier_release_observation=observation,literal_expanded_independent_consumer='raw_actual_reflected_chart_inputs',
 gate_receipt=str(gp),original_theorem_complete=False)
(root/'VERIFICATION.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
