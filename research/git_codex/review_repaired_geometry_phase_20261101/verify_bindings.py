from pathlib import Path
import json,hashlib,subprocess,re,datetime
BASE=Path('/Users/zeng/Lean4D-worktrees/codex-desk');B=BASE/'research/git_codex';OUT=B/'review_repaired_geometry_phase_20261101'
PINS={
'actual_unit_g_clear_integer_repair':'066a007710743ddb2c98cb4516c417b5c35aa087',
'actual_unit_cap_torus_angular_extension':'69e269c80fdaa12c12f49e3eba346663fbf20190',
'actual_unit_cap_self_pair_preservation':'92da1e7301e03c1fc98b1686d174892999cdad45',
'actual_unit_cap_curved_torus_incidence':'eee687281336fe3d1984558d341c01e5cc171404',
'actual_curved_torus_phase_reduction':'74aa4378f4e5ffcfc6879c141156315758f7376e',
'actual_repaired_cap_native_ledger':'1ed35316437edffd4f142e0ce294660f202cd7d8',
'actual_repaired_cap_finite_plumbing':'5159cb5bb99010ed530fd49ce6464ed2f89fd535',
'actual_curved_phase_local_implicit':'cb4fc3fa403ebe1f0909fc2ec4a4463d998b7d02',
'actual_curved_phase_compact_control':'1e4000f665bfebb1feed9f6b6e49a613f322d7c1',
'actual_curved_phase_global_root':'2d1936a5f31d26176a955d17cfbd82d477ac0b48'}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def gitmatch(pin,p):
 r=subprocess.run(['git','show',pin+':'+str(p.relative_to(BASE))],cwd=BASE,capture_output=True)
 return r.returncode==0 and r.stdout==p.read_bytes()
def resolve(e,m):return next((Path(d)/(m.replace('.','/')+'.olean') for d in e['LEAN_PATH'].split(':') if (Path(d)/(m.replace('.','/')+'.olean')).exists()),None)
result={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Ten fixed new geometry/phase packets only; no old integer re-review or all-library rebuild/hash','packets':{}}
allmods={};envs={}
for name,pin in PINS.items():
 p=B/name;vpath=p/'VERIFICATION.json';v=json.loads(vpath.read_text());e=json.loads((p/'environment/environment.json').read_text());envs[name]=e;rows=[]
 for r in v['accepted']:
  m=r['module'];s=Path(r['source']);rp=Path(r['receipt']);l=Path(r['log']);o=Path(r.get('object',r.get('first_object')));j=json.loads(rp.read_text());snap=Path(j['source_snapshot'])
  c={'source_hash':sha(s)==r['source_sha256'],'source_git_bytes':gitmatch(pin,s),'receipt_hash':sha(rp)==r['receipt_sha256'],'receipt_git_bytes':gitmatch(pin,rp),'log_hash':sha(l)==r['log_sha256'],'log_git_bytes':gitmatch(pin,l),'object_hash':sha(o)==r['object_sha256'],'snapshot_bytes':snap.read_bytes()==s.read_bytes(),'snapshot_git_bytes':gitmatch(pin,snap),'source_receipt':all(j[k]==sha(s) for k in ['source_sha256','source_sha256_after','source_snapshot_sha256']),'object_receipt':j['olean_sha256']==sha(o),'log_receipt':j['log_sha256']==sha(l),'zero_exit':j['exit_code']==j['raw_exit_code']==0,'zero_warning':'warning:' not in l.read_text(),'finite_guards':not j['timed_out'] and j['watchdog_reason'] is None and j['peak_rss_bytes']<=e['watchdog']['rss_limit_bytes'],'first_object':resolve(e,m)==o,'environment_snapshot_stable':j['environment_sha256']==j['environment_sha256_after']==sha(Path(j['environment_snapshot'])),'wrapper':j['wrapper_sha256']==sha(p/'environment/build.py')}
  rows.append({'module':m,'source':str(s),'source_sha256':sha(s),'receipt':str(rp),'receipt_sha256':sha(rp),'object':str(o),'object_sha256':sha(o),'log':str(l),'checks':c,'receipt_environment_is_current':j['environment_sha256']==sha(p/'environment/environment.json')});allmods[m]=o
 gates=[]
 for r in rows:
  if r['module'].startswith('Audit'):
   log=Path(r['log']).read_text();src=Path(r['source']).read_text();summary=[x for x in log.splitlines() if x.startswith('ALL ')]
   gates.append({'module':r['module'],'summary':summary,'source_checks':{'std3_collection':'collectAxioms' in src and 'Quot.sound' in src,'owned_safety':'ci.isUnsafe' in src and 'ci.isPartial' in src and 'getImplementedBy?' in src},'source_has_type_and_value_walk':'getUsedConstants' in src and ('vals.push ci.type' in src or 'values.push ci.type' in src),'source_checks_actual_supplier_membership':'seen.contains' in src,'supplied_lines':len(re.findall('^SUPPLIED ',log,re.M)),'literal_lines':len(re.findall('^LITERAL ',log,re.M)),'uses_lines':len(re.findall('^USES ',log,re.M))})
 attempts=[]
 for rp in (p/'build').glob('*.json'):
  j=json.loads(rp.read_text())
  if 'source_snapshot' in j and 'log_path' in j:
   attempts.append({'receipt':str(rp),'exit_code':j['exit_code'],'watchdog_reason':j.get('watchdog_reason'),'snapshot_hash_matches':sha(Path(j['source_snapshot']))==j['source_sha256'],'log_hash_matches':sha(Path(j['log_path']))==j['log_sha256']})
 result['packets'][name]={'proof_commit':pin,'verification_path':str(vpath),'verification_sha256':sha(vpath),'verification_git_bytes_match':gitmatch(pin,vpath),'final_module_count':len(rows),'all_module_bindings_pass':all(all(x['checks'].values()) for x in rows),'modules':rows,'gates':gates,'attempt_count':len(attempts),'failed_attempts':sum(x['exit_code']!=0 for x in attempts),'guard_hits':sum(x['watchdog_reason'] is not None for x in attempts),'all_attempt_snapshots_and_logs_match':all(x['snapshot_hash_matches'] and x['log_hash_matches'] for x in attempts)}
edges=[]
for name,pk in result['packets'].items():
 for r in pk['modules']:
  for line in Path(r['source']).read_text().splitlines():
   if line.startswith('import '):
    for m in line[7:].split():
     if m in allmods:edges.append({'consumer':r['module'],'provider_module':m,'first_object':str(resolve(envs[name],m)),'fixed_provider_object':str(allmods[m]),'matches':resolve(envs[name],m)==allmods[m]})
result['fixed_packet_import_edges']=edges;result['all_fixed_import_edges_match']=all(x['matches'] for x in edges)
result['final_module_count']=sum(p['final_module_count'] for p in result['packets'].values());result['all_pass']=result['final_module_count']==66 and all(p['all_module_bindings_pass'] and p['all_attempt_snapshots_and_logs_match'] for p in result['packets'].values()) and result['all_fixed_import_edges_match']
(OUT/'BINDINGS.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'all_pass':result['all_pass'],'final_module_count':result['final_module_count'],'fixed_import_edge_count':len(edges),'metadata_git_differences':[n for n,p in result['packets'].items() if not p['verification_git_bytes_match']],'module_failures':{n:[{'module':r['module'],'checks':[k for k,z in r['checks'].items() if not z]} for r in p['modules'] if not all(r['checks'].values())] for n,p in result['packets'].items()},'edge_failures':[e for e in edges if not e['matches']]},indent=2))
