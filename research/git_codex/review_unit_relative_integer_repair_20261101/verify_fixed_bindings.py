from pathlib import Path
import json, subprocess, hashlib, datetime
BASE = Path('/Users/zeng/Lean4D-worktrees/codex-desk')
REL = Path('research/git_codex')
OUT = BASE / REL / 'review_unit_relative_integer_repair_20261101'
PINS = {
 'actual_unit_cap_common_orientation':'18cb8aca0500f614dc70d81c15485bfbcea4f9ce',
 'actual_unit_cap_native_rectangle_coordinates':'0cbcc0141eb94c964dc0cc9e0d2fe04076b107d2',
 'actual_unit_cap_native_rectangle_index':'3521b67f262867704c54cc9e0c00c70054f44e80',
 'actual_unit_cap_native_rectangle_ratio':'f93c0972bf86c2d6d0e46488cb59d8c7a6b00feb',
 'actual_unit_cap_circle_ratio_trace':'924ac4b79088536088845512246e5e188e2784ea',
 'actual_unit_circle_angular_clock':'c82ffb98518155a85789ae883b51a17ab36286a1',
 'actual_unit_circle_ratio_excision':'b7a68d3a1684e69cf5c06c4f85dad72847f1f8cd',
}
def sha(b): return hashlib.sha256(b).hexdigest()
def gitbytes(pin, path):
 cp = subprocess.run(['git','show',f'{pin}:{path.relative_to(BASE)}'],cwd=BASE,capture_output=True)
 return cp.returncode == 0 and cp.stdout == path.read_bytes()
result = {'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(), 'scope':'Only seven fixed prerequisite packets; no all-library rebuild or all-library hashing', 'packets':{}}
for name,pin in PINS.items():
 packet = BASE / REL / name
 vpath = packet/'VERIFICATION.json'
 ver = json.loads(vpath.read_text())
 checked = []
 for record in ver['accepted']:
  checks = {}; files = {}
  for field,hashfield in [('source','source_sha256'),('receipt','receipt_sha256'),('object','object_sha256'),('log','log_sha256')]:
   path = Path(record.get(field,record.get('first_object')))
   files[field] = str(path)
   checks[field+'_hash'] = sha(path.read_bytes()) == record[hashfield]
   if field != 'object': checks[field+'_git_bytes'] = gitbytes(pin,path)
  receipt = json.loads(Path(files['receipt']).read_text())
  snap = Path(receipt['source_snapshot'])
  checks['source_snapshot_bytes'] = snap.read_bytes() == Path(files['source']).read_bytes()
  checks['exit_zero'] = receipt['exit_code'] == 0 and receipt['raw_exit_code'] == 0
  checks['finite_guard'] = not receipt['timed_out'] and receipt['watchdog_reason'] is None
  checks['zero_warning'] = 'warning:' not in Path(files['log']).read_text()
  for field in ['source_sha256','source_sha256_after','source_snapshot_sha256']:
   checks[field] = receipt[field] == record['source_sha256']
  checks['object_receipt'] = receipt['olean_sha256'] == record['object_sha256']
  checks['log_receipt'] = receipt['log_sha256'] == record['log_sha256']
  env = Path(receipt['environment_snapshot'])
  checks['environment_hash'] = sha(env.read_bytes()) == receipt['environment_sha256']
  checks['environment_stable_during_build'] = receipt['environment_sha256_after'] == receipt['environment_sha256']
  checked.append({'module':record['module'], 'source_sha256':record['source_sha256'], 'object_sha256':record['object_sha256'], 'files':files, 'checks':checks})
 result['packets'][name] = {'proof_pin':pin,'verification_git_bytes':gitbytes(pin,vpath),'verification_sha256':sha(vpath.read_bytes()),'module_count':len(checked),'all_pass':all(all(x['checks'].values()) for x in checked),'modules':checked}
result['all_pass'] = all(p['all_pass'] and p['verification_git_bytes'] for p in result['packets'].values())
(OUT/'FIXED_DEPENDENCY_BINDINGS.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'all_pass':result['all_pass'],'packet_count':len(result['packets']),'module_count':sum(p['module_count'] for p in result['packets'].values()),'failures':{n:{'verification_git_bytes':p['verification_git_bytes'],'modules':[{'module':x['module'],'failed_checks':[k for k,v in x['checks'].items() if not v]} for x in p['modules'] if not all(x['checks'].values())]} for n,p in result['packets'].items() if not p['all_pass'] or not p['verification_git_bytes']}},indent=2))
