#!/usr/bin/env python3
from pathlib import Path
import json,hashlib,shutil,datetime
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg=json.loads((r/'environment/environment.json').read_text());paths=[Path(p) for p in cfg['LEAN_PATH'].split(':')]
base=r.parent/'actual_immersion_normal_frame'
cd=Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_normal_transition')
pins=[]
for scope,modules in [(base,['ImmersionFrameTarget','ImmersionTube','ChartDerivativeFrame','ActualImmersionFrame','CompactFrameAtlas']),(cd,['NormalTransitionTarget','NormalTransition','NormalTransitionConsumer'])]:
 for m in modules:
  src=scope/'source'/f'{m}.lean';obj=next(p/f'{m}.olean' for p in paths if (p/f'{m}.olean').is_file());choices=[]
  for p in (scope/'build').glob(m+'-*.json'):
   j=json.loads(p.read_text())
   if j['exit_code']==0 and j['source_sha256']==sha(src) and j.get('olean_sha256')==sha(obj):choices.append((p,j))
  p,j=max(choices,key=lambda x:x[0].name)
  log=Path(j['log_path']);snap=Path(j['source_snapshot']);assert sha(log)==j['log_sha256'];assert sha(snap)==j['source_sha256']
  env=Path(j['environment_snapshot']);assert sha(env)==j['environment_sha256']
  wrapper=Path(j.get('wrapper_snapshot',str(scope/'environment/build.py')))
  bound=[('source',src),('object',obj),('receipt',p),('log',log),('environment',env)]
  wrapper_available=wrapper.exists() and sha(wrapper)==j['wrapper_sha256']
  if wrapper_available:bound.append(('wrapper',wrapper))
  cap={};dst=r/'evidence/suppliers'/m;dst.mkdir(parents=True,exist_ok=True)
  for k,f in bound:
   q=dst/f.name
   if not q.exists():shutil.copyfile(f,q)
   assert sha(q)==sha(f);cap[k]={'path':str(q),'sha256':sha(q)}
  pins.append({'module':m,'source':str(src),'source_sha256':sha(src),'olean':str(obj),'olean_sha256':sha(obj),'receipt':str(p),'receipt_sha256':sha(p),'wrapper_hash_bound_bytes_available':wrapper_available,'captured':cap})
old=json.loads((base/'SUPPLIER_PINS.json').read_text())
for pin in old['pins']:
 if pin['module'] in ['NormalQuotientAlgebra','ExplicitNormalBasis']:
  src=Path(pin['source']);obj=next(p/(pin['module']+'.olean') for p in paths if (p/(pin['module']+'.olean')).is_file())
  assert sha(src)==pin['source_sha256'];assert sha(obj)==pin['olean_sha256']
  item=dict(pin);item['inherited_from']=str(base/'SUPPLIER_PINS.json');pins.append(item)
(r/'SUPPLIER_PINS.json').write_text(json.dumps({'timestamp':datetime.datetime.now(datetime.timezone.utc).isoformat(),'method':'Ten named direct proof suppliers only; exact source/object/receipt/log/environment captures. Supplier wrapper bytes captured only when their recorded hash matches. Two old quotient algebra receipts lack original object hashes, explicitly inherited from sealed predecessor pins. No dependency rebuild or census.','pins':pins,'predecessor_manifest':{'path':str(base/'MANIFEST.json'),'sha256':sha(base/'MANIFEST.json')},'specification_only':{'path':str(cd.parent/'normal_bundle_next_consumer_spec/SPEC.json'),'sha256':sha(cd.parent/'normal_bundle_next_consumer_spec/SPEC.json'),'proof_input':False}},indent=2)+'\n')
print('SUPPLIER_PINS PASS',len(pins),'wrapper bytes missing',sum(not p.get('wrapper_hash_bound_bytes_available',True) for p in pins))
