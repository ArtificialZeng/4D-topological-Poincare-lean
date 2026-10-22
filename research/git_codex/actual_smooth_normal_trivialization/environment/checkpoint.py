#!/usr/bin/env python3
from pathlib import Path
import datetime,hashlib,json,re,shutil,sys
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
label,gate_name=sys.argv[1:];gate_path=r/'build'/gate_name;gate=json.loads(gate_path.read_text())
assert gate['exit_code']==0 and sha(Path(gate['log_path']))==gate['log_sha256']
log=Path(gate['log_path']).read_text();mods={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$',log,re.M)}
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1));assert count==sum(mods.values())
accepted=[]
for m in list(mods)+[gate['module']]:
 src=r/'source'/(m+'.lean');choices=[]
 for p in (r/'build').glob(m+'-*.json'):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src) and all(j[k]==j[k+'_after'] for k in ['source_sha256','environment_sha256','wrapper_sha256']):choices.append((p,j))
 p,j=max(choices,key=lambda a:a[0].name);assert sha(Path(j['olean_path']))==j['olean_sha256']
 dst=r/'evidence'/label/p.stem;dst.mkdir(parents=True,exist_ok=True);bound={}
 for k,f in [('source',src),('receipt',p),('log',Path(j['log_path'])),('object',Path(j['olean_path'])),('environment',Path(j['environment_snapshot'])),('wrapper',Path(j['wrapper_snapshot']))]:
  q=dst/f.name
  if q.exists():assert sha(q)==sha(f)
  else:shutil.copyfile(f,q)
  bound[k]={'path':str(q),'sha256':sha(q)}
 accepted.append({'module':m,'source_sha256':sha(src),'receipt':str(p),'immutable':bound})
out=r/(label.upper()+'.json');assert not out.exists()
j={'task':'CX-CODEX3-ACTUAL-SMOOTH-NORMAL-TRIVIALIZATION','contract':'TASK.md source SHA in TARGET_FREEZE.json','checkpoint':label,'status':'AUTHOR_KERNEL_STD3_SAFETY_PASS','timestamp':datetime.datetime.now(datetime.timezone.utc).isoformat(),'gate':str(gate_path),'gate_sha256':sha(gate_path),'gate_count':count,'modules':mods,'accepted':accepted,'frozen_target':{'path':str(r/'TARGET_FREEZE.json'),'sha256':sha(r/'TARGET_FREEZE.json')}}

j['final_target_freeze']={'path':str(r/'TARGET_ACCEPTED_FREEZE.json'),'sha256':sha(r/'TARGET_ACCEPTED_FREEZE.json')}
assert sha(r/'source/SmoothCoordinatesTarget.lean')==json.loads((r/'TARGET_ACCEPTED_FREEZE.json').read_text())['sha256']
out.write_text(json.dumps(j,indent=2)+'\n');print(label,'ALL'+str(count),'PASS',out)
