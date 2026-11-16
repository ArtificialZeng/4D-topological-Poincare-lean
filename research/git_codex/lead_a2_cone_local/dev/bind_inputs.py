from pathlib import Path
import json,hashlib,re
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
e=json.loads((root/'environment/environment.json').read_text())
objdirs=[Path(x) for x in e['LEAN_PATH'].split(':')]
owned=sorted(p.stem for p in (root/'source').glob('CLR*.lean') if p.stem!='CLRAudit')
paths=[];suppliers={};todo=list(owned);seen=set()
prefix=('CLR','PCA2','PCJ','PColl','RevPC','Junction','HalfCollar','SSLeafCarrier')
while todo:
 m=todo.pop()
 if m in seen:continue
 seen.add(m)
 hit=next((d/(m+'.olean') for d in objdirs if (d/(m+'.olean')).exists()),None)
 if hit is None:raise RuntimeError('missing object '+m)
 src=hit.parent.parent/'source'/(m+'.lean')
 if not src.exists():
  suppliers[m]={'object':str(hit),'object_sha256':h(hit),'status':'baseline object only; no source discovered'};paths.append(hit);continue
 paths.extend([src,hit])
 receipts=[]
 for rp in sorted((src.parent.parent/'build').glob(m+'-*.json')):
  try:r=json.loads(rp.read_text())
  except Exception:continue
  if r.get('exit_code')==0 and r.get('source_sha256')==h(src) and r.get('olean_sha256')==h(hit):receipts.append((rp,r))
 if not receipts and m.startswith(('CLR','PCA2','PCJ')):raise RuntimeError('no source/object matching official receipt '+m)
 rec={'source':str(src),'source_sha256':h(src),'object':str(hit),'object_sha256':h(hit)}
 if receipts:
  rp,r=receipts[-1];assert r.get('watchdog_kill') is None
  for key,hkey in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment','environment_sha256')]:
   if key in r and hkey in r:
    actual=h(r[key])
    if key=='environment' and actual!=r[hkey] and not m.startswith('CLR'):
     rec['historical_supplier_environment_changed']={'receipt_sha256':r[hkey],'current_sha256':actual,'note':'source/object/log/snapshot bindings still verified; no dependency rebuild claimed'}
    else:
     assert actual==r[hkey],(m,key);paths.append(Path(r[key]))
  paths.append(rp);rec.update(receipt=str(rp),receipt_sha256=h(rp))
 else:rec['status']='legacy source/object pinned; no matching JSON receipt discovered'
 suppliers[m]=rec
 for line in src.read_text().splitlines():
  if line.startswith('import '):
   todo.extend(x for x in line[7:].split() if x.startswith(prefix))
for name in ['PLAN.md','source/CLRAudit.lean','dev/probe/CLRAudit.lean','dev/bind_inputs.py','environment/environment.json','environment/build.py','dev/probe/run.py','dev/num/phase_scan.py','dev/num/phase_scan.json']:
 paths.append(root/name)
for p in (root/'dev/probe/runs').glob('*/*'):paths.append(p)
for p in (root/'checkpoints').glob('*'):paths.append(p)
for m in owned:assert len((root/'source'/(m+'.lean')).read_text().splitlines())<=300
meta={'owned_modules':owned,'owned_module_count':len(owned),'supplier_modules':suppliers,'critical_supplier_receipts_required':'CLR, PCA2, PCJ','legacy_baseline_note':'Read-only baseline; no dependency rebuild or fresh independent acceptance claimed'}
(root/'INPUTS.json').write_text(json.dumps(meta,indent=2)+'\n');paths.append(root/'INPUTS.json')
paths=sorted(set(p.resolve() for p in paths))
(root/'INPUTS.sha256').write_text(''.join(h(p)+'  '+str(p)+'\n' for p in paths))
print('INPUTS bound',len(paths),'files;',len(owned),'owned modules;',len(suppliers),'source/object module records')
