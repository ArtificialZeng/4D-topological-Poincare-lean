#!/usr/bin/env python3
import hashlib,json
from pathlib import Path
r=Path(__file__).resolve().parent.parent
e=json.loads((r/'environment/environment.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
mods=['IntegerNativeCrossings','IntegerPlateauDerivative','IntegerModelComplement','FrequencyIncidence','FrequencyFinite','SourceOrientationCore','SourceCore','ActualPairedNormalProjection','NativeTwistRoomTarget','RibbonSourceCoordinates','NormalFieldBridge','ActualCornerRibbonBridge']
out=[]
for m in mods:
 obj=next(Path(d)/(m+'.olean') for d in e['LEAN_PATH'].split(':') if (Path(d)/(m+'.olean')).exists())
 scope=obj.parent.parent;s=scope/'source'/(m+'.lean')
 if not s.exists():s=scope/(m+'.lean')
 assert s.exists(),(m,s)
 matches=[]
 for p in (scope/'build').glob(m+'-*.json'):
  j=json.loads(p.read_text())
  if j.get('exit_code')==0 and j.get('source_sha256')==sha(s) and j.get('olean_sha256') in [None,sha(obj)]:matches.append((p,j))
 assert matches,('No matching current source/object receipt',m)
 p,j=sorted(matches)[-1];log=Path(j.get('log_path',str(p.with_suffix('.log'))));assert j.get('log_sha256',sha(log))==sha(log)
 x=dict(module=m,source=str(s),source_sha256=sha(s),olean=str(obj),olean_sha256=sha(obj),receipt=str(p),receipt_sha256=sha(p),log=str(log),log_sha256=sha(log),supplier_warning_count=log.read_text().count(': warning:'),binding_mode='receipt_source_and_object_bound' if j.get('olean_sha256') else 'legacy_success_receipt_source_bound_current_resolved_object_pinned_here')
 out.append(x)
 for k,suffix in [('source','.source.lean.txt'),('receipt','.receipt.json'),('log','.log')]: (r/'provenance'/(m+suffix)).write_bytes(Path(x[k]).read_bytes())
(r/'provenance/DIRECT_SUPPLIERS.json').write_text(json.dumps(out,indent=2)+'\n')
print('Pinned',len(out),'source/object/current successful receipt/log triples')
