from pathlib import Path
import re,json,hashlib
study=Path(__file__).resolve().parent;root=study.parents[1]
original=root/'research/frenzymath_audit/PoincareConjecture'
order=[];seen=set();external=set()
def visit(m):
 if m in seen:return
 seen.add(m);p=original/(m.replace('.','/')+'.lean')
 for d in re.findall(r'^import (\S+)',p.read_text(),re.M):
  if (original/(d.replace('.','/')+'.lean')).exists():visit(d)
  else:external.add(d)
 order.append(m)
for entry in ['PoincareLib.Topology.CWComplex.Construction.CWRelativeHomotopy','PoincareLib.Topology.CWComplex.Construction.CWHomotopyPasting']:visit(entry)
manifest={}
for m in order:
 rel=Path(m.replace('.','/')+'.lean');p=study/'port'/rel;p.parent.mkdir(parents=True,exist_ok=True)
 orig=(original/rel).read_bytes();s=orig.decode()
 for a,b in {'dif_pos':'dite_eq_left','dif_neg':'dite_eq_right','if_pos':'ite_eq_left','if_neg':'ite_eq_right','if_true':'ite_true','if_false':'ite_false'}.items():s=re.sub(r'\b'+a+r'\b',b,s)
 if not p.exists():p.write_text(s)
 manifest[m]={'original_sha256':hashlib.sha256(orig).hexdigest(),'ported_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
(study/'module-order.json').write_text(json.dumps(order,indent=2)+'\n')
(study/'initial-manifest.json').write_text(json.dumps({'snapshot':'62db01af9388dc1d9b56b66d6674f4c09b2318a2','modules':manifest,'external_imports':sorted(external)},indent=2)+'\n')
