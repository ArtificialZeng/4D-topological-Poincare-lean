import collections, hashlib, json, os
from pathlib import Path

root = Path(__file__).resolve().parents[1]
configs = [json.loads((root.parent / scope / 'environment/environment.json').read_text())
           for scope in ('lead_h1_i3_admitted_collar_filling','lead_h1_unconditional_arc_i2')]
omit = {'lead_h1_unconditional_arc_i2','lead_h1_arc_actual_connector','lead_h1_arc_final_assembly',
        'lead_h1_arc_endpoint_preparation','lead_h1_arc_joined_tips','lead_h1_arc_neat_moves',
        'lead_h1_arc_site'}
paths = list(dict.fromkeys(Path(p).resolve() for c in configs for p in c['LEAN_PATH'].split(':')))
paths = [p for p in paths if p.parent.name not in omit]
files = collections.defaultdict(list)
for p in paths:
    for base, _, names in os.walk(p, followlinks=True):
        for name in names:
            if '.olean' in name or name.endswith('.ir'):
                f = Path(base)/name
                files[str(f.relative_to(p))].append(f)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

overlap = {}
for m, ps in sorted(files.items()):
    if len(ps)>1:
        hashes={digest(p) for p in ps}
        assert len(hashes)==1,(m,ps)
        overlap[m]={"sha256":hashes.pop(),"paths":list(map(str,ps))}
pins={}
for m in ('H1I3CollarRelative','H1I3DiskSource','H1I2Nov18FreshFeet','HLFMain','HTPFlow',
          'CompactFlowLocalization','Section10Geometry','StandardCappedCylinder'):
    key = ('Poincare4D/Freedman/Proper/' if m == 'StandardCappedCylinder' else '') + m + '.olean'
    p=files[key][0]
    d=p.resolve().parent.parent
    rec={}
    for q in sorted((d/'build').glob(m+'-*.json'),reverse=True):
        j=json.loads(q.read_text())
        if j.get('exit_code')==0 and j.get('olean_sha256')==digest(p):
            snap=q.with_suffix('.source.lean.txt')
            if not snap.exists():
                snap=next(x for x in ((d/m).with_suffix('.lean'),d/'source'/f'{m}.lean') if x.exists())
            rec={'receipt':str(q),'receipt_sha256':digest(q),'source':str(snap),'source_sha256':digest(snap)}
            assert rec['source_sha256']==j['source_sha256']
            break
    if m == 'StandardCappedCylinder':
        src=p.resolve().parents[7]/'Poincare4D/Freedman/Proper/StandardCappedCylinder.lean'
        rec.update(source=str(src),source_sha256=digest(src),provider_kind='stable435 formal Lake object')
    pins[m]={'object':str(p),'sha256':digest(p),**rec}
    print(m,str(p.parent).split('/')[-2],bool(rec))
config=configs[0]
config["LEAN_PATH"]=':'.join(map(str,[root/'objects',*paths]))
for k,v in (('environment.json',config),('supplier_pins.json',{'roots': list(map(str,paths)),'overlaps':overlap,'pins':pins})):
    out=root/'environment'/k
    value=json.dumps(v,indent=2)+'\n'
    if not out.exists():
        out.write_text(value)
    elif out.read_text()!=value:
        assert k == 'supplier_pins.json', out
        old = json.loads(out.read_text())
        assert old['roots'] == v['roots'] and old['overlaps'] == v['overlaps']
        assert {key: x for key, x in old['pins'].items() if key != 'StandardCappedCylinder'} == {
            key: x for key, x in v['pins'].items() if key != 'StandardCappedCylinder'}
        out.write_text(value)
print(len(paths),len(files),len(overlap))
