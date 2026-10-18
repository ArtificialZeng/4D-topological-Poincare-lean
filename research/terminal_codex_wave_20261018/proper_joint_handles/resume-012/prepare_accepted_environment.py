from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent;peer=R.parent.parent/'parametric_compactification/resume-019'
a=peer/'root-acceptance.json';assert a.is_file(),'Waiting for root acceptance of nonauthor019'
d=json.loads(a.read_text());assert d['status']=='ROOT_ACCEPTED'
cfg=json.loads((R/'environment.json').read_text());prior=json.loads((peer/'evidence/environment.json').read_text())
if not (R/'development-author011-environment.json').exists():(R/'development-author011-environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
cfg['LEAN_PATH']=str(R/'objects')+':'+prior['LEAN_PATH'];cfg['dependency011_status']='ROOT_ACCEPTED parametric_compactification/resume-019';cfg['accepted_peer011_environment']=str(peer/'evidence/environment.json');cfg['no_author003_through011_object_prefix']=True
(R/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
(R/'accepted-dependency-record.json').write_text(json.dumps(dict(path=str(a),sha256=hashlib.sha256(a.read_bytes()).hexdigest(),record=d),indent=2)+'\n')
print('EXACT_ACCEPTED011_PREFIX',peer/'objects')
