from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,re,urllib.request,hashlib,datetime
D=Path(__file__).resolve().parent
P={p['number']:p for p in json.loads((D/'open_prs_metadata.json').read_text())}
selected=[26394,26395,31351,33714,34005,42885,44028,44680,44352,30392,29792,30109,40703,17627,27024,27025,28905,34288,37480,28246,20873,38056,43042,42847,39071,43013,40643,7076]
selected=sorted({x['number'] for x in json.loads((D/'DIFF_INVENTORY.json').read_text()) if 'error' not in x})
items=[]
for n in selected:
 txt=(D/'diffs'/f'{n}.diff').read_text()
 paths=re.findall(r'^\+\+\+ b/(.+)$',txt,re.M)+re.findall(r'^rename to (.+)$',txt,re.M)
 paths=[p for p in paths if p.endswith('.lean')and p!='Mathlib.lean']
 items.extend((n,p)for p in paths)
items.extend((n,'lean-toolchain')for n in selected)
def get(item):
 n,path=item;p=P[n];out=D/'sources'/str(n)/path;out.parent.mkdir(parents=True,exist_ok=True)
 url=f'https://raw.githubusercontent.com/{p["head_repo"]}/{p["head_sha"]}/{path}'
 try:
  if not out.exists():
   with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'lean-project-read-only-audit'}),timeout=90)as r:b=r.read()
   out.write_bytes(b)
  b=out.read_bytes()
  return {'pr':n,'path':path,'head_sha':p['head_sha'],'url':url,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
 except Exception as e:return {'pr':n,'path':path,'url':url,'error':str(e)}
with ThreadPoolExecutor(max_workers=6)as ex:rows=list(ex.map(get,items))
(D/'SOURCE_FREEZE.json').write_text(json.dumps({'captured_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'sources':rows},indent=2))
print(json.dumps({'files':len(rows),'errors':[x for x in rows if 'error'in x]},indent=2))
