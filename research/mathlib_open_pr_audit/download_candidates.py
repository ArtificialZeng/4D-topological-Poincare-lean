from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import urllib.request,hashlib,json,datetime
D=Path(__file__).resolve().parent;(D/'diffs').mkdir(exist_ok=True)
ns=[26394,26395,31351,33714,28905,34005,44028,42885,44352,44680,44681,40703,17627,27024,27025,29792,30109,30392,44183,44184,37480,28246,20873,34288,38056,43042,42847,31350,39071,43013,40643,41676,44411,7076]
ns += [38168,40380,36770,26087,26391,27694,31377,29790,41916,41893,43342,43113,44201,21616,15943,6277,23349,44216,41772,44404,43680,43681]
P={p['number']:p for p in json.loads((D/'open_prs_metadata.json').read_text())}
def get(n):
 p=D/'diffs'/f'{n}.diff';url=f'https://github.com/leanprover-community/mathlib4/pull/{n}.diff'
 try:
  if not p.exists():
   req=urllib.request.Request(url,headers={'User-Agent':'lean-project-read-only-audit'})
   with urllib.request.urlopen(req,timeout=90) as r:b=r.read();headers=dict(r.headers);actualurl=r.url
   p.write_bytes(b)
   p.with_suffix('.json').write_text(json.dumps({'url':url,'actual_url':actualurl,'fetched_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'head_sha_metadata':P[n]['head_sha'],'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'headers':headers},indent=2))
  b=p.read_bytes();txt=b.decode();lines=txt.splitlines();added=[l[1:]for l in lines if l.startswith('+')and not l.startswith('+++')]
  fs=[l[11:]for l in lines if l.startswith('diff --git ')]
  sorry=[i+1 for i,l in enumerate(lines)if l.startswith('+')and 'sorry' in l and not l.startswith('+++')]
  summary={'number':n,'title':P[n]['title'],'files':fs,'lines':len(lines),'added_lines':len(added),'added_sorry_text_lines':sorry,'sha256':hashlib.sha256(b).hexdigest()}
  print(json.dumps(summary),flush=True);return summary
 except Exception as e:
  v={'number':n,'error':str(e)};print(json.dumps(v),flush=True);return v
with ThreadPoolExecutor(max_workers=4)as ex:out=list(ex.map(get,ns))
(D/'DIFF_INVENTORY.json').write_text(json.dumps(out,indent=2))
