from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import urllib.request, json, datetime, hashlib, time, re
D=Path(__file__).resolve().parent; (D/'metadata_pages').mkdir(exist_ok=True)
HEAD={'Accept':'application/vnd.github+json','User-Agent':'lean-project-read-only-audit'}
def fetch(page):
 u=f'https://api.github.com/repos/leanprover-community/mathlib4/pulls?state=open&per_page=100&page={page}&sort=created&direction=asc'
 p=D/'metadata_pages'/f'{page:03}.json'
 if p.exists():
  b=p.read_bytes();return page,json.loads(b)
 with urllib.request.urlopen(urllib.request.Request(u,headers=HEAD),timeout=90) as r:
  b=r.read();h=dict(r.headers)
 p.write_bytes(b);p.with_suffix('.headers.json').write_text(json.dumps({'url':u,'fetched_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'headers':h,'sha256':hashlib.sha256(b).hexdigest()},indent=2))
 print(json.dumps({'page':page,'count':len(json.loads(b)),'remaining':h.get('x-ratelimit-remaining',h.get('X-RateLimit-Remaining'))}),flush=True)
 return page,json.loads(b)
first,data=fetch(1)
h=json.loads((D/'metadata_pages/001.headers.json').read_text())['headers'];link=h.get('Link',h.get('link',''))
last=int(re.search(r'[?&]page=(\d+)[^>]*>; rel="last"',link)[1])
pages={1:data}
with ThreadPoolExecutor(max_workers=4) as ex:
 for i,d in ex.map(fetch,range(2,last+1)):pages[i]=d
prs={p['number']:p for i in sorted(pages) for p in pages[i]}
allp=sorted(prs.values(),key=lambda p:p['number'])
(D/'open_prs_full.json').write_text(json.dumps(allp,ensure_ascii=False,indent=2))
keys=['number','title','body','html_url','state','draft','created_at','updated_at']
compact=[dict({k:p.get(k) for k in keys},head_sha=p['head']['sha'],head_ref=p['head']['ref'],head_repo=(p['head']['repo']or{}).get('full_name'),base_sha=p['base']['sha'],labels=[l['name'] for l in p['labels']]) for p in allp]
(D/'open_prs_metadata.json').write_text(json.dumps(compact,ensure_ascii=False,indent=2))
manifest={'captured_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'repository':'leanprover-community/mathlib4','pages':last,'raw_count':sum(map(len,pages.values())),'unique_pr_count':len(allp),'first_number':allp[0]['number'],'last_number':allp[-1]['number'],'rolling_capture':True,'pagination':'REST pulls state=open per_page=100 sort=created direction=asc; full Link lastpage enumeration','sha256':hashlib.sha256((D/'open_prs_metadata.json').read_bytes()).hexdigest()}
(D/'COLLECTION.json').write_text(json.dumps(manifest,indent=2))
print(json.dumps(manifest),flush=True)
