from pathlib import Path
import re,json,hashlib,datetime
D=Path(__file__).parent
checked=[];missing=[];wrong=[]
for p in sorted((D/'diffs').glob('*.diff')):
 n=int(p.stem);cur=None;new=None
 for part in p.read_text().split('diff --git ')[1:]:
  first=part.splitlines()[0];m=re.search(r' b/(.+)$',first)
  if not m:continue
  path=m[1]
  if 'deleted file mode' in part:continue
  if not path.endswith('.lean')or path=='Mathlib.lean':continue
  out=D/'sources'/str(n)/path
  if not out.exists():missing.append([n,path]);continue
  ix=re.search(r'^index [0-9a-f]+\.\.([0-9a-f]+)',part,re.M)
  if not ix:continue
  if set(ix[1])=={'0'}:continue
  b=out.read_bytes();sha=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
  v={'pr':n,'path':path,'diff_new_blob':ix[1],'actual_git_blob':sha,'matches':sha.startswith(ix[1])};checked.append(v)
  if not v['matches']:wrong.append(v)
x={'checked_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_lean_files':len(checked),'all_frozen_head_sources_match_diff_new_blob':not wrong,'mismatches':wrong,'missing':missing,'checks':checked}
(D/'DIFF_HEAD_CONSISTENCY.json').write_text(json.dumps(x,indent=2));print(json.dumps({k:v for k,v in x.items()if k!='checks'},indent=2))
