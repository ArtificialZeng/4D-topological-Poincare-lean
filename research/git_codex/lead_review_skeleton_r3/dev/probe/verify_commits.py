from pathlib import Path
import subprocess,json,hashlib
R=Path(__file__).resolve().parents[2];S=R.parent/'lead_section10_skeleton'
prefix='research/git_codex/lead_section10_skeleton/'
rows=[]
for commit in ['a43a6b24f','b680846f9']:
 out=subprocess.run(['git','ls-tree','-rz','--full-tree',commit,'--',prefix],cwd=R,capture_output=True,check=True).stdout
 mismatches=[];count=0
 for ent in out.split(b'\0'):
  if not ent:continue
  meta,n=ent.split(b'\t',1);mode,kind,oid=meta.split()
  if kind!=b'blob':continue
  n=n.decode();p=S/n[len(prefix):]
  b=subprocess.run(['git','cat-file','blob',oid.decode()],cwd=R,capture_output=True,check=True).stdout
  count+=1
  if not p.exists() or p.read_bytes()!=b:mismatches.append(n)
 rows.append({'commit':commit,'tracked_files_checked':count,'mismatches':mismatches})
 assert not mismatches,(commit,mismatches)
(R/'dev/probe/COMMIT_CHECKS.json').write_text(json.dumps(rows,indent=2)+'\n')
print(rows)
