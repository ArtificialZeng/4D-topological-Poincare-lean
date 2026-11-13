from pathlib import Path
import hashlib,json,sys
r=Path(__file__).resolve().parent.parent;m=sys.argv[1];p=r/'source'/(m+'.lean')
j=json.loads(sorted((r/'build').glob(m+'-*.json'))[-1].read_text())
h=hashlib.sha256(p.read_bytes()).hexdigest();assert j['exit_code']==0 and j['source_sha256']==h
f=r/'TARGET_FREEZE.sha256';s=f.read_text() if f.exists() else '';line=h+'  '+str(p.relative_to(r))+'\n'
assert str(p.relative_to(r)) not in s
with f.open('a') as out:out.write(line)
