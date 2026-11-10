from pathlib import Path
from collections import Counter
import hashlib, json, re

root=Path(__file__).resolve().parents[1]
failures=[]
receipts=sorted((root/'build').glob('*.json'))
for path in receipts:
    x=json.loads(path.read_text())
    for key,digest_key in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('olean_path','olean_sha256')]:
        if x.get(key) and x.get(digest_key):
            target=Path(x[key])
            got=hashlib.sha256(target.read_bytes()).hexdigest() if target.exists() else None
            if got!=x[digest_key]: failures.append(f'{path.name}: {key} digest mismatch')
    src=root/'source'/(x['module']+'.lean')
    if hashlib.sha256(src.read_bytes()).hexdigest()!=x['source_sha256']:
        failures.append(f'{path.name}: current source mismatch')
    if x['exit_code']!=0 or x.get('watchdog_kill'):
        failures.append(f'{path.name}: failed or killed official build')

# Remove nested Lean comments and strings, then scan code tokens.
for path in sorted((root/'source').glob('*.lean')):
    s=path.read_text(); out=[]; i=0; depth=0; string=False
    while i<len(s):
        if depth:
            if s.startswith('/-',i): depth+=1; i+=2
            elif s.startswith('-/',i): depth-=1; i+=2
            else: i+=1
        elif string:
            if s[i]=='\\': i+=2
            elif s[i]=='"': string=False; i+=1
            else: i+=1
        elif s.startswith('/-',i): depth=1; i+=2
        elif s.startswith('--',i):
            j=s.find('\n',i); i=len(s) if j<0 else j
        elif s[i]=='"': string=True; i+=1
        else: out.append(s[i]); i+=1
    clean=''.join(out)
    for token in ['sorry','admit','sorryAx','unsafe','partial','implemented_by','native_decide','axiom']:
        if re.search(r'(?<![A-Za-z0-9_])'+token+r'(?![A-Za-z0-9_])',clean):
            failures.append(f'{path.name}: forbidden code token {token}')

failed_probes=Counter()
for path in (root/'dev/probe/runs').glob('*/log.txt'):
    m=re.search(r'exit=(-?\d+)',path.read_text())
    if m and m.group(1)!='0': failed_probes[path.parent.name.split('-',1)[1]]+=1
for mod,count in failed_probes.items():
    if count>=15: failures.append(f'{mod}: probe strike cap reached ({count})')

mathmods={p.stem for p in (root/'source').glob('*.lean') if not p.stem.startswith('Audit')}
audit=(root/'source/AuditIdealHoleM.lean').read_text()
imports=set(re.findall(r'^import (\w+)$',audit,re.M))
if mathmods-imports: failures.append(f'audit missing own modules: {sorted(mathmods-imports)}')
print(f'Official receipts verified: {len(receipts)}')
print(f'Mathematical modules covered: {len(mathmods)}')
print(f'Failed probes: {sum(failed_probes.values())}; largest per-module count: {max(failed_probes.values(),default=0)}')
for f in failures: print('FAIL:',f)
if failures: raise SystemExit(1)
print('DELIVERY_ARTIFACT_VERIFICATION_PASS')
