from pathlib import Path
import re,json,hashlib,collections,time
R=Path('/Users/zeng/Lean4D-worktrees/codex');W=R/'research/git_codex/newman_reference_build';L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
base=R/'research/git_codex/contractible_enclosing_core/evidence02'
bank=json.loads((base/'inherited-source-object-pairs.json').read_text());fresh=json.loads((base/'fresh-source-object-pairs.json').read_text());roots={}
for m,v in {**bank,**fresh}.items():
 p=Path(v['source']);root=p
 for _ in m.split('.'):root=root.parent
 roots.setdefault(m.split('.')[0],set()).add(root)
providers=[p for a in roots.values() for p in a]
cache=[base/'objects',L/'stable435/formal/.lake/build/lib/lean',L/'stable435/differential-geometry/.lake/build/lib/lean',L/'toolchains/lean-4.35.0-darwin_aarch64/lib/lean']
cache += [p/'.lake/build/lib/lean' for p in (L/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]
for p in L.glob('.mathlib*'):
 for q in [p,p/'Mathlib',p/'lib/lean',p/'.lake/build/lib/lean']:
  if q.is_dir() and (q/'Mathlib').is_dir():cache.append(q)
nodes={};unresolved=[];order=[]
def resolve(m):
 if m in fresh:return Path(fresh[m]['source'])
 if m in bank:return Path(bank[m]['source'])
 q=Path(*m.split('.')).with_suffix('.lean')
 for p in roots.get(m.split('.')[0],set())|set(providers):
  f=p/q
  if f.is_file():return f
 return None
def comments(s):
 # Strip nested block comments; imports are declaration-header tokens.
 out=[];i=0;n=0
 while i<len(s):
  if s.startswith('/-',i):n+=1;i+=2
  elif n and s.startswith('-/',i):n-=1;i+=2
  elif not n and s.startswith('--',i):
   e=s.find('\n',i);i=len(s) if e<0 else e
  else:
   if not n:out.append(s[i])
   elif s[i]=='\n':out.append('\n')
   i+=1
 return ''.join(out)
def visit(m):
 if m in nodes:return
 p=resolve(m)
 if p is None:unresolved.append(m);nodes[m]={'missing_source':True};return
 s=p.read_text();im=[]
 for line in comments(s).splitlines():
  if not line.strip():continue
  if re.fullmatch(r'\s*(?:module|prelude)\s*',line):continue
  z=re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$',line)
  if z:im += [v for v in z.group(1).split() if v != 'all' and re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_0-9]+)*',v)]
  else:break
 obj=next((c/Path(*m.split('.')).with_suffix('.olean') for c in cache if (c/Path(*m.split('.')).with_suffix('.olean')).is_file()),None)
 nodes[m]={'source':str(p),'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'imports':im,'available_object':str(obj) if obj else None,'in_core_source_main_bank':m in bank or m in fresh}
 for x in im:visit(x)
 order.append(m)
start=time.monotonic();target='DifferentialGeometry.Topology.Engulfing.NewmanTheorem';visit(target)
umb=[(m,v['imports']) for m,v in nodes.items() if any(i=='Mathlib' for i in v.get('imports',[]))]
(W/'direct-import-dag.json').write_text(json.dumps({'target':target,'providers':list(map(str,providers)),'cache_candidates':list(map(str,cache)),'nodes':nodes,'order':order,'unresolved':unresolved,'umbrella_importers':umb},indent=2)+'\n')
missing=[m for m,v in nodes.items() if not v.get('available_object')]
print(json.dumps({'elapsed':time.monotonic()-start,'closure':len(nodes),'unresolved':unresolved,'namespace_counts':dict(collections.Counter(m.split('.')[0] for m in nodes)),'missing_objects':len(missing),'missing_by_namespace':dict(collections.Counter(m.split('.')[0] for m in missing)),'direct_imports':nodes[target]['imports'],'Mathlib_umbrella_importers':umb,'first_missing':missing[:30]},indent=2))
