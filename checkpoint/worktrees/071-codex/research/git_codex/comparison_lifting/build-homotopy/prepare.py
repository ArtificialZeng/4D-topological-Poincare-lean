"""Normal build support: fresh missing pinned Mathlib imports only, no audit."""
from pathlib import Path
import json,re,os,hashlib
W=Path(__file__).resolve().parent;R=W.parent
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
M=L/'stable435/formal/.lake/packages/mathlib';cache=M/'.lake/build/lib/lean';support=W.parent/'build-fundamental-support/objects'

e=json.loads((R/'build-kan-path/environment.json').read_text());T=Path(e['tool']);O=W/'objects';assert not any(p.is_file() and not p.is_symlink() for p in O.rglob('*'));O.mkdir(exist_ok=True)
source_roots={'Mathlib':M,'Lean':L/'toolchains/lean-4.35.0-darwin_aarch64/src/lean','Std':L/'toolchains/lean-4.35.0-darwin_aarch64/src/lean','Init':L/'toolchains/lean-4.35.0-darwin_aarch64/src/lean'}
for n in ['batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','Cli']:
 p=M/'.lake/packages'/n
 if not p.exists():p=L/'stable435/formal/.lake/packages'/n
 for k in {'batteries':['Batteries'],'Qq':['Qq'],'aesop':['Aesop'],'proofwidgets':['ProofWidgets'],'importGraph':['ImportGraph'],'LeanSearchClient':['LeanSearchClient'],'plausible':['Plausible'],'Cli':['Cli']}[n]:source_roots[k]=p
suffixes=['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']
roots=[Path(p) for p in e['LEAN_PATH'].split(':') if Path(p).is_dir()]+[L/'toolchains/lean-4.35.0-darwin_aarch64/lib/lean']
def old_obj(m):
 rel=Path(*m.split('.')).with_suffix('.olean')
 if m.startswith('Mathlib.'):
  p=support/rel
  if p.exists():return p
  p=cache/rel;return p if p.exists() else None
 for r in roots:
  p=r/rel
  if p.exists():return p
 return None
def source(m):
 r=source_roots.get(m.split('.')[0]);p=r/Path(*m.split('.')).with_suffix('.lean') if r else None
 return p if p and p.exists() else None
def imports(p):
 txt=p.read_text();out=[];level=0
 for line in txt.splitlines():
  clean='';i=0
  while i<len(line):
   if line[i:i+2]=='/-':level+=1;i+=2
   elif level and line[i:i+2]=='-/':level-=1;i+=2
   elif not level and line[i:i+2]=='--':break
   else:
    if not level:clean+=line[i]
    i+=1
  mat=re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$',clean)
  if mat:
   out += [s for s in mat[1].split() if s.split('.')[0] in source_roots and re.fullmatch(r'[A-Za-z_][\w]*(?:\.[A-Za-z_][\w]*)*',s)]
 return out
seen=set();active=set();order=[];graph={};missing=[];unresolved=[]
def visit(m):
 if m in seen:return
 assert m not in active,('IMPORT_CYCLE',m);active.add(m)
 p=source(m);obj=old_obj(m)
 if p:
  graph[m]=imports(p)
  for d in graph[m]:visit(d)
 elif not obj:unresolved.append(m)
 if not obj:
  missing.append(m)
  assert m.startswith('Mathlib.') and p,('UNSUPPORTED_MISSING',m,p)
 active.remove(m);seen.add(m);order.append(m)
targets=['Mathlib.AlgebraicTopology.SimplicialSet.Homotopy','Init','Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic','Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations','Mathlib.CategoryTheory.Equivalence','Mathlib.CategoryTheory.EqToHom']
for target in targets:visit(target)
assert not unresolved,unresolved
fresh=[m for m in order if m in missing]
(W/'plan.json').write_text(json.dumps({'targets':targets,'fresh_order':fresh,'fresh_count':len(fresh),'import_closure':len(order),'direct_imports':graph,'pinned_source_root':str(M),'original_environment':e},indent=2)+'\n')
print('CLOSURE',len(order),'FRESH',len(fresh),flush=True)
for m in fresh:print('FRESH',m,flush=True)
assert len(fresh)<=40,('STOP_FRESH_BUDGET',len(fresh))
aliases={}
for m in order:
 old=old_obj(m)
 if old is None:continue
 for suf in suffixes:
  p=old.with_suffix(suf)
  if not p.is_file():continue
  q=O/Path(*m.split('.')).with_suffix(suf);q.parent.mkdir(parents=True,exist_ok=True);
  if not q.exists():q.symlink_to(p.resolve())
  assert q.resolve()==p.resolve()
  aliases[str(q)]=str(p.resolve())
(W/'aliases.json').write_text(json.dumps(aliases,indent=2)+'\n')
(W/'environment.json').write_text(json.dumps({'tool':str(T),'LEAN_PATH':str(O),'source_root':str(M),'source_order':fresh,'purpose':'normal missing-import build support only; not independent review/acceptance','shared_cache_mutation':False,'present_sources_rebuilt':False},indent=2)+'\n')
