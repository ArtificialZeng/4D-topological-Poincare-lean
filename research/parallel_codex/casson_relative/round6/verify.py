#!/usr/bin/env python3
"""Round-six complete-source author check; old objects are provisional reuse."""
from pathlib import Path
import datetime, hashlib, json, os, re, subprocess, sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
ROOT=W.parents[3]
OLD=ROOT/'research/core_framed_tube_bridge'
E=W/'final_evidence';E.mkdir(exist_ok=True)
O=W/'fresh_objects';O.mkdir(exist_ok=True)
names=['ActualCapNeighborhood','CapProductAcrossSeams','FiniteCapSeamConsumer','AmbientCapCharts']
sources=[W/(n+'.lean') for n in names]
c=json.loads((W/'environment.json').read_text())
env=dict(os.environ,LEAN_PATH=str(O)+':'+c['LEAN_PATH'].split(':',1)[1],PYTHONDONTWRITEBYTECODE='1')
(E/'environment.json').write_text(json.dumps({'LEAN':c['LEAN'],'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def clean(s):
 out=[];i=0;depth=0;string=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i):depth+=1;i+=2
   elif s.startswith('-/',i):depth-=1;i+=2
   else:
    if s[i]=='\n':out.append('\n')
    i+=1
  elif string:
   out.append(s[i])
   if s[i]=='\\' and i+1<len(s):out.append(s[i+1]);i+=2;continue
   if s[i]=='"':string=False
   i+=1
  elif s.startswith('/-',i):depth=1;i+=2
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:
   out.append(s[i]);string=s[i]=='"';i+=1
 return ''.join(out)
queries=[];by_file={}
for p in sources:
 stack=[];decls=[]
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if m:=re.match(r'^namespace\s+(\S+)',line):stack.append(m[1]);continue
  if re.match(r'^end(?:\s|$)',line):
   if stack:stack.pop()
   continue
  if m:=re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s({:]+)',line):
   assert stack,(p,line)
   assert m[1] not in ['structure','inductive'],('generated declarations need explicit audit',p,line)
   decls.append('.'.join(stack+[m[2]]))
 by_file[p.name]=decls;queries+=decls
assert len(set(queries))==len(queries)
(W/'AxiomAudit.lean').write_text('import AmbientCapCharts\n\n'+''.join('#print axioms '+q+'\n' for q in queries))
(E/'declarations.json').write_text(json.dumps(by_file,indent=2)+'\n')
# Resolve the actual ordered source and object overlays; do not rebuild old trees.
paths=list(map(Path,env['LEAN_PATH'].split(':')))
source_paths=[W]
for p in paths[1:]:
 if str(p).endswith('/.lake/build/lib/lean'):q=Path(str(p)[:-len('/.lake/build/lib/lean')])
 elif p.name=='generator_whole_disk_objects':q=p.parent
 elif p.name=='objects':q=p.parent
 elif p.name=='lean' and p.parent.name=='lib':q=p.parent.parent/'src/lean'
 else:q=p
 if q.is_dir() and q not in source_paths:source_paths.append(q)
toolroot=Path(c['LEAN']).parent.parent
for p in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',toolroot/'src/lean',toolroot/'src/lean/lake']:
 if p not in source_paths:source_paths.append(p)
seen=set();modules={};unresolved=[]
def visit(p):
 p=p.resolve()
 if p in seen:return
 seen.add(p)
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if not line or line in ['module','prelude']:continue
  m=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  for mod in m[1].split():resolve(mod)
def resolve(mod):
 if mod in modules:return
 rel=Path(*mod.split('.'))
 sp=next((p/rel.with_suffix('.lean') for p in source_paths if (p/rel.with_suffix('.lean')).is_file()),None)
 op=next((p/rel.with_suffix('.olean') for p in paths if (p/rel.with_suffix('.olean')).is_file()),None)
 modules[mod]={'source':str(sp) if sp else None,'object':str(op) if op else None}
 if sp:visit(sp)
 else:unresolved.append(mod)
for p in sources+[W/'AxiomAudit.lean']:visit(p)
resolve('Init')
for p in [W/'environment.json',W/'verify.py',W/'compile.py',OLD/'GeneratorWholeDisk-freeze.json',OLD/'generator_whole_disk_evidence/verification.json',OLD/'generator_whole_disk_evidence/fresh-object-hashes.json',ROOT/'research/core_reference_cancellation/finite-environment.json']:
 seen.add(p)
for p in source_paths:
 for n in ['lakefile.toml','lakefile.lean','lean-toolchain','lake-manifest.json']:
  if (p/n).is_file():seen.add(p/n)
def hashes():return {str(p):sha(p) for p in sorted(seen)}
before=hashes();(E/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
# Exact read-only objects selected by the old overlay, including package/standard caches.
old_objs={str(Path(v['object'])):sha(Path(v['object'])) for v in modules.values() if v['object'] and not Path(v['object']).is_relative_to(W)}
(E/'reused-object-hashes.json').write_text(json.dumps(old_objs,indent=2)+'\n')
(E/'import-resolution.json').write_text(json.dumps(modules,indent=2)+'\n')
old_expected=json.loads((OLD/'generator_whole_disk_evidence/fresh-object-hashes.json').read_text())
old_objects_match=all(sha(ROOT/p)==h for p,h in old_expected.items())
old_freeze=json.loads((OLD/'GeneratorWholeDisk-freeze.json').read_text())
old_sources_match=all(sha(ROOT/p)==h for p,h in old_freeze['sources'].items())
runs=[]
for p in sources+[W/'AxiomAudit.lean']:
 cmd=[c['LEAN'],'--root='+str(W),str(p),'-o',str(O/(p.stem+'.olean'))]
 r=subprocess.run(cmd,cwd=W,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (E/(p.stem+'.log')).write_text(r.stdout)
 runs.append({'source':p.name,'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(r.stdout.encode()),'warnings':r.stdout.count('warning:')})
 print(p.name,r.returncode,len(r.stdout.encode()),flush=True)
 if r.returncode:print(r.stdout,flush=True);break
log=(E/'AxiomAudit.log').read_text() if (E/'AxiomAudit.log').exists() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({v.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for v in a.split(',') if v.strip()})
forbidden=[{'source':p.name,'token':t} for p in sources for t in re.findall(r'\b(?:sorry|admit|axiom|unsafe|sorryAx)\b',clean(p.read_text()))]
after=hashes();(E/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
old_objects_unchanged=all(sha(Path(p))==h for p,h in old_objs.items())
prior=json.loads((W/'prior-freeze.json').read_text())
prior_unchanged=all(sha(W.parent/p)==h for p,h in prior.items())
passed=len(runs)==len(sources)+1 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and queries==reported and set(axioms)<={'propext','Classical.choice','Quot.sound'} and not forbidden and not unresolved and before==after and old_objects_unchanged and old_objects_match and old_sources_match and prior_unchanged
res={'pass':passed,'scope':'Author check of all four complete new sources and every explicit public declaration. No independent review claimed. Older whole-disk objects are provisional frozen author-PASS reuse; pending independent review is not upgraded here.','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'toolchain':subprocess.check_output([c['LEAN'],'--version'],text=True).strip(),'mathlib_revision':'56a005855ea17e0b0958f73ec801ae140b0a1679','sources':{p.name:sha(p) for p in sources},'axiom_queries':len(queries),'axioms':axioms,'forbidden_tokens':forbidden,'unresolved_imports':unresolved,'header_and_config_hash_count':len(before),'reused_object_count':len(old_objs),'old_author_objects_match_frozen_evidence':old_objects_match,'old_sources_match_freeze':old_sources_match,'old_objects_unchanged':old_objects_unchanged,'tracked_sources_and_config_unchanged':before==after,'prior_round3_round4_interrupted_round5_unchanged':prior_unchanged,'runs':runs}
(E/'verification.json').write_text(json.dumps(res,indent=2)+'\n')
(E/'fresh-object-hashes.json').write_text(json.dumps({str(p.relative_to(W)):sha(p) for p in sorted(O.glob('*.olean'))},indent=2)+'\n')
print(json.dumps({k:v for k,v in res.items() if k not in ['runs','sources']},indent=2),flush=True)
sys.exit(0 if passed else 1)
