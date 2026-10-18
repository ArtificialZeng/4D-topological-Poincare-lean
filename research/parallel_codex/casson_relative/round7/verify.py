#!/usr/bin/env python3
"""Round-seven complete-source author check, peer-39/whitelist-12 and provisional A6."""
from pathlib import Path
import datetime, hashlib, json, os, re, subprocess, sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
ROOT=W.parents[3]
OLD=ROOT/'research/core_framed_tube_bridge'
PEER=W.parent.parent/'older_compression_peer_review/evidence'
A6=W.parent/'round6'
E=W/'final_evidence';E.mkdir(exist_ok=True)
O=W/'fresh_objects';O.mkdir(exist_ok=True)
names=['ActualUncutBoundary','PageChartFromCoordinates','FiniteOuterDiskRead','OuterBoundaryHalfPlane','OutsideInteriorCharts','LocalInteriorCharts','OuterRimCharts']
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
(W/'AxiomAudit.lean').write_text('import OuterRimCharts\nimport OutsideInteriorCharts\nimport LocalInteriorCharts\n\n'+''.join('#print axioms '+q+'\n' for q in queries))
(E/'declarations.json').write_text(json.dumps(by_file,indent=2)+'\n')
# Resolve the actual ordered source and object overlays; do not rebuild old trees.
paths=list(map(Path,env['LEAN_PATH'].split(':')))
source_paths=[W,A6]+list(map(Path,c['source_search_paths']))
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
for p in [W/'environment.json',W/'verify.py',W/'compile.py',PEER/'verification.json',PEER/'freeze-input.json',PEER/'environment.json',PEER/'cache-reuse.json',A6/'FREEZE.json',A6/'final_evidence/verification.json',A6/'final_evidence/fresh-object-hashes.json']:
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
peer_v=json.loads((PEER/'verification.json').read_text())
peer_freeze=json.loads((PEER/'freeze-input.json').read_text())
peer_39_sources_match=all(sha(ROOT/p)==h for p,h in peer_freeze['sources'].items())
peer_12_match=all(sha(ROOT/v['source'])==v['source_sha256'] and sha(ROOT/v['selected_alias'])==v['sha256'] for v in peer_freeze['older_research_prerequisites'].values())
a6_v=json.loads((A6/'final_evidence/verification.json').read_text())
a6_sources_match=all(sha(A6/p)==h for p,h in a6_v['sources'].items())
a6_objects_match=all(sha(A6/p)==h for p,h in json.loads((A6/'final_evidence/fresh-object-hashes.json').read_text()).items())
research_selected={m:v for m,v in modules.items() if v['object'] and Path(v['object']).is_relative_to(ROOT/'research') and not Path(v['object']).is_relative_to(W)}
allowed_research=set(peer_freeze['older_research_prerequisites'])|{Path(p).stem for p in peer_freeze['sources']}|set(Path(p).stem for p in a6_v['sources'])
research_whitelist_ok=set(research_selected)<=allowed_research and all(Path(v['object']).parent in [PEER/'objects',PEER/'prerequisite-objects',A6/'fresh_objects'] for v in research_selected.values())
(E/'selected-research-caches.json').write_text(json.dumps(research_selected,indent=2)+'\n')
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
prior_changed=[p for p,h in prior.items() if not (W.parent/p).is_file() or sha(W.parent/p)!=h]
prior_static_unchanged=set(prior_changed)<={'stderr-round7.log'}
prior_exceptions=[{'path':p,'initial_sha256':prior[p],'current_sha256':sha(W.parent/p),'status':'Active current-round CLI stderr log outside proof artifacts; no worker write command targets it.'} for p in prior_changed]
(E/'prior-static-check.json').write_text(json.dumps({'static_unchanged':prior_static_unchanged,'active_runner_exceptions':prior_exceptions},indent=2)+'\n')
passed=len(runs)==len(sources)+1 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and queries==reported and set(axioms)<={'propext','Classical.choice','Quot.sound'} and not forbidden and not unresolved and before==after and old_objects_unchanged and peer_v['pass'] and peer_39_sources_match and peer_12_match and a6_v['pass'] and a6_sources_match and a6_objects_match and research_whitelist_ok and prior_static_unchanged
res={'pass':passed,'scope':'Author full-source check of round7 actual remaining disk charts. Reuses the independent PASS 39-source disk-chain objects and its exact 12 prerequisite whitelist; frozen A6 four-source author-PASS objects are provisional while separate review is pending. No independent review of round7 claimed.','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'toolchain':subprocess.check_output([c['LEAN'],'--version'],text=True).strip(),'mathlib_revision':'56a005855ea17e0b0958f73ec801ae140b0a1679','sources':{p.name:sha(p) for p in sources},'axiom_queries':len(queries),'axioms':axioms,'forbidden_tokens':forbidden,'unresolved_imports':unresolved,'header_and_config_hash_count':len(before),'reused_object_count':len(old_objs),'peer39_independent_pass':peer_v['pass'],'peer39_sources_match':peer_39_sources_match,'peer12_whitelist_matches':peer_12_match,'A6_author_pass':a6_v['pass'],'A6_sources_match':a6_sources_match,'A6_objects_match':a6_objects_match,'A6_independent_review_status':'pending at turn start; not upgraded by this run','selected_research_caches_restricted_to_peer39_peer12_A6four':research_whitelist_ok,'old_objects_unchanged':old_objects_unchanged,'tracked_sources_and_config_unchanged':before==after,'earlier_static_worker_artifacts_unchanged':prior_static_unchanged,'active_runner_log_exceptions':prior_exceptions,'runs':runs}
(E/'verification.json').write_text(json.dumps(res,indent=2)+'\n')
(E/'fresh-object-hashes.json').write_text(json.dumps({str(p.relative_to(W)):sha(p) for p in sorted(O.glob('*.olean'))},indent=2)+'\n')
print(json.dumps({k:v for k,v in res.items() if k not in ['runs','sources']},indent=2),flush=True)
sys.exit(0 if passed else 1)
