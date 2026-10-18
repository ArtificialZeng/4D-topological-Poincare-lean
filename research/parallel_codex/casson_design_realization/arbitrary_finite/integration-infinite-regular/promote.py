from pathlib import Path
from datetime import datetime, timezone
import hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
EV=Path(__file__).resolve().parent; W=EV.parent; ROOT=W.parents[3]; F=ROOT/'stable435/formal'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,x:(EV/n).write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
def imports(p):
 out=[]
 for l in parser.without_comments(p.read_text()).splitlines():
  l=l.strip()
  if not l or l in ['module','prelude']:continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  out.extend(m[1].split())
 return out
pf=json.loads((W/'promotion-preflight/preflight.json').read_text())
candidates={m:ROOT/d['source'] for m,d in pf['combined']['new_sources'].items()}
for m in ['InfiniteCorrectedBlockCover','InfiniteCorrectedBlockRelation','InfiniteCorrectedBlockQuotient']:candidates[m]=W/(m+'.lean')
MW=ROOT/'research/parallel_codex/microbundle_relative_lift'
for m in ['RegularPathLocalChart','RegularIntervalLift','RegularInitialTransport']:candidates[m]=MW/(m+'.lean')
aliases=dict(pf['tree']['existing_canonical_import_rewrites']);aliases['SupportedConstantFamilyRaise']='Poincare4D.Freedman.Smoothing.Microbundle.SupportedConstantFamilyRaise'
roots=['InfiniteCorrectedBlockQuotient','RegularInitialTransport'];order=[];seen=set();edges={}
def walk(m):
 if m in seen:return
 seen.add(m);p=candidates[m];assert p.is_file();edges[m]=imports(p)
 for d in edges[m]:
  if d in candidates:walk(d)
  elif d in aliases:assert (F/Path(*aliases[d].split('.')).with_suffix('.lean')).is_file()
  elif d.startswith('Poincare4D.'):assert (F/Path(*d.split('.')).with_suffix('.lean')).is_file(),d
  else:assert d.startswith(('Mathlib.','DifferentialGeometry.')),('unmapped import',m,d)
 order.append(m)
for m in roots:walk(m)
assert len(order)==20 and len([m for m in order if m.startswith('Regular')])==3
mapping={m:('Poincare4D.Freedman.Smoothing.Microbundle.' if m.startswith('Regular') else 'Poincare4D.Freedman.Casson.TreeRealization.')+m for m in order}
mapping.update(aliases)
old={str(p.relative_to(ROOT)):sha(p) for p in sorted((F/'Poincare4D').rglob('*.lean'))};assert len(old)==698
save('old-canonical-hashes.json',old)
accepted=[W/'infinite-corrected-independent/verification.json',W/'actual-tree-root-independent/verification.json',W/'child-replacement-root-independent/verification.json',W/'finite-window-root-independent/verification.json',MW/'regular-lift-independent/verification.json']
for p in accepted:assert json.loads(p.read_text())['pass']
for m,d in pf['combined']['new_sources'].items():assert sha(candidates[m])==d['sha256']
freeze=json.loads((W/'infinite-corrected-source-freeze.json').read_text())
for m,d in freeze['sources'].items():assert sha(candidates[m])==d['sha256']
for m in [x for x in order if x.startswith('Regular')]:assert sha(candidates[m])==json.loads((MW/(m+'-source-freeze.json')).read_text())['source_sha256']
records=[];inputs={}
for m in order:
 p=candidates[m];s=p.read_text();clean=parser.without_comments(s)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',clean),m
 dest=F/Path(*mapping[m].split('.')).with_suffix('.lean');assert not dest.exists()
 def replace(h):return h[1]+mapping.get(h[2],h[2])+h[3]
 pattern=r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$'
 t=re.sub(pattern,replace,s,flags=re.M)
 inv={v:k for k,v in mapping.items()}
 restored=re.sub(pattern,lambda h:h[1]+inv.get(h[2],h[2])+h[3],t,flags=re.M)
 # Existing fully-qualified imports are fixed verbatim, so compare line-wise after undoing only changed lines.
 original=s.splitlines(keepends=True);promoted=t.splitlines(keepends=True);assert len(original)==len(promoted)
 for a,b in zip(original,promoted):
  if a!=b:
   ma=re.fullmatch(r'(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)',a);assert ma and b==ma[1]+mapping[ma[2]]+ma[3]
 dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(t)
 records.append(dict(original_module=m,source=str(p.relative_to(ROOT)),source_sha256=sha(p),module=mapping[m],promoted=str(dest.relative_to(ROOT)),promoted_sha256=sha(dest),imports_before=edges[m],imports_after=imports(dest),proof_body_import_only=True))
 inputs[str(p.relative_to(ROOT))]=sha(p)
for p in accepted+[W/'infinite-corrected-source-freeze.json',W/'promotion-preflight/preflight.json']+[MW/(m+'-source-freeze.json') for m in order if m.startswith('Regular')]:inputs[str(p.relative_to(ROOT))]=sha(p)
compat=pf['additional_tree_reference_compatibility']
for m,d in compat.items():
 a=ROOT/d['original'];b=ROOT/d['accepted_port'];assert sha(a)==d['original_sha256'] and sha(b)==d['accepted_port_sha256']
 assert a.read_text().replace('import Mathlib.Data.Setoid.Basic','import Mathlib.Order.Setoid.Basic',1)==b.read_text()
 inputs[str(b.relative_to(ROOT))]=sha(b)
umbrella=F/'Poincare4D.lean';(EV/'umbrella-before.lean').write_bytes(umbrella.read_bytes());added=['import '+mapping[m] for m in roots]
assert all(x not in umbrella.read_text() for x in added);umbrella.write_text(umbrella.read_text()+'\n'.join(added)+'\n')
save('research-input-hashes.json',inputs);save('dependency-order.json',order)
save('promotion.json',dict(recorded_utc=datetime.now(timezone.utc).isoformat(),old_canonical_count=698,new_canonical_count=718,new_source_count=20,tree_source_count=17,regular_source_count=3,roots=roots,source_order=order,sources=records,import_rewrite_mapping=mapping,compatibility_prerequisites=compat,accepted_review_evidence=[str(p.relative_to(ROOT)) for p in accepted],umbrella_added_imports=added,umbrella_sha256=sha(umbrella),proof_body_import_only=True))
print('PROMOTED import-only',len(order), 'canonical 698 -> 718', 'roots',added)
