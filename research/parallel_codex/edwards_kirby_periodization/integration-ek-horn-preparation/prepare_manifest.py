"""READ-ONLY canonical preparation. Writes only this evidence directory.
Does not create canonical files, alter umbrella, compile or run Lake.
"""
from pathlib import Path
import datetime,hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];F=ROOT/'stable435/formal';MW=W.parent/'microbundle_relative_lift'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,x:(EV/n).write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
EK=['CompactEmbeddingFamily','ParametricConjugation','CylinderImageStrip','CylinderStretch','CylinderStretchControl','CylinderOrbitFibers','CylinderPasting','CylinderQuotient','CylinderIdentity','CylinderInteriorOpen','CylinderTorusHomeomorph']
MICRO=['HornSpatialDeformation','HornRepresentativeExtension','ActualLocalImmersion']
source={m:W/(m+'.lean') for m in EK};source.update({m:MW/(m+'.lean') for m in MICRO})
module={m:'Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.'+m for m in EK}
module.update({m:'Poincare4D.Freedman.Smoothing.Microbundle.'+m for m in MICRO[:2]});module[MICRO[2]]='Poincare4D.Freedman.Smoothing.OpenImmersion.ActualLocalImmersion'
roots=['CylinderTorusHomeomorph','HornRepresentativeExtension','ActualLocalImmersion']
pattern=r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$'
def imports(p):
 out=[]
 for l in parser.without_comments(p.read_text()).splitlines():
  l=l.strip()
  if not l or l in ['module','prelude']:continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  out.extend(m[1].split())
 return out
edges={};order=[];seen=set()
def visit(m):
 if m in seen:return
 seen.add(m);p=source[m];assert p.is_file();edges[m]=imports(p)
 for d in edges[m]:
  if d in source:visit(d)
  elif d.startswith('Poincare4D.'):
   assert (F/Path(*d.split('.')).with_suffix('.lean')).is_file(),d
  else:assert d.startswith(('Mathlib.','DifferentialGeometry.')),('unexpected raw import',m,d)
 order.append(m)
for m in roots:visit(m)
assert len(order)==14 and set(order)==set(EK+MICRO)
old={str(p.relative_to(ROOT)):sha(p) for p in sorted((F/'Poincare4D').rglob('*.lean'))};assert len(old)==718
baseline=ROOT/'research/parallel_codex/casson_design_realization/arbitrary_finite/integration-infinite-regular'
bv=json.loads((baseline/'verification.json').read_text());assert bv['pass']
census=json.loads((baseline/'default-native-census.json').read_text())
records=[]
review={m:W/'cylinder-quotient-independent/verification.json' for m in EK[:8]}
review.update({'CylinderIdentity':W/'cylinder-identity-independent/verification.json','CylinderInteriorOpen':W/'cylinder-interior-root-independent/verification.json','HornSpatialDeformation':MW/'horn-spatial-independent/verification.json','HornRepresentativeExtension':MW/'horn-representative-independent/verification.json','ActualLocalImmersion':MW/'actual-local-immersion-root-independent/verification.json'})
for m in order:
 p=source[m];s=p.read_text();assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',parser.without_comments(s)),m
 dest=F/Path(*module[m].split('.')).with_suffix('.lean');assert not dest.exists(),str(dest)
 t=re.sub(pattern,lambda h:h[1]+module.get(h[2],h[2])+h[3],s,flags=re.M)
 assert len(s.splitlines(keepends=True))==len(t.splitlines(keepends=True))
 changes=[]
 for i,(a,b) in enumerate(zip(s.splitlines(keepends=True),t.splitlines(keepends=True)),1):
  if a!=b:
   h=re.fullmatch(r'(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)',a);assert h and b==h[1]+module[h[2]]+h[3]
   changes.append(dict(line=i,before=a.rstrip('\n'),after=b.rstrip('\n')))
 if m in review:
  rp=review[m];v=json.loads(rp.read_text());assert v['pass'];rs='accepted independent source review'
  # Every accepted source must be hash-present in its independent snapshot.
  oldhash=json.loads((rp.parent/'hashes-after.json').read_text());assert oldhash.get(str(p.relative_to(ROOT)),oldhash.get(str(p)))==sha(p),(m,'sourcehash')
  rv={'path':str(rp.relative_to(ROOT)),'sha256':sha(rp),'pass':True}
 else:rs='PENDING final Torus body-freeze/author gate/root independent review; current source is a preparation snapshot only';rv=None
 records.append(dict(original_module=m,original_source=str(p.relative_to(ROOT)),source_sha256=sha(p),proposed_module=module[m],proposed_target=str(dest.relative_to(ROOT)),proposed_import_only_sha256=hashlib.sha256(t.encode()).hexdigest(),original_imports=edges[m],proposed_imports=[module.get(d,d) for d in edges[m]],only_import_lines_would_change=True,proposed_import_changes=changes,review_state=rs,accepted_review=rv))
save('old718-canonical-source-hashes.json',old)
save('manifest.json',dict(status='PREPARATION ONLY; NOT PROMOTED; explicit root authorization and Torus final acceptance required',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),canonical_writes_performed=False,old_canonical_count=718,new_source_count=14,expected_canonical_count=732,ek_source_count=11,horn_and_local_source_count=3,dependency_order=order,root_modules=[module[m] for m in roots],mapping=module,sources=records,prior_accepted_integration=dict(path=str((baseline/'verification.json').relative_to(ROOT)),sha256=sha(baseline/'verification.json'),**{'pass':True},prior_census_count=len(census),prior_census_path=str((baseline/'default-native-census.json').relative_to(ROOT)),prior_census_sha256=sha(baseline/'default-native-census.json')),umbrella_before_sha256=sha(F/'Poincare4D.lean'),planned_umbrella_imports=['import '+module[m] for m in roots],remaining_authorizations=['Torus final source/body freeze + actual authorPASS','Torus independent review actualPASS','root explicit canonical promotion authorization']))
print('PREPARATION ONLY manifest14, old718 -> expected732; no canonical writes')
