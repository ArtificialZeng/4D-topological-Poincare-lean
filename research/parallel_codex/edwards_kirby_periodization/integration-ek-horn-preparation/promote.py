"""AUTHORIZED import-only14 promotion. Frozen originals/old718/reference/config unchanged."""
from pathlib import Path
import datetime,hashlib,json,re
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];F=ROOT/'stable435/formal';MW=W.parent/'microbundle_relative_lift'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
assert not (EV/'promotion.json').exists()
P=json.loads((EV/'manifest.json').read_text());assert P['old_canonical_count']==718 and len(P['sources'])==14
(EV/'manifest-preparation.json').write_bytes((EV/'manifest.json').read_bytes())
old=json.loads((EV/'old718-canonical-source-hashes.json').read_text());assert len(old)==718
assert all(sha(ROOT/p)==h for p,h in old.items());assert len(list((F/'Poincare4D').rglob('*.lean')))==718
prior=ROOT/'research/parallel_codex/casson_design_realization/arbitrary_finite/integration-infinite-regular'
assert json.loads((prior/'verification.json').read_text())['pass']
oldobj={**json.loads((prior/'old-native-object-hashes.json').read_text()),**json.loads((prior/'default-native-new-object-hashes.json').read_text())}
N=F/'.lake/build/lib/lean';native={}
def family(p):return sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
for s in old:
 m=str(Path(s).relative_to('stable435/formal').with_suffix('')).replace('/','.')
 o=N/Path(*m.split('.')).with_suffix('.olean');assert o.is_file(),m
 for a in family(o):
  assert str(a.resolve()) in oldobj and oldobj[str(a.resolve())]==sha(a),(m,a,'not accepted original native artifact')
  native[str(a.resolve())]=sha(a)
save('old718-native-object-hashes.json',native)
R=W/'cylinder-torus-root-independent';A=W/'cylinder-torus-evidence'
assert json.loads((R/'verification.json').read_text())['pass']
assert json.loads((A/'verification.json').read_text())['pass']
tf=json.loads((W/'CylinderTorusHomeomorph-source-freeze.json').read_text());assert tf['source_sha256']=='a759881bba78ee5f21a13ec77dad3004fddcd59dcdab6339e92b038257b1c025'
for m,d in tf['sources'].items():assert sha(ROOT/d['source'])==d['sha256']
accepted=set();records=[];staged=[];inputs={};mapping=P['mapping'];pat=r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$'
for d in P['sources']:
 m=d['original_module'];src=ROOT/d['original_source'];assert sha(src)==d['source_sha256'],m
 if m=='CylinderTorusHomeomorph':
  rp=R/'verification.json';assert json.loads(rp.read_text())['source_sha256']==sha(src)
  d['accepted_review']={'path':str(rp.relative_to(ROOT)),'sha256':sha(rp),'pass':True};d['review_state']='FINAL root independent fresh11 all215std3 accepted'
 rp=ROOT/d['accepted_review']['path'];assert json.loads(rp.read_text())['pass'] and sha(rp)==d['accepted_review']['sha256'];accepted.add(rp)
 s=src.read_text();t=re.sub(pat,lambda h:h[1]+mapping.get(h[2],h[2])+h[3],s,flags=re.M)
 assert hashlib.sha256(t.encode()).hexdigest()==d['proposed_import_only_sha256'],m
 before=s.splitlines(keepends=True);after=t.splitlines(keepends=True);assert len(before)==len(after)
 for a,b in zip(before,after):
  if a!=b:
   h=re.fullmatch(r'(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)',a);assert h and b==h[1]+mapping[h[2]]+h[3]
 dest=ROOT/d['proposed_target'];assert not dest.exists();staged.append((dest,t))
 records.append(dict(original_module=m,source=str(src.relative_to(ROOT)),source_sha256=sha(src),module=mapping[m],promoted=str(dest.relative_to(ROOT)),promoted_sha256=hashlib.sha256(t.encode()).hexdigest(),imports_before=d['original_imports'],imports_after=d['proposed_imports'],proof_body_import_only=True,accepted_review=d['accepted_review']))
 inputs[str(src.relative_to(ROOT))]=sha(src)
for p in accepted|{W/'CylinderTorusHomeomorph-source-freeze.json',A/'verification.json',R/'REPORT.md',EV/'manifest-preparation.json',EV/'SPEC.md',prior/'verification.json',prior/'default-native-census.json'}:inputs[str(p.relative_to(ROOT))]=sha(p)
umbrella=F/'Poincare4D.lean';assert sha(umbrella)==P['umbrella_before_sha256'];(EV/'umbrella-before.lean').write_bytes(umbrella.read_bytes());assert all(s not in umbrella.read_text() for s in P['planned_umbrella_imports'])
for dest,t in staged:dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(t)
umbrella.write_text(umbrella.read_text()+'\n'.join(P['planned_umbrella_imports'])+'\n')
assert all(sha(ROOT/p)==h for p,h in old.items())
assert len(list((F/'Poincare4D').rglob('*.lean')))==732
save('research-input-hashes.json',inputs)
P.update(status='AUTHORIZED import-only promotion performed; fresh/default/native gates pending',canonical_writes_performed=True,remaining_authorizations=[])
save('manifest.json',P)
save('promotion.json',dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),authorization='Root explicitly authorized this exact14 source promotion after Torus final author/root-peer acceptance.',old_canonical_count=718,new_canonical_count=732,new_source_count=14,ek_source_count=11,horn_local_source_count=3,source_order=P['dependency_order'],sources=records,roots=P['root_modules'],import_rewrite_mapping=mapping,accepted_review_evidence=sorted(str(p.relative_to(ROOT)) for p in accepted),umbrella_added_imports=P['planned_umbrella_imports'],umbrella_sha256=sha(umbrella),proof_body_import_only=True,reference_compatibility_patches=[]))
print('PROMOTED import-only14,718->732, old sources/native artifacts unchanged',len(native),flush=True)
