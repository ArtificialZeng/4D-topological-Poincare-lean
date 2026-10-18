"""Root-authorized import-only five-source promotion, baseline732 unchanged."""
from pathlib import Path
import hashlib,json,re,datetime
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];F=ROOT/'stable435/formal';PREV=W/'integration-ek-horn-preparation'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
assert not (EV/'promotion.json').exists()
P=json.loads((EV/'manifest.json').read_text());assert P['old_canonical_count']==732 and len(P['sources'])==5
(EV/'manifest-preparation.json').write_bytes((EV/'manifest.json').read_bytes())
old=json.loads((EV/'old732-canonical-source-hashes.json').read_text());assert len(old)==732
assert all(sha(ROOT/p)==h for p,h in old.items()) and len(list((F/'Poincare4D').rglob('*.lean')))==732
assert json.loads((PREV/'verification.json').read_text())['pass'] and json.loads((PREV/'root-acceptance.json').read_text())['accepted']
acceptedobj={**json.loads((PREV/'old-native-object-hashes.json').read_text()),**json.loads((PREV/'default-native-new-object-hashes.json').read_text())}
N=F/'.lake/build/lib/lean';native={}
def family(p):return sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
for s in old:
 m=str(Path(s).relative_to('stable435/formal').with_suffix('')).replace('/','.')
 p=N/Path(*m.split('.')).with_suffix('.olean');assert p.is_file(),m
 for a in family(p):
  assert str(a.resolve()) in acceptedobj and acceptedobj[str(a.resolve())]==sha(a),(m,a,'not accepted baseline artifact')
  native[str(a.resolve())]=sha(a)
save('old732-native-object-hashes.json',native)
inputs={};records=[];staged=[];mp=P['mapping'];pat=r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$'
for d in P['sources']:
 m=d['original_module'];src=ROOT/d['original_source'];assert sha(src)==d['source_sha256']
 for item in [d['accepted_review'],d['frozen_manifest']]:
  p=ROOT/item['path'];assert sha(p)==item['sha256'];inputs[str(p.relative_to(ROOT))]=sha(p)
 assert json.loads((ROOT/d['accepted_review']['path']).read_text())['pass']
 s=src.read_text();t=re.sub(pat,lambda x:x[1]+mp.get(x[2],x[2])+x[3],s,flags=re.M)
 assert hashlib.sha256(t.encode()).hexdigest()==d['proposed_import_only_sha256']
 for a,b in zip(s.splitlines(keepends=True),t.splitlines(keepends=True)):
  if a!=b:
   h=re.fullmatch(pat,a);assert h and b==h[1]+mp[h[2]]+h[3]
 dest=ROOT/d['proposed_target'];assert not dest.exists();staged.append((dest,t))
 records.append(dict(original_module=m,source=str(src.relative_to(ROOT)),source_sha256=sha(src),module=mp[m],promoted=str(dest.relative_to(ROOT)),promoted_sha256=hashlib.sha256(t.encode()).hexdigest(),imports_before=d['original_imports'],imports_after=d['proposed_imports'],proof_body_import_only=True,accepted_review=d['accepted_review']))
 inputs[str(src.relative_to(ROOT))]=sha(src)
for p in [PREV/'verification.json',PREV/'root-acceptance.json',PREV/'default-native-census.json',EV/'manifest-preparation.json',EV/'SPEC.md',EV/'ERRATA.json']:
 inputs[str(p.relative_to(ROOT))]=sha(p)
u=F/'Poincare4D.lean';assert sha(u)==P['umbrella_before_sha256'];assert all(x not in u.read_text() for x in P['planned_umbrella_imports']);(EV/'umbrella-before.lean').write_bytes(u.read_bytes())
for d,s in staged:d.parent.mkdir(parents=True,exist_ok=True);d.write_text(s)
u.write_text(u.read_text()+'\n'.join(P['planned_umbrella_imports'])+'\n')
assert all(sha(ROOT/p)==h for p,h in old.items()) and len(list((F/'Poincare4D').rglob('*.lean')))==737
save('research-input-hashes.json',inputs)
P.update(status='AUTHORIZED import-only promotion performed;fresh/default/native gates pending',canonical_writes_performed=True);save('manifest.json',P)
save('promotion.json',dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),authorization='Root explicit sole-writer authorization after AlphaFour and Central independent FINAL PASS',old_canonical_count=732,new_canonical_count=737,new_source_count=5,source_order=P['dependency_order'],sources=records,roots=P['root_modules'],import_rewrite_mapping=mp,accepted_review_evidence=[d['accepted_review']['path'] for d in P['sources']],umbrella_added_imports=P['planned_umbrella_imports'],umbrella_sha256=sha(u),proof_body_import_only=True,reference_compatibility_patches=[]))
print('PROMOTED import-only5 732->737; accepted oldartifact count',len(native),flush=True)
