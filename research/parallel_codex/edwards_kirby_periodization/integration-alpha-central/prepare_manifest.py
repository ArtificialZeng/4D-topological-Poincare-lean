"""Prepare exact authorized five-source import-only manifest; no canonical writes."""
from pathlib import Path
import hashlib,json,re,datetime
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];F=ROOT/'stable435/formal';PREV=W/'integration-ek-horn-preparation'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
assert not (EV/'manifest.json').exists()
mods=['AlphaRectangles','AlphaRectanglePhase','AlphaPlane','AlphaFour','CylinderCentralAgreement']
reviews=['alpha-rectangle-root-independent','alpha-phase-root-independent','alpha-plane-independent','alpha-four-independent','cylinder-central-independent']
expected=['29c198602dcd8b0b838f63b9a9b831c8d275739a519dc617342a01eca9021f65','53c88b45bcddaceed0db21478de43210677cea242a82a526ddcfc753101ba665','16e7f4cf6b1251bf05ea84c4f3db70eaa324506bb0a22e3c0da4f11305f055fa','4304c7464f512f942bb754b3da81322468bc0b2c6b778b675849bb2765bcc9b5','92ff8dfff594eb6a44afad8e1cb33f7c3e8cf1a69784dabbb2a64b1fd35a064e']
mp={m:'Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.'+m for m in mods+['CylinderQuotient','CylinderInteriorOpen','CylinderTorusHomeomorph']}
old={str(p.relative_to(ROOT)):sha(p) for p in sorted((F/'Poincare4D').rglob('*.lean'))};assert len(old)==732
assert json.loads((PREV/'verification.json').read_text())['pass'] and json.loads((PREV/'root-acceptance.json').read_text())['accepted']
assert len(json.loads((PREV/'default-native-census.json').read_text()))==17057
pat=r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$'
records=[]
for m,r,h in zip(mods,reviews,expected):
 src=W/(m+'.lean');assert sha(src)==h,m
 rv=W/r/'verification.json';v=json.loads(rv.read_text());assert v['pass'] and v['source_sha256']==h,(m,v)
 freeze=W/(m+'-source-freeze.json');fd=json.loads(freeze.read_text());assert (fd['sources'][m]['sha256'] if 'sources' in fd else fd['source_sha256'])==h,m
 dest=F/Path(*mp[m].split('.')).with_suffix('.lean');assert not dest.exists()
 s=src.read_text();t=re.sub(pat,lambda x:x[1]+mp.get(x[2],x[2])+x[3],s,flags=re.M)
 changes=[]
 assert len(s.splitlines(keepends=True))==len(t.splitlines(keepends=True))
 for i,(a,b) in enumerate(zip(s.splitlines(keepends=True),t.splitlines(keepends=True)),1):
  if a!=b:
   x=re.fullmatch(pat,a);assert x and b==x[1]+mp[x[2]]+x[3]
   changes.append(dict(line=i,before=a.rstrip(),after=b.rstrip()))
 imports=re.findall(r'^import ([\w.]+)$',s,re.M)
 records.append(dict(original_module=m,original_source=str(src.relative_to(ROOT)),source_sha256=h,proposed_module=mp[m],proposed_target=str(dest.relative_to(ROOT)),proposed_import_only_sha256=hashlib.sha256(t.encode()).hexdigest(),original_imports=imports,proposed_imports=[mp.get(x,x) for x in imports],only_import_lines_would_change=True,proposed_import_changes=changes,accepted_review=dict(path=str(rv.relative_to(ROOT)),sha256=sha(rv),**{'pass':True}),frozen_manifest=dict(path=str(freeze.relative_to(ROOT)),sha256=sha(freeze))))
save('old732-canonical-source-hashes.json',old)
save('manifest.json',dict(status='AUTHORIZED PREPARATION; canonical writes pending',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),old_canonical_count=732,new_source_count=5,expected_canonical_count=737,expected_old_compiled=17057,expected_added_compiled=117,dependency_order=mods,root_modules=[mp['AlphaFour'],mp['CylinderCentralAgreement']],mapping=mp,sources=records,prior_accepted_integration=dict(path=str(PREV.relative_to(ROOT)),verification_sha256=sha(PREV/'verification.json'),root_acceptance_sha256=sha(PREV/'root-acceptance.json'),prior_census_path=str((PREV/'default-native-census.json').relative_to(ROOT)),prior_census_sha256=sha(PREV/'default-native-census.json')),umbrella_before_sha256=sha(F/'Poincare4D.lean'),planned_umbrella_imports=['import '+mp[x] for x in ['AlphaFour','CylinderCentralAgreement']],canonical_writes_performed=False))
save('ERRATA.json',dict(central_manifest=dict(path=str((W/'CylinderCentralAgreement-source-freeze.json').relative_to(ROOT)),unchanged=True,issue='Top-level source/source_sha256/scope are stale Torus labels. Authoritative sources.CylinderCentralAgreement and final independent verification identify Central SHA92ff8dfff594eb6a44afad8e1cb33f7c3e8cf1a69784dabbb2a64b1fd35a064e. No original frozen record edited.'),prior_732_advisory_correction=dict(total_module_system_advisories=1402,new_source_advisories=24,old_source_advisories=1378,old_frozen_reports_and_root_acceptance_unchanged=True)))
print('Manifest prepared5; accepted5reviews; baseline732/17057; no canonical writes')
