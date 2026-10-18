"""Exact source/peer/root and accepted745 baseline gates for relative foundations."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,re
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
W=ROOT/'research/parallel_codex/edwards_kirby_periodization'
FORMAL=ROOT/'stable435/formal';NATIVE=FORMAL/'.lake/build/lib/lean'
PREV=W/'integration-alexander-compact';INTENDED=W/'integration-relative-foundations';EV=Path(__file__).resolve().parent
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
PREFIX='Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.'
NAMES=['HandleCollarStraightening','HandleCollarExample','NearbyRegularImmersion','RadialFixedExterior','OriginalCubeDeformation']
SOURCES={
 'HandleCollarStraightening':ROOT/'research/parallel_codex/edwards_kirby_relative_handle/HandleCollarStraightening.lean',
 'HandleCollarExample':ROOT/'research/parallel_codex/edwards_kirby_relative_handle/HandleCollarExample.lean',
 'NearbyRegularImmersion':ROOT/'research/terminal_codex_wave_20261018/parametric_compactification/NearbyRegularImmersion.lean',
 'RadialFixedExterior':W/'RadialFixedExterior.lean',
 'OriginalCubeDeformation':ROOT/'research/terminal_codex_wave_20261018/periodic_lift/OriginalCubeDeformation.lean'}
EXPECTED={
 'HandleCollarStraightening':'175cdde3343c96ceda39ed6d4c44b42f85cddd26c1ea0896b8c5f38f3afb9e6b',
 'HandleCollarExample':'920f0697c2e62b812aeb9023e1c6dcb47356e4969e2dc34a775c1d1e03e5540b',
 'NearbyRegularImmersion':'f0a40a157af562e8707b9a4566687336e5c13be932f241905c53ddd5113de19d',
 'RadialFixedExterior':'6b2f5a42328b307185dfaab4f7c7057a774fcbaf6049af1c0fcdea993d34a6bd',
 'OriginalCubeDeformation':'cbff4b11231fa3b3fa9a7c1086ce81c611ad1b192ae130faf83a4c26a85b5cc3'}
MAP={name:PREFIX+name for name in NAMES+['OriginalLocalExtensionAlexander']}
for name in ['NearbyRegularImmersion','CompactLocalHomeomorph']:MAP[name]='Poincare4D.Freedman.Smoothing.OpenImmersion.'+name
ROOT_MODULES=[MAP[n] for n in ['HandleCollarExample','NearbyRegularImmersion','RadialFixedExterior','OriginalCubeDeformation']]
HANDLE=ROOT/'research/parallel_codex/edwards_kirby_relative_handle'
NEARBY=ROOT/'research/parallel_codex/nearby_immersion_factorization'
GATES={'HandleCollarStraightening':HANDLE/'independent/verification.json','HandleCollarExample':HANDLE/'independent/verification.json','NearbyRegularImmersion':NEARBY/'factorization-independent/verification.json','RadialFixedExterior':W/'radial-fixed-independent/verification.json','OriginalCubeDeformation':W/'cube-deformation-independent/verification.json'}
ROOT_GATES={'HandleCollarStraightening':HANDLE/'root-acceptance.json','HandleCollarExample':HANDLE/'root-acceptance.json','NearbyRegularImmersion':NEARBY/'factorization-root-acceptance.json','RadialFixedExterior':W/'radial-fixed-root-acceptance.json','OriginalCubeDeformation':W/'cube-deformation-root-acceptance.json'}
PEER_HASHES={'HandleCollarStraightening':'6ad961e93d94900b5edede4351d6ccb16d3dc25017237cb08b497da7f23e98e6','HandleCollarExample':'6ad961e93d94900b5edede4351d6ccb16d3dc25017237cb08b497da7f23e98e6','NearbyRegularImmersion':'e252e43431c00d99ef3b115d03debeb7116e062aaaf99ab673af685c451e29c9','RadialFixedExterior':'72eafe9a11efb9b6c4a3b7ab8d231debedcb13c194677b36be2493ad82585222','OriginalCubeDeformation':'e7f191ed9fd7077d890a025ea7f1d1e7c0f111eccd8451129304a2f3e619cc5b'}
PAT=re.compile(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$',re.M)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(name,value):(EV/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
def utc():return datetime.now(timezone.utc).isoformat()
def source_inventory():return {str(p.relative_to(ROOT)):sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))}
def family(p):return sorted({p,*p.parent.glob(p.name+'.*'),*p.parent.glob(p.stem+'.ir*'),*p.parent.glob(p.stem+'.ilean')})
def old_accepted():
 r=load(PREV/'root-acceptance.json')
 assert r['status']=='ROOT_ACCEPTED' and r['canonical_modules']==745 and r['compiled_name_owners']==17449
 assert sha(PREV/'verification.json')==r['verification_sha256']=='a4e498437ea71f75a91ff2f6dd22fc0081257c68314619e6ef481a80bcd11b55'
 assert sha(PREV/'promotion.json')==r['promotion_sha256']
 assert load(PREV/'verification.json')['pass']
 frozen=load(PREV/'FINAL_PROMOTION_FREEZE.json')
 assert all(sha(PREV/p)==h for p,h in frozen['files'].items())
 sources=load(PREV/'old742-canonical-source-hashes.json')
 for row in load(PREV/'promotion.json')['sources']:
  assert row['destination'] not in sources;sources[row['destination']]=row['rewritten_sha256']
 assert len(sources)==745 and source_inventory()==sources
 objects=load(PREV/'old742-native-object-hashes.json')
 objects.update({p:h for p,h in load(PREV/'default-native-new-object-hashes.json').items() if Path(p).is_relative_to(NATIVE/'Poincare4D')})
 current={}
 for p in sources:
  obj=NATIVE/Path(p).relative_to('stable435/formal').with_suffix('.olean');assert obj.is_file()
  for artifact in family(obj):
   if artifact.is_file():current[str(artifact.resolve())]=sha(artifact)
 assert current==objects,'Accepted745 native artifact families changed'
 census=load(PREV/'default-native-census.json');assert len(census)==17449
 return sources,objects,census

def peer_record(name):
 p=GATES[name];assert sha(p)==PEER_HASHES[name],(name,'exact peer hash')
 v=load(p);assert v['pass'] and v['hashes_unchanged'] and v['actual_loader_all_fresh_modules_verified']
 assert v['all_author_target_fallback_excluded'] and v['independent_mathematical_review']
 assert not v.get('author_verification',False) and not v.get('reviewer_authored_targets',[])
 item=v['sources'][name] if 'sources' in v else dict(source=v['source'],sha256=v['source_sha256'])
 assert item['sha256']==EXPECTED[name]==sha(SOURCES[name]) and (ROOT/item['source']).resolve()==SOURCES[name].resolve()
 assert v['whole_sources_zero_diagnostics'] and v.get('source_warning_counts',{}).get(name,0)==0
 assert set(v['axioms'])<={'propext','Classical.choice','Quot.sound'}
 rp=ROOT_GATES[name];r=load(rp)
 assert r['status']=='ROOT_ACCEPTED' and r['independent_verification_sha256']==sha(p)
 assert (ROOT/r['independent_verification']).resolve()==p.resolve()
 ri=r['source_hashes'][name] if 'source_hashes' in r else dict(source=r['source'],sha256=r['source_sha256'])
 assert ri==item
 return dict(status='PASS',path=str(p.relative_to(ROOT)),sha256=sha(p),source_sha256=EXPECTED[name],root_acceptance=dict(path=str(rp.relative_to(ROOT)),sha256=sha(rp)),independent_target_mathematical_review=True,scope=v['scope'],compiled_standalone=v['compiled_counts'][name])

def rewritten(name):
 assert sha(SOURCES[name])==EXPECTED[name];source=SOURCES[name].read_text()
 result=PAT.sub(lambda m:m[1]+MAP.get(m[2],m[2])+m[3],source);changes=[]
 assert len(source.splitlines(keepends=True))==len(result.splitlines(keepends=True))
 for i,(a,b) in enumerate(zip(source.splitlines(keepends=True),result.splitlines(keepends=True)),1):
  if a!=b:
   m=PAT.fullmatch(a);assert m and b==m[1]+MAP[m[2]]+m[3]
   changes.append(dict(line=i,before=a.rstrip('\n'),after=b.rstrip('\n')))
 imports=re.findall(r'^import ([\w.]+)$',result,re.M);assert not set(MAP).intersection(imports)
 return result,changes,imports

def progress(milestone,**extra):
 p=EV/'progress.json';d=load(p) if p.exists() else {}
 d.update(dict(task='import_only_relative_foundations_promotion',integration_agent='proper_joint_review',milestone=milestone,updated_utc=utc(),original_poincare_formalization_complete=False,**extra))
 p.write_text(json.dumps(d,indent=2)+'\n')
