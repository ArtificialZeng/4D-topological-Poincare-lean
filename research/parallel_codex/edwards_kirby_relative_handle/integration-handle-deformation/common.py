"""Import-only nine-source handle integration; accepted750/17623 preserved."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,re
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
EV=Path(__file__).resolve().parent
HANDLE=ROOT/'research/parallel_codex/edwards_kirby_relative_handle'
W=ROOT/'research/parallel_codex/edwards_kirby_periodization'
FORMAL=ROOT/'stable435/formal';NATIVE=FORMAL/'.lake/build/lib/lean'
PREV=W/'integration-relative-foundations';INTENDED=HANDLE/'integration-handle-deformation'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
INPUTS=json.loads((EV/'source-inputs.json').read_text())
NAMES=INPUTS['names'];MAP=INPUTS['mapping'];ROOT_MODULES=INPUTS['root_modules'];INTEGRATOR_PEER_REVIEWED=NAMES[:-1]
assert len(NAMES)==9
SOURCES={n:ROOT/INPUTS['sources'][n]['source'] for n in NAMES}
EXPECTED={n:INPUTS['sources'][n]['sha256'] for n in NAMES}
GATES={n:ROOT/INPUTS['sources'][n]['peer'] for n in NAMES}
ROOT_GATES={n:ROOT/INPUTS['sources'][n]['root_acceptance'] for n in NAMES}
PEER_HASHES={n:INPUTS['sources'][n]['peer_sha256'] for n in NAMES}
PAT=re.compile(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$',re.M)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(name,value):(EV/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
def utc():return datetime.now(timezone.utc).isoformat()
def source_inventory():return {str(p.relative_to(ROOT)):sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))}
def family(p):return sorted({p,*p.parent.glob(p.name+'.*'),*p.parent.glob(p.stem+'.ir*'),*p.parent.glob(p.stem+'.ilean')})
def old_accepted():
 r=load(PREV/'root-acceptance.json')
 assert r['status']=='ROOT_ACCEPTED' and r['canonical_modules']==750 and r['compiled_name_owners']==17623
 assert sha(PREV/'verification.json')==r['verification_sha256']=='b67bcf8a24172317c759fef567aeea61815b8b5bd35e828763b8add9fb34f300'
 assert sha(PREV/'promotion.json')==r['promotion_sha256']=='2c581b6cb627dfe79cd10afa8fc7ed0a69d5ca1b37b499d47d0e6aea24cb3899'
 assert load(PREV/'verification.json')['pass']
 assert all(sha(PREV/p)==h for p,h in load(PREV/'FINAL_PROMOTION_FREEZE.json')['files'].items())
 sources=load(PREV/'old745-canonical-source-hashes.json')
 for row in load(PREV/'promotion.json')['sources']:
  assert row['destination'] not in sources;sources[row['destination']]=row['rewritten_sha256']
 assert len(sources)==750 and source_inventory()==sources
 objects=load(PREV/'old745-native-object-hashes.json')
 objects.update({p:h for p,h in load(PREV/'default-native-new-object-hashes.json').items() if Path(p).is_relative_to(NATIVE/'Poincare4D')})
 current={}
 for p in sources:
  obj=NATIVE/Path(p).relative_to('stable435/formal').with_suffix('.olean');assert obj.is_file()
  for a in family(obj):
   if a.is_file():current[str(a.resolve())]=sha(a)
 assert current==objects,'Accepted750 native artifact families changed'
 census=load(PREV/'default-native-census.json');assert len(census)==17623
 return sources,objects,census

def peer_record(name):
 p=GATES[name];assert PEER_HASHES[name] is not None and sha(p)==PEER_HASHES[name],(name,'Pending or changed exact peer receipt')
 v=load(p);assert v['pass'] and v['hashes_unchanged'] and v['actual_loader_all_fresh_modules_verified']
 assert v.get('all_author_target_fallback_excluded',v.get('all_fresh_old_object_fallback_excluded',False))
 assert v.get('independent_mathematical_review',False) and not v.get('author_verification',False) and not v.get('reviewer_authored_targets',[])
 item=v['sources'][name]
 assert item['sha256']==EXPECTED[name]==sha(SOURCES[name]) and (ROOT/item['source']).resolve()==SOURCES[name].resolve()
 assert v['whole_sources_zero_diagnostics'] and v.get('source_warning_counts',{}).get(name,0)==0
 assert set(v['axioms'])<={'propext','Classical.choice','Quot.sound'}
 rp=ROOT_GATES[name];r=load(rp);assert r['status'].startswith('ROOT_ACCEPTED')
 linked_hash=r.get('independent_verification_sha256',r.get('peer_sha256',r.get('verification_sha256')))
 linked_path=r.get('independent_verification',r.get('peer_verification',r.get('verification')))
 assert linked_hash==sha(p) and (ROOT/linked_path).resolve()==p.resolve(),(name,'Root acceptance does not bind exact peer')
 ri=r.get('sources',r.get('source_hashes',{}))[name]
 assert ri['sha256']==item['sha256'] and ri['source']==item['source']
 return dict(status='PASS',path=str(p.relative_to(ROOT)),sha256=sha(p),source_sha256=EXPECTED[name],root_acceptance=dict(path=str(rp.relative_to(ROOT)),sha256=sha(rp)),independent_target_mathematical_review=True,scope=v['scope'],compiled_standalone=v['compiled_counts'][name])

def rewritten(name):
 assert sha(SOURCES[name])==EXPECTED[name];source=SOURCES[name].read_text()
 result=PAT.sub(lambda m:m[1]+MAP.get(m[2],m[2])+m[3],source);changes=[]
 reverse={v:k for k,v in MAP.items()}
 assert PAT.sub(lambda m:m[1]+reverse.get(m[2],m[2])+m[3],result)==source
 assert len(source.splitlines(keepends=True))==len(result.splitlines(keepends=True))
 for i,(a,b) in enumerate(zip(source.splitlines(keepends=True),result.splitlines(keepends=True)),1):
  if a!=b:
   m=PAT.fullmatch(a);assert m and b==m[1]+MAP[m[2]]+m[3]
   changes.append(dict(line=i,before=a.rstrip('\n'),after=b.rstrip('\n')))
 imports=re.findall(r'^import ([\w.]+)$',result,re.M);assert not set(MAP).intersection(imports)
 return result,changes,imports

def authorization():
 a=load(EV/'ROOT_AUTHORIZATION.json')
 assert a['status']=='ROOT_AUTHORIZED_CANONICAL_IMPORT_ONLY9' and a['after_final_peer_pass']
 assert a['source_inputs_sha256']==sha(EV/'source-inputs.json')
 assert all(peer_record(n)['status']=='PASS' for n in NAMES)
 return a

def progress(milestone,**extra):
 p=EV/'progress.json';d=load(p) if p.exists() else {}
 d.update(dict(task='import_only_original_relative_handle_promotion',integration_agent='supported_avoidance',milestone=milestone,updated_utc=utc(),original_poincare_formalization_complete=False,**extra));p.write_text(json.dumps(d,indent=2)+'\n')
