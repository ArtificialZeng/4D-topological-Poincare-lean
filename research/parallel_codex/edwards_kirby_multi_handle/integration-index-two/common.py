"""Authorized import-only index-two promotion; frozen preflight stays read-only."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
EV=Path(__file__).resolve().parent
PREV=ROOT/'research/parallel_codex/edwards_kirby_relative_handle/integration-handle-deformation'
INTENDED=ROOT/'research/parallel_codex/edwards_kirby_multi_handle/integration-index-two'
FORMAL=ROOT/'stable435/formal';NATIVE=FORMAL/'.lake/build/lib/lean'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
INPUTS=json.loads((EV/'source-inputs.json').read_text());NAMES=INPUTS['names'];MAP=INPUTS['mapping']
ROOT_MODULES=INPUTS['root_modules'];INTEGRATOR_PEER_REVIEWED=[]
SOURCES={n:ROOT/INPUTS['sources'][n]['source'] for n in NAMES}
EXPECTED={n:INPUTS['sources'][n]['sha256'] for n in NAMES}
GATES={n:ROOT/INPUTS['sources'][n]['peer'] for n in NAMES}
ROOT_GATES={n:ROOT/INPUTS['sources'][n]['root_acceptance'] for n in NAMES}
PEER_HASHES={n:INPUTS['sources'][n]['peer_sha256'] for n in NAMES}
PAT=re.compile(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$',re.M)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def utc():return datetime.now(timezone.utc).isoformat()
def family(p):return sorted({p,*p.parent.glob(p.name+'.*'),*p.parent.glob(p.stem+'.ir*'),*p.parent.glob(p.stem+'.ilean')})
def source_inventory():return {str(p.relative_to(ROOT)):sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))}
def preflight_unchanged():
 assert all(sha(EV/p)==h for p,h in load(EV/'PREFLIGHT_FREEZE.json')['files'].items())
def old_accepted():
 preflight_unchanged();r=load(PREV/'root-acceptance.json');v=load(PREV/'verification.json')
 assert r['status'].startswith('ROOT_ACCEPTED') and r['canonical_modules']==759 and r['canonical_compiled_declarations']==17975
 assert r['verification_sha256']==sha(PREV/'verification.json') and r['final_freeze_sha256']==sha(PREV/'FINAL_PROMOTION_FREEZE.json')
 assert v['pass'] and v['all_required_gates_pass']
 assert all(sha(PREV/p)==h for p,h in load(PREV/'FINAL_PROMOTION_FREEZE.json')['files'].items())
 old=load(EV/'old759-canonical-source-hashes.json');objects=load(EV/'old759-native-object-hashes.json');owners=load(EV/'old17975-name-owners.json')
 assert len(old)==759 and len(objects)==2277 and len(owners)==17975
 assert source_inventory()==old and owners==load(PREV/'default-native-census.json')
 assert all(sha(p)==h for p,h in objects.items())
 return old,objects,owners
def peer_record(n):
 p=GATES[n];v=load(p);r=load(ROOT_GATES[n]);assert sha(p)==PEER_HASHES[n]
 assert v['pass'] and v['hashes_unchanged'] and v['whole_sources_zero_diagnostics']
 assert v['actual_loader_all_fresh_modules_verified'] and v['all_fresh_old_object_fallback_excluded']
 assert v['independent_mathematical_review'] and not v['author_verification'] and not v['reviewer_authored_targets']
 assert set(v['axioms'])<={'propext','Classical.choice','Quot.sound'}
 assert r['status'].startswith('ROOT_ACCEPTED') and r['verification_sha256']==sha(p)
 assert (ROOT/r['verification']).resolve()==p.resolve()
 if 'sources' in v:entry=v['sources'][n]
 else:
  q=p.parent/'SOURCE_FREEZE.json'
  if not q.exists():q=p.parent.parent/'SOURCE_FREEZE.json'
  assert sha(q)==v['source_freeze_sha256'];entry=load(q)['sources'][n]
 assert entry['source']==str(SOURCES[n].relative_to(ROOT)) and entry['sha256']==EXPECTED[n]==sha(SOURCES[n])
 if 'sources' in r:
  assert r['sources'][n]['source']==entry['source'] and r['sources'][n]['sha256']==entry['sha256']
 frozen=p.parent/'FINAL_REVIEW_FREEZE.json'
 assert sha(frozen)==r.get('final_freeze_sha256',r.get('freeze_sha256'))
 inventory=load(frozen)
 for q,h in inventory.get('files',inventory.get('artifacts',{})).items():
  f=Path(q) if Path(q).is_absolute() else (ROOT/q if q.startswith('research/') else p.parent/q)
  assert sha(f)==(h['sha256'] if isinstance(h,dict) else h),(n,q,'Changed independent artifact')
 return dict(status='PASS',path=str(p.relative_to(ROOT)),sha256=sha(p),source_sha256=EXPECTED[n],
             root_acceptance=dict(path=str(ROOT_GATES[n].relative_to(ROOT)),sha256=sha(ROOT_GATES[n])),
             independent_target_mathematical_review=True,scope=v['scope'],compiled_standalone=v['compiled_counts'][n])
def rewritten(n):
 assert sha(SOURCES[n])==EXPECTED[n];raw=SOURCES[n].read_text()
 text=PAT.sub(lambda m:m[1]+MAP.get(m[2],m[2])+m[3],raw);rev={v:k for k,v in MAP.items()}
 assert PAT.sub(lambda m:m[1]+rev.get(m[2],m[2])+m[3],text)==raw
 assert len(raw.splitlines(keepends=True))==len(text.splitlines(keepends=True))
 changes=[]
 for i,(a,b) in enumerate(zip(raw.splitlines(keepends=True),text.splitlines(keepends=True)),1):
  if a!=b:
   m=PAT.fullmatch(a);assert m and b==m[1]+MAP[m[2]]+m[3]
   changes.append(dict(line=i,before=a.rstrip('\n'),after=b.rstrip('\n')))
 return text,changes,re.findall(r'^import ([\w.]+)$',text,re.M)
def authorization():
 preflight_unchanged();a=load(EV/'ROOT_AUTHORIZATION.json');b=load(EV/'AUTHORIZATION_BINDING.json')
 assert a['status']=='ROOT_AUTHORIZED_AFTER_PEER_ACCEPTANCE' and a['writer']=='supported_avoidance'
 assert a['source_scope']==NAMES and a['source_count']==9 and a['baseline_modules']==759 and a['baseline_compiled_declarations']==17975
 assert b['root_authorization_sha256']==sha(EV/'ROOT_AUTHORIZATION.json') and b['source_inputs_sha256']==sha(EV/'source-inputs.json')
 assert b['frozen_preflight_sha256']==sha(EV/'PREFLIGHT_FREEZE.json') and b['frozen_preflight_manifest_sha256']==sha(EV/'preview-manifest.json')
 assert sha(ROOT/a['accepted_final_five_receipt'])==a['accepted_final_five_receipt_sha256']
 closed=ROOT/'research/parallel_codex/edwards_kirby_finite_gluing/closed-extension-independent/verification.json'
 assert b['closed_extension_independent_completed_before_promotion'] and b['closed_extension_independent_verification_sha256']==sha(closed) and load(closed)['pass']
 assert all(peer_record(n)['status']=='PASS' for n in NAMES)
 return a
def progress(milestone,**extra):
 p=EV/'progress.json';d=load(p) if p.exists() else {}
 d.update(dict(task='canonical_index_two_import_only_promotion',integration_agent='supported_avoidance',milestone=milestone,
               updated_utc=utc(),original_poincare_formalization_complete=False,**extra));save('progress.json',d)
