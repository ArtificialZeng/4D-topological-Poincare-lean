"""Authorized exact index3+4 promotion; all preflight artifacts stay frozen."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re,sys
sys.dont_write_bytecode=True
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
EV=Path(__file__).resolve().parent
INTENDED=ROOT/'research/parallel_codex/edwards_kirby_index_three_four_integration'
PREV=ROOT/'research/parallel_codex/edwards_kirby_multi_handle/integration-index-two'
FORMAL=ROOT/'stable435/formal';NATIVE=FORMAL/'.lake/build/lib/lean'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
PLAN=load(EV/'preview-manifest.json');NAMES=[r['original_module'] for r in PLAN['sources']]
MAP=load(EV/'mapping.json');ROOT_MODULES=PLAN['root_modules']
INTEGRATOR_PEER_REVIEWED=NAMES[:-1]
SOURCES={r['original_module']:ROOT/r['source'] for r in PLAN['sources']}
EXPECTED={r['original_module']:r['source_sha256'] for r in PLAN['sources']}
GATES={r['original_module']:ROOT/r['peer'] for r in PLAN['sources']}
ROOT_GATES={r['original_module']:ROOT/r['root_acceptance'] for r in PLAN['sources']}
PAT=re.compile(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$',re.M)
ALLOWED_OVERLAP='MultiCoordinateBlock.carrier.eq_1'
OLD_OVERLAP_OWNER=MAP['MultiCoordinateSupportedFamily']
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def utc():return datetime.now(timezone.utc).isoformat()
def family(p):return sorted({p,*p.parent.glob(p.name+'.*'),*p.parent.glob(p.stem+'.ir*'),*p.parent.glob(p.stem+'.ilean')})
def source_inventory():return {str(p.relative_to(ROOT)):sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))}
def preflight_unchanged():
 assert all(sha(EV/p)==h for p,h in load(EV/'PREFLIGHT_FREEZE.json')['files'].items())
def peer_record(n):
 r=next(r for r in PLAN['sources'] if r['original_module']==n);p=GATES[n];v=load(p);a=load(ROOT_GATES[n])
 assert sha(p)==r['peer_sha256'] and sha(ROOT_GATES[n])==r['root_acceptance_sha256']
 assert v['pass'] and v['independent_mathematical_review'] and not v['author_verification'] and not v['reviewer_authored_targets']
 assert a['status'].startswith('ROOT_ACCEPTED') and a['verification_sha256']==sha(p)
 assert sha(SOURCES[n])==EXPECTED[n]
 frozen=p.parent/'FINAL_REVIEW_FREEZE.json';assert a['final_freeze_sha256']==sha(frozen)
 inv=load(frozen)
 for q,h in inv.get('files',inv.get('artifacts',{})).items():
  f=Path(q) if Path(q).is_absolute() else (ROOT/q if q.startswith('research/') else p.parent/q)
  assert sha(f)==(h['sha256'] if isinstance(h,dict) else h)
 return dict(path=str(p.relative_to(ROOT)),sha256=sha(p),root_acceptance=str(ROOT_GATES[n].relative_to(ROOT)),root_acceptance_sha256=sha(ROOT_GATES[n]),source_sha256=EXPECTED[n],compiled_standalone=v['compiled_counts'][n],status='PASS')
def authorization():
 assert EV.resolve()==INTENDED.resolve();preflight_unchanged()
 a=load(EV/'ROOT_AUTHORIZATION.json')
 assert a['authorization']=='ROOT_AUTHORIZE_EXACT_IMPORT_ONLY_PROMOTION' and a['sole_writer']=='/root/supported_avoidance'
 assert a['preflight_sha256']==sha(EV/'PREFLIGHT_FREEZE.json') and a['sources']==9 and a['import_rewrites']==15 and a['umbrella_roots']==2
 assert a['baseline_sources']==768 and a['baseline_owners']==18432 and a['allowed_existing_generated_overlap']==ALLOWED_OVERLAP
 assert load(EV/'equation-overlap-check/verification.json')['full_type_value_levels_axioms_exactly_equal']
 assert all(peer_record(n)['status']=='PASS' for n in NAMES)
 return a
def rewritten(n):
 raw=SOURCES[n].read_text();assert sha(SOURCES[n])==EXPECTED[n]
 text=PAT.sub(lambda m:m[1]+MAP.get(m[2],m[2])+m[3],raw);rev={v:k for k,v in MAP.items()}
 assert PAT.sub(lambda m:m[1]+rev.get(m[2],m[2])+m[3],text)==raw
 return text
def old_accepted():
 authorization();a=load(PREV/'root-acceptance.json');v=load(PREV/'integration-verification.json')
 assert a['verification_sha256']==sha(PREV/'integration-verification.json') and v['pass']
 assert a['canonical_modules']==768 and a['canonical_compiled_declarations']==18432
 assert a['final_freeze_sha256']==sha(PREV/'FINAL_PROMOTION_FREEZE.json')
 assert all(sha(PREV/p)==h for p,h in load(PREV/'FINAL_PROMOTION_FREEZE.json')['files'].items())
 old=load(EV/'old768-canonical-source-hashes.json');obj=load(EV/'old768-native-object-hashes.json');owners=load(EV/'old18432-name-owners.json')
 assert len(old)==768 and len(obj)==2304 and len(owners)==18432 and owners==load(PREV/'default-native-census.json')
 assert source_inventory()==old and all(sha(p)==h for p,h in obj.items())
 assert all(sha(p)==h for p,h in load(EV/'baseline-config-and-umbrella-hashes.json').items())
 return old,obj,owners
def progress(milestone,**extra):
 p=EV/'progress.json';d=load(p) if p.exists() else {}
 d.update(dict(task='canonical_index_three_four_import_only_promotion',integration_agent='supported_avoidance',milestone=milestone,updated_utc=utc(),original_poincare_formalization_complete=False,**extra));save('progress.json',d)
