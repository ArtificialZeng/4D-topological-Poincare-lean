"""Exact authorized generic two-source import-only promotion."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re,sys
sys.dont_write_bytecode=True
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
EV=Path(__file__).resolve().parent;INTENDED=ROOT/'research/parallel_codex/edwards_kirby_finite_gluing/integration-image-reparam'
PREV=ROOT/'research/parallel_codex/edwards_kirby_index_three_four_integration'
PEER=ROOT/'research/terminal_codex_wave_20261018/parametric_compactification/resume-009'
FORMAL=ROOT/'stable435/formal';NATIVE=FORMAL/'.lake/build/lib/lean';TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
PLAN=load(EV/'preview-manifest.json');NAMES=[r['original_module'] for r in PLAN['sources']]
MAP=load(EV/'mapping.json');ROOT_MODULES=PLAN['root_modules'];INTEGRATOR_PEER_REVIEWED=[]
SOURCES={r['original_module']:ROOT/r['source'] for r in PLAN['sources']};EXPECTED={r['original_module']:r['source_sha256'] for r in PLAN['sources']}
GATES={n:PEER/'verification.json' for n in NAMES}
PAT=re.compile(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$',re.M)
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def utc():return datetime.now(timezone.utc).isoformat()
def family(p):return sorted({p,*p.parent.glob(p.name+'.*'),*p.parent.glob(p.stem+'.ir*'),*p.parent.glob(p.stem+'.ilean')})
def source_inventory():return {str(p.relative_to(ROOT)):sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))}
def preflight_unchanged():assert all(sha(EV/p)==h for p,h in load(EV/'PREFLIGHT_FREEZE.json')['files'].items())
def peer_record(n):
 row=next(r for r in PLAN['sources'] if r['original_module']==n);v=load(PEER/'verification.json');a=load(PEER/'root-acceptance.json')
 assert sha(PEER/'verification.json')==row['peer_sha256']==a['verification_sha256']
 assert sha(PEER/'root-acceptance.json')==row['root_acceptance_sha256']
 assert v['pass'] and v['independent_mathematical_review'] and not v['reviewer_authored_targets']
 assert v['whole_sources_zero_diagnostics'] and v['hashes_unchanged'] and not v['target_fallbacks']
 assert a['status'].startswith('ROOT_ACCEPTED') and a['final_freeze_sha256']==sha(PEER/'FINAL_FREEZE.json')
 assert all(sha(PEER/p)==h['sha256'] for p,h in load(PEER/'FINAL_FREEZE.json')['artifacts'].items())
 assert sha(SOURCES[n])==EXPECTED[n]
 obj=ROOT/row['accepted_object'];assert sha(obj)==row['accepted_object_sha256']==v['fresh_source_objects'][n][str(obj)]
 return dict(path=str((PEER/'verification.json').relative_to(ROOT)),sha256=sha(PEER/'verification.json'),root_acceptance=str((PEER/'root-acceptance.json').relative_to(ROOT)),root_acceptance_sha256=sha(PEER/'root-acceptance.json'),source_sha256=EXPECTED[n],object_sha256=sha(obj),compiled_standalone=v['compiled_counts'][n],status='PASS')
def authorization():
 assert EV.resolve()==INTENDED.resolve();preflight_unchanged();a=load(EV/'ROOT_AUTHORIZATION.json')
 assert a['status']=='ROOT_AUTHORIZED_EXACT_TWO_SOURCE_IMPORT_ONLY_PROMOTION' and a['only_sources']==NAMES
 assert a['preflight_freeze_sha256']==sha(EV/'PREFLIGHT_FREEZE.json') and a['accepted_baseline_sources']==777 and a['accepted_baseline_owners']==18857
 assert a['exact_import_rewrites']==2 and a['umbrella_added_imports']==1 and not a['proof_text_changes_authorized']
 assert all(peer_record(n)['status']=='PASS' for n in NAMES)
 return a
def rewritten(n):
 assert sha(SOURCES[n])==EXPECTED[n];raw=SOURCES[n].read_text();text=PAT.sub(lambda m:m[1]+MAP.get(m[2],m[2])+m[3],raw);rev={v:k for k,v in MAP.items()}
 assert PAT.sub(lambda m:m[1]+rev.get(m[2],m[2])+m[3],text)==raw
 return text
def old_accepted():
 authorization();a=load(PREV/'root-acceptance.json');v=load(PREV/'integration-verification.json')
 assert a['accepted_canonical_sources']==777 and a['accepted_names_and_owners']==18857
 assert a['integration_verification_sha256']==sha(PREV/'integration-verification.json') and v['pass'] and v['all_required_gates_pass']
 assert a['final_promotion_freeze_sha256']==sha(PREV/'FINAL_PROMOTION_FREEZE.json')
 assert all(sha(PREV/p)==h for p,h in load(PREV/'FINAL_PROMOTION_FREEZE.json')['files'].items())
 old=load(EV/'old777-canonical-source-hashes.json');obj=load(EV/'old777-native-object-hashes.json');owners=load(EV/'old18857-name-owners.json')
 assert source_inventory()==old and len(old)==777 and len(obj)==2331 and len(owners)==18857
 assert owners==load(PREV/'default-native-census.json') and all(sha(p)==h for p,h in obj.items())
 assert all(sha(p)==h for p,h in load(EV/'baseline-config-and-umbrella-hashes.json').items())
 return old,obj,owners
def progress(milestone,**extra):
 p=EV/'progress.json';d=load(p) if p.exists() else {};d.update(dict(task='canonical_generic_image_source_import_only_promotion',integration_agent='supported_avoidance',milestone=milestone,updated_utc=utc(),original_poincare_formalization_complete=False,**extra));save('progress.json',d)
