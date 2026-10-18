from pathlib import Path
from datetime import datetime, timezone
import hashlib,json
HERE=Path(__file__).resolve().parent; ROOT=HERE.parents[3]
AUTHOR=HERE.parent.parent/'casson_whitehead_geometry/resume-007'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
def save(n,v):(HERE/n).write_text(json.dumps(v,indent=2)+'\n')
av=load(AUTHOR/'verification.json'); sources=load(AUTHOR/'source-sha256.json')
assert av['pass'] and av['all_own_compiled_declarations']==88
comparisons=[]; fixed={}
for name,expected in load(AUTHOR/'artifact-sha256.json').items():
 p=AUTHOR/name; actual=sha(p); mutable=name=='events.jsonl'
 comparisons.append(dict(artifact=rel(p),frozen_sha256=expected,actual_sha256=actual,matches=actual==expected,mutable_event_stream_excluded=mutable))
 if not mutable:
  assert actual==expected,('Changed fixed author artifact',name)
  fixed[rel(p)]=expected
for n in ['artifact-sha256.json']:
 p=AUTHOR/n
 if p.is_file():fixed[rel(p)]=sha(p)
for name,expected in sources.items():assert sha(AUTHOR/name)==expected==av['source_sha256'][name]
save('author-artifact-comparison.json',comparisons);save('author-before.json',fixed)
mutable_names=['RESUME.md','STEERING.md','process.json','previous-process.json','events.jsonl','stderr.log','exit.json','FINAL.txt']
save('author-mutable-observation.json',dict(scope='Explicit author FREEZE_SCOPE excludes these orchestrator-controlled files; not fixed acceptance artifacts',files={rel(AUTHOR/n):sha(AUTHOR/n) for n in mutable_names if (AUTHOR/n).is_file()}))
p8=HERE.parent/'resume-009'; p3=HERE.parent/'resume-005'; p4=ROOT/'research/parallel_codex/casson_clasp_intersection_independent'
accepted={**load(p8/'SOURCE_FREEZE.json')['accepted_peer_artifacts']}
for p in [p8/'FINAL_REVIEW_FREEZE.json',p8/'root-acceptance.json']:
 accepted[rel(p)]=sha(p)
for name,expected in load(p8/'FINAL_REVIEW_FREEZE.json')['artifacts'].items():
 assert sha(ROOT/name)==expected; accepted[name]=expected
r8=load(p8/'root-acceptance.json')
assert r8['status']=='ROOT_ACCEPTED_CASSON006_REVERSE_DISK_AND_ACTUAL_LOCAL_HOMOLOGY'
assert sha(p8/'verification.json')==r8['verification_sha256']=='a820626c3beee309cd8382ffe71980c5f8167afafb5d20784f086a927dbdc906'
for name,expected in accepted.items():assert sha(ROOT/name)==expected
historical=load(p8/'previous-after.json')
mutable_path=rel(HERE.parent/'process.json')
if mutable_path in historical:
 save('prior-mutable-bookkeeping.json',dict(path=mutable_path,historical_sha256=historical[mutable_path],current_sha256=sha(ROOT/mutable_path),scope='Root-owned current CLI process metadata, not frozen source or mathematical evidence',excluded_from_preservation_scope=True))
 historical.pop(mutable_path)
previous={**historical,**load(p8/'FINAL_REVIEW_FREEZE.json')['artifacts'],rel(p8/'FINAL_REVIEW_FREEZE.json'):sha(p8/'FINAL_REVIEW_FREEZE.json'),rel(p8/'root-acceptance.json'):sha(p8/'root-acceptance.json')}
assert all(sha(ROOT/name)==expected for name,expected in previous.items());save('previous-before.json',previous)
base=ROOT/'research/parallel_codex/casson_clasp_intersection_independent/verify.py'
freeze=dict(status='FROZEN_FINAL_TARGETS_AND_FOUR_ACCEPTED_PRIORS',sources={Path(name).stem:dict(source=rel(AUTHOR/name),sha256=expected) for name,expected in sources.items()},author_frozen_artifacts=fixed,accepted_peer_artifacts=accepted,accepted003_verification_sha256=sha(p3/'verification.json'),accepted004_verification_sha256=sha(p4/'verification.json'),accepted005_verification_sha256=sha(HERE.parent/'resume-008/verification.json'),accepted006_verification_sha256=sha(p8/'verification.json'),gate_framework=rel(base),gate_framework_sha256=sha(base),mechanical_prior_gate=rel(p8/'verify.py'),mechanical_prior_gate_sha256=sha(p8/'verify.py'),semantic_and_primary_inputs=[rel(AUTHOR.parent/'resume-004/ClaspZeroFraming.lean'),rel(ROOT/'stable435/differential-geometry/DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeVanishing.lean')],reviewer_authored_targets=[],mutable_author_event_stream_excluded=True,author_mutable_process_and_steering_files_excluded=True,recorded_utc=datetime.now(timezone.utc).isoformat())
save('SOURCE_FREEZE.json',freeze)
save('progress.json',dict(status='reading_sources',complete=False,model='gpt-6.1-sol',model_reasoning_effort='max',milestone='Read full frozen HANDOFF/SPEC/verification/manifests, original ZeroFraming definition and all four whole sources. Independently inspected both genuine comparisons and native equal-pair/exactness/homeomorphism APIs; no source defect found. Accepted006 receipt validated; preparing fresh gate.',reviewer_authored_targets=[],original_poincare_theorem_complete=False,updated=datetime.now(timezone.utc).isoformat()))
print('Initial freeze:',len(fixed),'fixed author artifacts;',len(accepted),'accepted peer files;',len(previous),'previous worker files;',len([r for r in comparisons if not r['matches']]),'manifest mismatches (mutable event stream recorded separately)')
