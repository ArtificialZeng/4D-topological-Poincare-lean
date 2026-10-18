from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
H=Path(__file__).resolve().parent;R=H.parents[3];A=R/'research/parallel_codex/edwards_kirby_finite_composition';P=H.parent/'resume-010'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(R))
def save(n,v):(H/n).write_text(json.dumps(v,indent=2)+'\n')
f=load(A/'FINAL_FREEZE.json');assert f['status']=='AUTHOR_FINAL_PASS_PENDING_INDEPENDENT_REVIEW'
for n,v in f['files'].items():assert sha(A/n)==v,('Changed frozen author artifact',n)
assert sha(A/'LocalDeformationComposition.lean')==f['source_sha256']
assert sha(A/'evidence/verification.json')==f['verification_sha256']
author={rel(p):sha(p) for p in A.rglob('*') if p.is_file() and p.name not in ['events.jsonl','process.json','previous-process.json','stderr.log','FINAL.txt','exit.json']}
save('author-before.json',author)
pf=load(P/'FINAL_REVIEW_FREEZE.json');rc=load(P/'root-acceptance.json')
assert rc['status']=='ROOT_ACCEPTED_LITERAL_ORIGINAL_ZERO_FRAMING_BOTH_SIGNS'
assert sha(P/'verification.json')==rc['verification_sha256']=='822a9db780c224d3ecf556ed6f8003a6f1724c74e7ef660272c11b69d7a2f92b'
for n,v in pf['artifacts'].items():assert sha(R/n)==v
previous={**load(P/'previous-after.json'),**pf['artifacts'],rel(P/'FINAL_REVIEW_FREEZE.json'):sha(P/'FINAL_REVIEW_FREEZE.json'),rel(P/'root-acceptance.json'):sha(P/'root-acceptance.json')}
assert all(sha(R/n)==v for n,v in previous.items());save('previous-before.json',previous)
# Consumer is observed only to inspect the interface; it is not imported,
# accepted or compiled by this review, and may be being finalized by root.
C=R/'research/parallel_codex/edwards_kirby_uniform_handle_step'
consumer=C/'ProtectedUniformHandleStep.lean';defs=C/'UniformRawEntry.lean'
consumer_text=consumer.read_text();defs_text=defs.read_text()
save('consumer-observation.json',dict(consumer=rel(consumer),source_sha256=sha(consumer),observed_theorem='EdwardsKirbyUniformHandle.exists_protected_uniform_handle_step',statement=consumer_text[consumer_text.index('theorem exists_protected_uniform_handle_step'):consumer_text.index(' := by',consumer_text.index('theorem exists_protected_uniform_handle_step'))],definitions_source=rel(defs),definitions_source_sha256=sha(defs),definitions=defs_text[defs_text.index('abbrev OriginalEmbeddings'):defs_text.index('variable {X',defs_text.index('abbrev OriginalEmbeddings'))],scope='Observed source-level interface only, not an imported proof dependency or a fresh review of the geometric handle chain',observed_utc=datetime.now(timezone.utc).isoformat()))
base=H.parent/'resume-010/verify.py'
save('SOURCE_FREEZE.json',dict(status='FROZEN_SINGLE_ROOT_AUTHORED_FINITE_COMPOSITION',sources={'LocalDeformationComposition':dict(source=rel(A/'LocalDeformationComposition.lean'),sha256=f['source_sha256'])},author_final_freeze=rel(A/'FINAL_FREEZE.json'),author_final_freeze_sha256=sha(A/'FINAL_FREEZE.json'),author_verification=rel(A/'evidence/verification.json'),author_verification_sha256=f['verification_sha256'],mechanical_gate=rel(base),mechanical_gate_sha256=sha(base),accepted_native_identity_manifest=rel(P/'cache-reuse.json'),accepted_native_identity_manifest_sha256=sha(P/'cache-reuse.json'),root_accepted_prior_receipt=rel(P/'root-acceptance.json'),root_accepted_prior_receipt_sha256=sha(P/'root-acceptance.json'),reviewer_authored_targets=[],author_is_root=True,recorded_utc=datetime.now(timezone.utc).isoformat()))
save('progress.json',dict(status='source_review_complete_preparing_fresh_gate',complete=False,model='gpt-6.1-sol',model_reasoning_effort='max',milestone='Read complete frozen source/HANDOFF/evidence and exact named consumer interface; independently checked actual open-domain shrink, matching endpoints, normalized inclusion, sampling, predicate and original-value relation, finite supplied steps and nonconstant example. No source defect found; adapting native-only gate.',reviewer_authored_targets=[],original_poincare_theorem_complete=False,updated=datetime.now(timezone.utc).isoformat()))
print('Initial freeze:',len(author),'author files;',len(previous),'prior worker artifacts; fixed author manifest entries all match.')
