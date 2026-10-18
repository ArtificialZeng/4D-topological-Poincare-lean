"""Bind only this frozen target envelope and small accepted/preservation controls."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
A=R.parent.parent/'casson_whitehead_geometry/resume-010'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
def save(n,d):(R/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
MODS=['ClaspRayCircle','ClaspSourceAmbient','ClaspSourceBands','ClaspSourceBoundary','ClaspSourceFoot','Audit010']
expected=load(A/'source-sha256.json')
manifest=load(A/'artifact-sha256.json')
assert len(manifest)==75
fixed={rel(A/n):h for n,h in manifest.items()}
fixed[rel(A/'artifact-sha256.json')]=sha(A/'artifact-sha256.json')
assert all(sha(ROOT/n)==h for n,h in fixed.items())
assert sha(A/'verification.json')=='3ee499c32f09d8dc55539055827f0d541c426592487d975b61873eb5452c97b4'
assert all(sha(A/(m+'.lean'))==expected[m+'.lean']==manifest[m+'.lean'] for m in MODS)
save('author-before.json',fixed)
save('SOURCE_FREEZE.json',dict(status='AUTHOR_FINAL_MANIFEST_AND_ALL_SIX_COMPLETE_SOURCES_LOCKED',
    source_order=MODS,sources={m:dict(source=rel(A/(m+'.lean')),sha256=expected[m+'.lean'],lines=len((A/(m+'.lean')).read_text().splitlines()),read_scope='entire source body') for m in MODS},
    author_manifest=rel(A/'artifact-sha256.json'),author_manifest_sha256=sha(A/'artifact-sha256.json'),
    author_verification_sha256=sha(A/'verification.json'),author_fixed_files=len(fixed),
    final_manifest_excludes_live_orchestration=True,model='gpt-6.1-sol',model_reasoning_effort='max',
    recorded_utc=datetime.now(timezone.utc).isoformat()))
prior=R.parent/'resume-016'
receipt=load(prior/'root-acceptance.json');assert receipt['status']=='ROOT_ACCEPTED'
for n,k in [('verification.json','verification_sha256'),('REPORT.md','report_sha256'),('FINAL_REVIEW_FREEZE.json','final_freeze_sha256')]:
    assert sha(prior/n)==receipt[k]
save('prior-receipt-before.json',{rel(prior/n):sha(prior/n) for n in ['root-acceptance.json','verification.json','REPORT.md','FINAL_REVIEW_FREEZE.json']})
save('prerequisite-authorship.json',dict(reviewer_authored_current_targets=[],reviewer_authored_current_auditor=False,
    reused_accepted_prior_review_roles=['This reviewer performed nonauthor Casson003,005,006,007 audits in resume005,008,009,010; these old mathematical proofs were authored by other workers.'],
    other_prior_proof_authorship='This reviewer authored earlier E-K small lift, Alexander, cube, multi-coordinate and index-three sources; none is a new target of this review.',
    current_review='The six target bodies have been read independently. Author verification and accepted old reviews are provenance, not this mathematical review.',
    old_proof_rebuild_or_recensus=False,mechanical_reuse='Adapted selective receipt/source-header/native module-ownership plumbing from reviewer resume016 and author verify010.py; separate stdin audit enumerates the six freshly compiled modules.'))
p=load(R/'progress.json');p.update(status='SOURCES_LOCKED_PREPARING_FRESH_GATE',
    read_complete=['HANDOFF.md','MAP_AND_RESIDUAL.md','SIGNATURE_AND_PRODUCERS.md','SPEC.md','FREEZE_SCOPE.md',*[m+'.lean' for m in MODS]],
    milestone='All915 target lines read; explicit inverse, one ambient map, common full-foot coordinates and original-radius coverage checked. Selected original definitions being cross-checked; no source defect found.',
    author_fixed_files=len(fixed),updated_utc=datetime.now(timezone.utc).isoformat());save('progress.json',p)
print('Locked',len(fixed),'target artifacts and four prior receipt controls')
