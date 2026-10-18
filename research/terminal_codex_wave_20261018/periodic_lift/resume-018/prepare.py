"""Require the completed author freeze; lock this target and small prior controls."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path(__file__).resolve().parent;ROOT=R.parents[3];A=ROOT/'research/parallel_codex/lashof_initial_collar_patch'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text());rel=lambda p:str(Path(p).relative_to(ROOT))
def save(n,d):(R/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
expected={'SampleCollarRegions':'e311b7341fc8a046c6e5470535f653d81d138c4684c448c0198e1c239f0a1ec5','InitialCollarPatch':'391d351bcb3234723a41f6230f3913c3e383a211d3281179fa3ce9732ececaa6'}
f=load(A/'FINAL_FREEZE.json');assert f['status']=='AUTHOR_FINAL_FROZEN_PENDING_NONAUTHOR_REVIEW'
v=load(A/'verification.json');assert v['status']=='AUTHOR_FINAL_PASS_ACTUAL_INITIAL_COLLAR_PATCH' and v['pass']
assert sha(A/'verification.json')==f['verification_sha256'] and sha(A/'SOURCE_FREEZE.json')==f['source_freeze_sha256']
assert sha(A/'evidence/verification.json')==f['gate_verification_sha256'] and sha(A/'REPORT.md')==f['report_sha256']
assert v['fresh_whole_sources']==2 and v['whole_source_zero_diagnostics']
fixed={rel(A/n):h for n,h in f['files'].items()};fixed[rel(A/'FINAL_FREEZE.json')]=sha(A/'FINAL_FREEZE.json')
assert all(sha(ROOT/n)==h for n,h in fixed.items())
sources={m:dict(source=rel(A/(m+'.lean')),sha256=h,lines=len((A/(m+'.lean')).read_text().splitlines()),read_scope='complete mathematical source body') for m,h in expected.items()}
assert all(sha(ROOT/d['source'])==d['sha256']==f['sources'][m]['sha256'] for m,d in sources.items())
save('author-before.json',fixed)
save('SOURCE_FREEZE.json',dict(status='COMPLETED_AUTHOR_FINAL_FREEZE_VALIDATED_BEFORE_INDEPENDENT_GATE',source_order=list(sources),sources=sources,
 author_final_freeze=rel(A/'FINAL_FREEZE.json'),author_final_freeze_sha256=sha(A/'FINAL_FREEZE.json'),author_verification_sha256=sha(A/'verification.json'),
 author_fixed_files=len(fixed),whole_lines_read=sum(d['lines'] for d in sources.values()),model='gpt-6.1-sol',model_reasoning_effort='max',recorded_utc=datetime.now(timezone.utc).isoformat()))
p=R.parent/'resume-017';rr=load(p/'root-acceptance.json');assert rr['status'].startswith('ROOT_ACCEPTED')
for n,k in [('verification.json','verification_sha256'),('REPORT.md','report_sha256'),('FINAL_REVIEW_FREEZE.json','final_freeze_sha256')]:assert sha(p/n)==rr[k]
save('prior-receipt-before.json',{rel(p/n):sha(p/n) for n in ['root-acceptance.json','verification.json','REPORT.md','FINAL_REVIEW_FREEZE.json']})
save('prerequisite-authorship.json',dict(current_mathematical_author='proper_joint_review',reviewer_authored_targets=[],
 earlier_reviewer_helpers='Reviewer authored earlier E-K SmallTorusLift, ParametricAlexander, cube, multi-coordinate and index-three formal helpers. Such accepted old proof closure is reused with exact physical identities, not independently re-reviewed here.',
 accepted016_role='Reviewer performed the NONAUTHOR review of RegularFamilyOperations/GoodPositionGluing; their mathematical author was geometry, not this reviewer. The present private open-cover argument is a new authored repetition of that accepted helper, and is included in the present census.',
 earlier_other_reviews='Reviewer also performed accepted UniformLocalTimeExtension and other dependent audits. These are prior reviews, not current mathematical authorship.',
 upstream_independence_claim=False,gate_mechanical_reuse='Selective ROOT_ACCEPTED receipt/header/physical-cache and native ownership plumbing adapted from reviewer resume016/017 and author verify_fresh.py. No old source proof rebuild or old axiom recensus.'))
p=load(R/'progress.json');p.update(status='AUTHOR_FINAL_FREEZE_LOCKED_PREPARING_INDEPENDENT_FRESH2',fresh_compile_started=False,
 milestone='Complete380-line source read found no defect: actual cover/overlap, total regularity, whole front/common N, same endpoint and closed-section avoidance checked. Completed author finalfreeze now validated; accepted J/q/016 source/object union next.',
 author_fixed_files=len(fixed),updated_utc=datetime.now(timezone.utc).isoformat());save('progress.json',p)
print('Locked completed author freeze:',len(fixed),'files and',sum(d['lines'] for d in sources.values()),'whole source lines')
