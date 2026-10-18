"""Lock this two-source review without rechecking whole old frozen batches."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json
R=Path(__file__).resolve().parent
ROOT=R.parents[3]
A=ROOT/'research/parallel_codex/lashof_good_position_gluing'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
def save(n,d): (R/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
assert not (R/'objects').exists()
assert sha(A/'FINAL_ARTIFACT_FREEZE.json')=='0d050d8faefc7f946767fd78dc10ec7f25005046b841185b29e0ba33e4b0ceba'
assert sha(A/'evidence/verification.json')=='399c2ffb62a5dca6af78021aa8d81728cbb0c15996bf1f5bedc5d8f59da2854d'
af=load(A/'FINAL_ARTIFACT_FREEZE.json'); assert af['status']=='AUTHOR_FINAL_FROZEN'
fixed={rel(A/n):h for n,h in af['files'].items()}
fixed[rel(A/'FINAL_ARTIFACT_FREEZE.json')]=sha(A/'FINAL_ARTIFACT_FREEZE.json')
assert all(sha(ROOT/n)==h for n,h in fixed.items())
read=load(R/'semantic-read-source.json')
assert all(sha(ROOT/d['source'])==d['sha256'] for d in read.values())
save('author-before.json',fixed)
save('SOURCE_FREEZE.json',dict(status='EXACT_AUTHOR_FREEZE_VALIDATED_BEFORE_REVIEW_COMPILE',
    sources=read,source_order=['RegularFamilyOperations','GoodPositionGluing'],
    author_final_manifest=rel(A/'FINAL_ARTIFACT_FREEZE.json'),
    author_final_manifest_sha256=sha(A/'FINAL_ARTIFACT_FREEZE.json'),
    author_verification_sha256=sha(A/'evidence/verification.json'),
    author_fixed_file_count=len(fixed),body_unchanged_since_complete_read=True,
    model='gpt-6.1-sol',model_reasoning_effort='max',recorded_utc=datetime.now(timezone.utc).isoformat()))
refs={ROOT/'research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean':'RegularFamily, total, along, restrict API only',
      ROOT/'research/parallel_codex/lashof_time_cover/ParameterFibers.lean':'accepted actual fibers and both inverse evaluation APIs',
      ROOT/'stable435/formal/.lake/packages/mathlib/Mathlib/Topology/IsLocalHomeomorph.lean':'of_comp_right exact statement/body and regularity-to-continuity API',
      ROOT/'research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt':'lines1043–1117, good-position consumer and subsequent producer distinguished'}
save('semantic-reference-lock.json',{rel(p):dict(sha256=sha(p),read_scope=s) for p,s in refs.items()})
save('prerequisite-authorship.json',dict(reviewer_authored_targets=[],identified_authored_selected_prerequisite_proofs=[],
    actual_selected_canonical_modules=['Poincare4D.BasicTopology','Poincare4D.Freedman.Smoothing.Microbundle.ParametricOpenEmbedding'],
    disclosure='This reviewer authored earlier E-K lift/Alexander/cube/index-three proofs; those modules are absent here. Current target, LashofHandleContract, ParameterFibers and the two selected canonical modules were authored by others. Old accepted proof closure is reused, not re-reviewed.'))
p=load(R/'progress.json');p.update(status='READY_FOR_INDEPENDENT_FRESH_TWO_SOURCE_GATE',
    milestone='Complete243-line semantic review found no source defect. Exact supplied author hashes and31-file fixed envelope validated; native total regularity/open-cover cancellation and normalized matching checked. Preparing selective receipt-backed source/object reuse.',
    semantic_review_pass=True,source_defects=[],fresh_compile_started=False,updated_utc=datetime.now(timezone.utc).isoformat());save('progress.json',p)
print('LOCKED TWO SOURCES AND',len(fixed),'AUTHOR FIXED FILES')
