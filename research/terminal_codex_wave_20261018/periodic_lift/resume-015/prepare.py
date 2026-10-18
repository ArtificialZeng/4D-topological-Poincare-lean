"""Lock the final author bytes and preceding ROOT_ACCEPTED receipts; no Lean call."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
AUTHOR = HERE.parent.parent / 'parametric_compactification/resume-016'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(Path(p).read_text())
rel = lambda p: str(Path(p).relative_to(ROOT))
def save(n, d):
    (HERE/n).write_text(json.dumps(d, indent=2, ensure_ascii=False)+'\n')

assert not (HERE/'objects').exists() and not (HERE/'accepted-objects').exists()
final = AUTHOR/'FINAL_FREEZE.json'
af = load(final)
assert af['source_bodies_stopped'] and af['gate_outputs_stopped'] and af['author_only']
assert af['status'] == 'AUTHOR_PASS_PENDING_INDEPENDENT_ROOT_REVIEW'
fixed = {rel(AUTHOR/n): d['sha256'] for n,d in af['artifacts'].items()}
fixed[rel(final)] = sha(final)
assert all(sha(ROOT/n)==h for n,h in fixed.items())
source = AUTHOR/'UniformLocalTimeExtension.lean'
read = load(HERE/'semantic-read-source.json')
av = load(AUTHOR/'verification.json')
sf = load(AUTHOR/'SOURCE_FREEZE.json')
assert read['sha256']==sha(source)==av['source_sha256']==sf['sources']['UniformLocalTimeExtension']['sha256']
assert av['source_body_frozen'] and av['gate_outputs_stopped'] and not av['independent_review_performed']
receipts = {}
for name in ['edwards_kirby_local_ambient_extension/independent-review',
             'ambient_restriction_and_recenter_review', 'lashof_time_cover/independent-review']:
    peer = ROOT/'research/parallel_codex'/name
    receipt = load(peer/'root-acceptance.json')
    assert receipt['status']=='ROOT_ACCEPTED'
    vf = next(peer/n for n in ['verification.json','evidence/verification.json']
              if (peer/n).is_file() and sha(peer/n)==receipt['verification_sha256'])
    ff = next(peer/n for n in ['FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json']
              if (peer/n).is_file() and sha(peer/n)==receipt['final_freeze_sha256'])
    assert sha(peer/'REPORT.md')==receipt['report_sha256']
    receipts[name] = dict(receipt=rel(peer/'root-acceptance.json'),sha256=sha(peer/'root-acceptance.json'),
                         verification=rel(vf),final_freeze=rel(ff))
save('author-before.json',fixed)
save('SOURCE_FREEZE.json',dict(status='EXACT_AUTHOR_FINAL_FREEZE_AND_PRECEDING_ACCEPTANCES_VALIDATED',
    sources={'UniformLocalTimeExtension':dict(source=rel(source),sha256=sha(source),lines=168)},
    author_final_manifest=rel(final),author_final_manifest_sha256=sha(final),
    author_verification_sha256=sha(AUTHOR/'verification.json'),
    author_source_object_freeze_sha256=sha(AUTHOR/'SOURCE_OBJECT_FREEZE.json'),
    author_fixed_files=len(fixed),preceding_acceptances=receipts,
    unchanged_since_complete_semantic_read=True,no_independent_compile_before_final_freeze=True,
    model='gpt-6.1-sol',model_reasoning_effort='max',recorded_utc=datetime.now(timezone.utc).isoformat()))
refs = {
    ROOT/'research/parallel_codex/ambient_homeomorph_restriction/LocalAmbientExtensionInOpen.lean':'exact consumed supplier/API',
    ROOT/'research/parallel_codex/edwards_kirby_local_ambient_extension/LocalAmbientExtension.lean':'accepted supplier statement and construction context; no repeat old proof audit',
    ROOT/'research/parallel_codex/lashof_time_cover/ParameterFibers.lean':'exact consumed fiber/continuity/inverse API',
    ROOT/'research/parallel_codex/edwards_kirby_uniform_handle_step/UniformRawEntry.lean':'OriginalEmbeddings/originalInclusion definitions only',
    ROOT/'stable435/formal/.lake/packages/mathlib/Mathlib/Topology/Compactness/Compact.lean':'generalized_tube_lemma exact assumptions and body only',
}
save('semantic-reference-lock.json',{rel(p):dict(sha256=sha(p),read_scope=scope) for p,scope in refs.items()})
progress = load(HERE/'progress.json')
progress.update(status='READY_FOR_INDEPENDENT_FRESH_GATE',author_final_freeze_present=True,
    author_final_manifest_sha256=sha(final),author_fixed_file_count=len(fixed),
    milestone='Exact final54-file author envelope and all3 ROOT_ACCEPTED prerequisites validated; read source body unchanged. Sparse accepted per-file namespace overlay will exclude raw research/canonical/DG fallback.',
    fresh_compile_started=False,updated_utc=datetime.now(timezone.utc).isoformat())
save('progress.json',progress)
print('FINAL AUTHOR FREEZE AND THREE ACCEPTANCES VALIDATED',len(fixed),'fixed files')
