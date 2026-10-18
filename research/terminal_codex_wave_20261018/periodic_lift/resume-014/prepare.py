"""Bind the independently read bodies to the author's exact FINAL manifest.
This performs no Lean build and writes only this review directory.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
AUTHOR = HERE.parent.parent / 'proper_joint_handles/resume-009'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(Path(p).read_text())
rel = lambda p: str(Path(p).relative_to(ROOT))


def save(name, data):
    (HERE / name).write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')


def main():
    assert not (HERE / 'objects').exists(), 'Target prefix must still be absent'
    manifest = AUTHOR / 'final-freeze.json'
    assert manifest.is_file(), 'WAIT exact author final-freeze.json; do not compile'
    freeze = load(manifest)
    assert freeze['status'] == 'AUTHOR_COMPLETE_FROZEN_PENDING_NONAUTHOR_REVIEW'
    fixed = {rel(AUTHOR / name): digest for name, digest in freeze['sha256'].items()}
    fixed[rel(manifest)] = sha(manifest)
    for name, expected in fixed.items():
        assert sha(ROOT / name) == expected, ('Author final artifact differs', name)
    v = load(AUTHOR / 'verification.json')
    math = load(AUTHOR / 'source-order.json')
    auditors = ['NativeCrossingAxiomAudit', 'NativeCrossingAuditCheck']
    own = math + auditors
    assert len(math) == 20 and len(own) == 22
    assert set(v['sources']) == {n + '.lean' for n in own}
    certified = load(AUTHOR / 'source-sha256.json')
    assert certified == v['sources']
    object_manifest = load(AUTHOR / 'evidence/compiled-artifacts-sha256.json')
    read = load(HERE / 'semantic-read-source-snapshot.json')
    sources = {}
    for n in own:
        source = AUTHOR / (n + '.lean')
        h = sha(source)
        assert read[n]['sha256'] == h, ('Body changed since independent reading', n)
        assert certified[source.name] == h == freeze['sha256'][source.name]
        obj = 'evidence/objects/' + n + '.olean'
        assert object_manifest[obj] == freeze['sha256'][obj] == sha(AUTHOR / obj)
        sources[n] = dict(source=rel(source), sha256=h)
    assert v['author_complete'] and v['frozen'] and not v['independent_review']
    save('author-before.json', fixed)
    save('SOURCE_FREEZE.json', dict(
        mathematical_source_order=math, auditors=auditors, source_order=own, sources=sources,
        author_final_manifest=rel(manifest), author_final_manifest_sha256=sha(manifest),
        author_verification_sha256=sha(AUTHOR / 'verification.json'),
        author_compiled_artifact_manifest=rel(AUTHOR / 'evidence/compiled-artifacts-sha256.json'),
        author_compiled_artifact_manifest_sha256=sha(AUTHOR / 'evidence/compiled-artifacts-sha256.json'),
        all_complete_bodies_read_before_freeze_and_unchanged=True,
        waiting_requirement_satisfied_before_any_review_compile=True,
        author_fixed_file_count=len(fixed), recorded_utc=datetime.now(timezone.utc).isoformat()))
    refs = [
        AUTHOR.parent / 'resume-008/CappedComparisonSuspension.lean',
        AUTHOR.parent / 'resume-008/NativeSuspensionFields.lean',
        AUTHOR.parent / 'resume-008/ActualNativeComparisonSuspensions.lean',
        AUTHOR.parent / 'resume-007/NativeRoundingData.lean',
        AUTHOR.parent / 'resume-007/NativeComparisonFamily.lean',
        AUTHOR.parent / 'resume-007/JointRoundedAttachments.lean',
        AUTHOR.parent / 'resume-006/CompactFlowContinuity.lean',
        AUTHOR.parent / 'resume-005/NativeInteriorLocalFlow.lean',
        AUTHOR.parent / 'resume-005/NativeUniformTime.lean',
        AUTHOR.parent / 'resume-005/CappedCoordinateTangency.lean',
        AUTHOR.parent / 'resume-004/NativeFlowUniqueness.lean',
        ROOT / 'stable435/differential-geometry/DifferentialGeometry/Analysis/Calculus/SmoothExtension/HalfSpaceExtension.lean',
    ]
    save('semantic-reference-source-lock.json', {rel(p): dict(sha256=sha(p)) for p in refs})
    progress = load(HERE / 'progress.json')
    progress.update(status='EXACT_AUTHOR_FINAL_FREEZE_VALIDATED_READY_FOR_FRESH_GATE',
        milestone='Exact final manifest, all22 read source bodies and all author frozen artifacts validated; accepted008 prerequisite will be selected from own resume013. Independent empty-prefix compilation may now start.',
        author_final_manifest_present=True, author_final_manifest_sha256=sha(manifest),
        author_fixed_file_count=len(fixed), fresh_compile_started=False,
        updated_utc=datetime.now(timezone.utc).isoformat())
    save('progress.json', progress)
    print('EXACT AUTHOR FINAL FREEZE VALIDATED', len(fixed), 'fixed files;22 unchanged sources')


if __name__ == '__main__':
    main()
