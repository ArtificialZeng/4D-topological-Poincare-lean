"""Compact immutable handoff; preserve all raw gate bytes in local archive."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
save = lambda p, d: Path(p).write_text(json.dumps(d, indent=2) + '\n')
assert not (W / 'FINAL_FREEZE.json').exists()
v = read(W / 'verification.json')
assert v['status'] == 'AUTHOR_FRESH1_ALL_OWNED_PASS_PENDING_PEER'
assert sha(v['source']) == v['source_sha256']
assert sha(v['object']) == v['object_sha256']
before = read(W / 'evidence/hashes-before.json')
after = read(W / 'evidence/hashes-after.json')
assert before == after and len(before) == v['locked_files']
archive = W / 'evidence/objects/archive'
archive.mkdir()
relocations = {}
for name in ['AllOwned.lean', 'Signatures.lean', 'hashes-before.json', 'hashes-after.json',
             'actual-source-headers.json', 'inherited-source-object-pairs.json', 'actual-loader.json']:
    source = W / 'evidence' / name
    dest = archive / (source.stem + '.input' if source.suffix == '.lean' else name)
    raw = source.read_bytes()
    source.rename(dest)
    assert dest.read_bytes() == raw
    relocations[str(source.relative_to(W))] = {
        'archived_path': str(dest.relative_to(W)), 'sha256': sha(dest), 'bytes': len(raw)}
failed = W / 'development/attempt-01-namespace-collision/TwoHandleFiniteCharts.lean'
failed_dest = failed.with_name('TwoHandleFiniteCharts.lean.txt')
raw = failed.read_bytes()
failed.rename(failed_dest)
assert failed_dest.read_bytes() == raw
relocations[str(failed.relative_to(W))] = {
    'archived_path': str(failed_dest.relative_to(W)), 'sha256': sha(failed_dest), 'bytes': len(raw),
    'reason': 'failed development snapshot, not an additional Lean proof target'}
save(W / 'archive-index.json', relocations)
for name, entry in relocations.items():
    if str(W / name) in before:
        assert before[str(W / name)] == entry['sha256']
report = f"""# Actual index-two finite fixed charts — author verification

AUTHOR FINAL PASS, pending nonauthor/opposite acceptance. The 86-line
TwoHandleFiniteCharts.lean specializes the unchanged target-generic producer to
the literal Plane × Plane four-space and whole original index-two collar.
It proves the fixed window `3/4 ≤ ‖side‖ ≤ 5/4`, `‖free‖ ≤ 5/4` is compact,
contains the entire attaching sphere times closed disk, lies inside collar,
and is nonempty. Compactness uses a product of actual compact closed plane disks
and a closed lower norm bound; no geometric certificate is an input.

For arbitrary compact Hausdorff P and Hausdorff Q, the same original
`g : RegularFamily P collar Q` produces centered charts and an actual finite
open cover with literal centers. `FixedChart g` is only a definitional alias of
the existing generic record. Thus each τ is the original center fiber, each R
acts on the whole same collar with joint forward/inverse continuity, common
compact support and center identity, and its E-open L contains the entire fixed
window. All chart data precede any future front or germ. No global injectivity,
single target chart, finite cover, requested factorization or output map is
assumed. The literal inclusion witness works for every Cube k × unitInterval
and retains the original attaching AgreeNear data and nonempty window.

Official Lean4.35 fresh1 compiled the whole unchanged source with zero
diagnostics into an initially empty target prefix, without development fallback.
Native non-exporting enumeration found {v['all_owned']} owned declarations:
9 ordinary public declarations and {v['internal_including_private']} generated
internal declarations, {v['private']} private. All pass collectAxioms with only
propext/Classical.choice/Quot.sound and reject own axioms, unsafe, partial and
implemented-by replacements. The actual {v['actual_loader_count']}-module loader
equals the recursively checked source-header closure; all
{v['inherited_source_object_pairs']} inherited selected source/object pairs are
recorded. All {v['locked_files']} old/new source/cache/control hashes remain
fixed before/after the actual source, census and signature runs. Old proofs were
not rebuilt or recensused. The final object matches the development bytes.

Prerequisite identities are precise: generic submission
33825281c0a1451c7cc07a3e5f12e0c7bc0feda3 has author fresh3/all37, not opposite
acceptance. All three original source SHA256/Git-blob identities, three formal
objects, 17 frozen receipt files and archived provenance were reconfirmed.
Commit attribution is inherited from its exact frozen handoff, checked against
the parent-specified SHA; no Git command was run. The new source imports only
the two mathematical generic modules. TwoHandleGeometry is reused from the
root nonauthor peer prefix, with its source/object and all 13 peer freeze files
rechecked. That internal Codex peer is not formal opposite-engineer acceptance.
Flat LashofHandleContract is the single actual contract identity throughout.

The first development compile failed only on ambiguous p1/p2 names caused by
opening the whole Contract namespace. Its exact failed source and diagnostics
remain preserved; selective opens fixed it before the successful development
compile and fresh gate. No proof was supplied by parser recovery. Generated
stdin readers and bulky raw inventories were moved byte-for-byte under ignored
evidence/objects/archive after the hash comparison. archive-index.json preserves
original paths, destinations, sizes and hashes; no raw record was deleted.
The only committed-form mathematical source needed is TwoHandleFiniteCharts.lean.

No old proof, other worktree, canonical file, Git state, model or Claude session
was modified. This is the actual fixed-chart input to later p2 local/finite
assembly. It does not prove that assembly, full p2 lifting, Lashof B, S2,
Casson/DET or the original Poincaré theorem. Peer and root acceptance remain
pending; module and declaration counts are not completion measures.
"""
(W / 'REPORT.md').write_text(report)
(W / 'HANDOFF.md').write_text(f"""# Frozen p2 finite-chart producer

Status: AUTHOR FINAL PASS; pending independent/opposite acceptance.
Public namespace: LashofTwoHandleFiniteCharts.
Source: TwoHandleFiniteCharts.lean, SHA256 `{v['source_sha256']}`.
Formal object: evidence/objects/TwoHandleFiniteCharts.olean,
SHA256 `{v['object_sha256']}`.
Environment: evidence/environment.json. Actual author gate: verification.json
(same bytes as evidence/verification.json). All13 owned/std3/safety, whole-source
zero diagnostics, {v['actual_loader_count']} actual modules and
{v['locked_files']} unchanged hashes. SOURCE_FREEZE.json retains the original
body-freeze moment; this final gate records completion of its pending checks.

Main theorem:
`exists_finite_attaching_factorization_cover [T2Space P] [CompactSpace P]
 (g : RegularFamily P LashofTwoHandleGeometry.collar Q)`.
It returns `s : Finset P`, `c : s → FixedChart g`, literal selected centers and
coverage of all P. The alias is precisely
`LashofGenericRegularAmbient.FixedChart g attachingWindow`; existing fields and
`LashofGenericRegularAmbient.FixedChart.tau_isLocalHomeomorph` apply unchanged.
See TARGET.md and archived Signatures.input/signatures.log for exact types.

Import only the new source with the supplied environment; do not identify the
flat Contract with its canonical namespaced copy. Generic author37 and p2 root
internal peer82 remain the explicitly disclosed prerequisite acceptance boundary.
No target/development fallback is permitted in an independent fresh check.
Large inventories and stdin readers are retained under ignored objects/archive;
archive-index.json maps their original recorded paths to exact preserved bytes.
No Git or previous proof source was changed. Future consumer: actual p2 chart
extension/finite assembly; this producer alone does not prove B/S2.
""")
files = {}
for p in sorted(W.rglob('*')):
    assert not p.is_symlink(), ('Unexpected artifact symlink', p)
    if p.is_file() and p.name != 'FINAL_FREEZE.json':
        files[str(p.relative_to(W))] = {'sha256': sha(p), 'bytes': p.stat().st_size}
freeze = {'schema': 'two-handle-finite-charts/author-final-freeze/v1',
    'status': 'AUTHOR_FINAL_PASS_PENDING_PEER', 'recorded_utc': datetime.now(timezone.utc).isoformat(),
    'files': files, 'count': len(files), 'source_sha256': v['source_sha256'],
    'verification_sha256': sha(W / 'verification.json'),
    'opposite_acceptance': False, 'root_acceptance': False, 'canonical_integration': False,
    'original_theorem_complete': False}
save(W / 'FINAL_FREEZE.json', freeze)
for name, entry in files.items():
    assert sha(W / name) == entry['sha256']
print(json.dumps({'status': freeze['status'], 'artifacts': len(files),
    'verification_sha256': sha(W / 'verification.json'), 'report_sha256': sha(W / 'REPORT.md'),
    'final_sha256': sha(W / 'FINAL_FREEZE.json')}, indent=2), flush=True)
