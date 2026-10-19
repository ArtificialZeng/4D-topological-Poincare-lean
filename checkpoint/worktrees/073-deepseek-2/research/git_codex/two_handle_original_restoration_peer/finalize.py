"""Freeze the completed bounded independent review, without Git operations."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
A = W.parent / 'two_handle_original_restoration'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
save = lambda p, v: Path(p).write_text(json.dumps(v, indent=2) + '\n')
assert not (W / 'FINAL_REVIEW_FREEZE.json').exists()
v = read(W / 'verification.json')
assert v['status'] == 'INDEPENDENT_NONAUTHOR_FRESH2_ALL_OWNED_PASS_CONDITIONAL_HMODEL'
before = read(W / 'evidence/hashes-before.json')
assert before == read(W / 'evidence/hashes-after.json')
for path, expected in v['sources'].items():
    assert sha(path) == expected
for row in v['objects'].values():
    assert sha(row['path']) == row['sha256']
lock = read(W / 'REVIEW_INPUT_LOCK.json')
assert sha(A / 'FINAL_FREEZE.json') == lock['author_final_sha256']
for name, row in read(A / 'FINAL_FREEZE.json')['files'].items():
    assert sha(A / name) == row['sha256']
report = f"""# Original two-handle restoration — independent review PASS

Internal Codex non-author review PASS for the exact two frozen sources,
95+72 lines read in full. The reviewer did not author either source. No repair
was required, and no author source or record was changed. The complete
mathematical assessment is in SEMANTIC_REVIEW.md.

The actual original AgreeNear witness supplies one compression e of the SAME
physical Plane × Plane source. It fixes every original attaching point,
preserves the whole core setwise and maps the entire collar into that witness,
giving full-front equality for all original cube parameters. Actual spatial
open embeddings preserve total RegularFamily regularity; fiberwise regularity
is not substituted. Target Q remains arbitrary topological in these transport
statements. The restored open V=e''N contains the entire original core and lies
inside original expanded. Pullback by the SAME inverse e^-1 restores every
original front value, and B=e''A is an actual parameter-independent open
attaching witness for the SAME original g. No onto-expanded assertion,
parameter normalization or global injectivity assumption is hidden.

The final cubicalIndexTwoHandle_of_modelFamilyExtension is explicitly
conditional on hmodel, the complete model-family-extension premise. It calls
the genuine straightening/restoration producers and preserves the original
contract, including U⊆expanded and whole outerAttaching⊆U. It does not prove
hmodel or the proposition merely by defining CubicalIndexTwoHandleInput.
Literal inclusion families witness the raw inputs for every k, with a genuinely
nonempty attaching set. This is not full p2, B, S2 or Poincaré.

Official Lean4.35.0 independent empty-prefix fresh2 compiled both unchanged
complete sources with zero diagnostics. Native non-exporting enumeration
reproduced all {v['all_owned']} owned declarations exactly by module and name:
6 in TwoHandleGermTransport, 4 in OriginalCubicalTwoHandleRestoration.
There are 8 noninternal/nonprivate declarations, including the public generated
LashofSourceTransport.pullOpen.congr_simp; only 7 are handwritten public
declarations. The two other internal/generated declarations and all private
names were included (actual private count 0). Every target passes collectAxioms
with only propext/Classical.choice/Quot.sound; own axioms, unsafe, partial and
implemented-by replacements are rejected. Actual object selection is the peer's
own evidence/objects for both targets, with no author/development fallback.

The {v['actual_loader_count']}-module actual loader is exactly the frozen
{v['inherited_main_objects_rehashed']}-module inherited loader plus the two
fresh targets. Every old selected main-object path and hash matches its frozen
author binding and remains unchanged. All inherited source paths/hashes were
also recorded and held fixed: five direct mathematical source/object pairs
are exact frozen-source matches; the remaining native/reference source hashes
are current stable snapshots, not a new certification of their whole historical
source/cache acceptance. Altogether {v['locked_source_object_control_files']}
source, main-object and control hashes match before/after. The author30,
compression-peer18 and geometry-peer13 frozen artifacts were fully checked.
No old proof was rebuilt or recensused, and no comprehensive companion-cache
rehash is claimed.

The root nonauthor geometry/compression peer objects are reused read-only.
FlatSourceOpenTransport's earlier import-only compatibility object is also
reused with its exact source/object hash. Its pending reciprocal/complete
acceptance is not upgraded by this review. Inherited metadata strings about a
previous reviewer's authorship do not attribute that work to this reviewer.
There is one actual flat Contract identity; no qualified canonical twin, sample
patch, hmodel implementation or this reviewer's finite-chart producer is loaded.

No Git command, shared-source edit, model/Claude call, canonical integration,
task-state change or mathematical acceptance upgrade was performed. This PASS
is the bounded internal non-author result; root and opposite-engineer acceptance
remain separate.
"""
(W / 'REPORT.md').write_text(report)
(W / 'HANDOFF.md').write_text(f"""# Independent original-p2 restoration review handoff

PASS on exact frozen original sources, pending root/opposite disposition.
Author: supported_avoidance; this reviewer wrote neither mathematical target.
Actual fresh2/all10/std3/safe/0diag; whole source95+72 lines reviewed.
Sources and hashes: REVIEW_INPUT_LOCK.json. Formal peer environment and objects:
evidence/environment.json and evidence/objects. The inherited prefix excludes
both author targets and their development objects. Full native inventory,
loader, source/object pairs and {v['locked_source_object_control_files']} stable
hashes are preserved in evidence/. Verification is byte-identical at this root
and evidence/verification.json. See REPORT and SEMANTIC_REVIEW for the whole
original front/core/same-g/common-germ reasoning.

hmodel remains a complete explicit premise, not proved by these targets.
Pending old transport compatibility acceptance is retained; no fullp2/B/S2 or
Poincaré result and no Claude reciprocal acceptance are asserted.
No old source, author record, Git state or canonical file was changed.
""")
save(W / 'SOURCE_FREEZE.json', {'schema': 'original-two-handle-restoration-peer/source-freeze/v1',
    'sources': v['sources'], 'author_final_sha256': lock['author_final_sha256'],
    'reviewer_authored_targets': False, 'scope': 'conditional hmodel; actual transport/restoration'})
files = {}
for p in sorted(W.rglob('*')):
    assert not p.is_symlink(), ('Unexpected peer artifact symlink', p)
    if p.is_file() and p.name != 'FINAL_REVIEW_FREEZE.json':
        files[str(p.relative_to(W))] = {'sha256': sha(p), 'bytes': p.stat().st_size}
freeze = {'schema': 'original-two-handle-restoration-peer/final-review-freeze/v1',
    'status': v['status'], 'recorded_utc': datetime.now(timezone.utc).isoformat(),
    'files': files, 'count': len(files), 'verification_sha256': sha(W / 'verification.json'),
    'report_sha256': sha(W / 'REPORT.md'), 'source_hashes': v['sources'],
    'reviewer_authored_targets': False, 'root_accepted': False,
    'opposite_engineer_accepted': False, 'hmodel_still_explicit': True,
    'full_p2_B_S2_or_Poincare_claimed': False}
save(W / 'FINAL_REVIEW_FREEZE.json', freeze)
for name, row in files.items():
    assert sha(W / name) == row['sha256']
print(json.dumps({'status': v['status'], 'frozen_artifacts': len(files),
    'verification_sha256': sha(W / 'verification.json'), 'report_sha256': sha(W / 'REPORT.md'),
    'final_sha256': sha(W / 'FINAL_REVIEW_FREEZE.json')}, indent=2), flush=True)
