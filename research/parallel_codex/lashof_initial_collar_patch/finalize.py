"""Final author receipt for the actual sample-collar patch, after the gate.
Only the new task directory is writable. Never edits mathematical sources.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json
W = Path(__file__).resolve().parent; ROOT = W.parents[2]
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
save = lambda n,d: (W/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
assert not (W/'FINAL_FREEZE.json').exists()
v = read(W/'evidence/verification.json'); freeze = read(W/'SOURCE_FREEZE.json')
lock = read(W/'INPUT_LOCK.json'); arts = read(W/'evidence/fresh-object-artifacts.json')
assert v['pass'] and v['author_verification'] and not v['independent_verification']
assert v['fresh_whole_sources'] == 2 and v['whole_source_zero_diagnostics']
assert v['all_owned_private_generated_audited'] and v['hashes_unchanged']
assert read(W/'evidence/hashes-before.json') == read(W/'evidence/hashes-after.json')
assert read(W/'evidence/overlay-before.json') == read(W/'evidence/overlay-after.json')
for m,d in freeze['sources'].items(): assert sha(ROOT/d['source']) == d['sha256']
for n,h in {**lock['control_files'],**lock['frozen_artifacts']}.items():
    assert sha(ROOT/n) == h, ('accepted control drift at finalization',n)
for n,h in arts.items(): assert sha(ROOT/n) == h
links = read(W/'accepted-overlay.json')
for n,d in links.items():
    p = ROOT/n
    assert p.is_symlink() and str(p.resolve()) == d['physical_path'], ('overlay drift',n)
rows = read(W/'evidence/all-compiled-declarations.json')
assert len(rows) == v['all_compiled_declarations']
save('SOURCE_OBJECT_FREEZE.json',dict(status='AUTHOR_FRESH2_SOURCE_OBJECTS_FROZEN',
    sources=freeze['sources'],artifacts=arts,
    source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),
    native_gate_verification_sha256=sha(W/'evidence/verification.json'),
    accepted_overlay_sha256=sha(W/'accepted-overlay.json'),readonly_cache_links=len(links),
    independent_verification=False,root_acceptance_performed=False))
report = f'''# Actual sample-collar initial patch — AUTHOR FINAL PASS

The exported `LashofInitialPatch.exists_initial_collar_patch` constructs the
actual first-time patch F, its total RegularFamily property, and the actual
endpoint total homeomorphism H/new h. Its explicit original inputs are k,
f:RegularFamily(Cube k) M₁ Q, W≤the original collar with compact closure D₂⊂W,
the original fiber-injective continuous h with collar values and only
h((0,0),x)=x normalization, an actual local homeomorphism τ, the WHOLE
M₁∩W formula f=τh₀, and arbitrary compact K⊂the same collar. No J, q, ε,
desired cover/overlap, output regularity or avoidance certificate is an input.
The physical special-case domain and factorization remain explicit assumptions.

The two complete sources ({sum(d['lines'] for d in freeze['sources'].values())} lines)
prove actual region compactness/containment and call the accepted strong J with
the ORIGINAL attaching set as C. They call the actual original q with K∪S.
The real cover V=M₁∩Nb, O=M₁\\(T∪Qband) covers because T∪Qband⊂D₂⊂Nb.
On its real overlap, absence from Qband plus the M₁ transverse bound forces a
q-fixed radial region; absence from T and whole-Nb front agreement then give
literal agreement with original f. The moved branch is τ after J after q,
with an actual total ambient homeomorphism and joint inverse. Accepted public
addParameter/postcompose and a fresh proof of the short PRIVATE open-cover
argument prove total local homeomorphism, which itself supplies continuity.
Frontier-only equality or an assumed open overlap is not used.

The SAME F has whole F(p,0,x)=f(p,x). The SAME H is the parameter-preserving
homeomorphism of Cube k×the original collar, with spatial formula J(p,1) after
q₁. Its actual inner-annulus restriction is hnew:RegularFamily, and F₁=τhnew
on the WHOLE inner annulus. On the WHOLE closed inner disk |x₀|=3/4,
norm(transverse)≤5/4, q₁ misses K∪S, so J fixes its image and the SAME H misses
the original K for every parameter. One actual common open N contains the
WHOLE original attaching set and lies in M₁∩W∩{{|x₀|>13/16}}. On all N,
F(p,t,x)=τh(p,ε*t,x) for every parameter/time, with actually produced ε>0;
the same H agrees there with original h(p,ε,x). See TARGET_AND_PRODUCERS.md
and PROOF_NOTES.md for the exact interface and proof.

Official Lean4.35.0 empty-prefix fresh2 has zero diagnostics. Actual native
ownership counts {v['all_compiled_declarations']} declarations: {v['public_count']}
noninternal/nonprivate, {v['private_count']} private and
{v['generated_nonprivate_count']} internal nonprivate. Every compiled owner,
including private/generated names, is checked with exporting false,
getModuleIdxFor? and collectAxioms. Own axioms, unsafe, partial and implemented_by
are rejected; only propext, Classical.choice, Quot.sound are allowed. The actual
loader has {v['actual_loader_count']} modules:2fresh and
{v['accepted_prerequisite_matches']} exact accepted old source/object pairs,
including {v['accepted_research_object_count']} reused research objects. Native
recursive source headers exactly match it. {v['tracked_hash_count']} selected
source/cache/tool/control hashes, all fresh compiler artifacts, and
{len(links)} actual read-only cache-link destinations remain unchanged.
All selected full native companion families are rehashed against exact accepted
manifest digests. The three ROOT_ACCEPTED J/q/regular-operation receipts and
their {v['accepted_peer_frozen_artifacts_checked']} frozen regular artifacts are
checked. No current target author/development fallback is available. Old proof
objects are reused read-only, without old mathematical rebuild or re-census.

Development retained the complete failed source/log snapshots: the regional
compactness proof needed explicit head/transverse projection and closure-set
type annotations; the main patch source passed its first whole-source compile.
The final mathematical bodies have not changed since SOURCE_FREEZE. The first
formal harness run passed its prior loader but stopped before target compilation
because its own intended problem.md provenance file was missing. The exact
script/log/empty-prefix evidence are retained in attempts/01-harness-missing-problem-md/.
Creating that provenance file and restarting in a new empty evidence prefix
fixed the bookkeeping; no proof or acceptance requirement changed. The final
gate required no proof repair. This is AUTHOR verification, pending nonauthor
review/root acceptance. This author wrote the earlier strong-J/relative-support
prerequisites, and reuses their independently ROOT_ACCEPTED objects. No whole
upstream independence or new old-library review is claimed. No canonical/default
Lake work is part of this task, and all prior source/evidence files stayed read-only.

This proves a concrete initial patch under the displayed physical domain,
normalization and whole-intersection factorization assumptions. Their reduction
from arbitrary original AgreeNear data, prescribed U₁ support, the remaining-time
good-position extension, compatible parameter-cell/face assembly, full Lashof B,
smoothing, S² and original Poincare completion remain unproved here. No novelty
or publication claim is made. All author files are frozen separately from the
entire independent-review/ subtree.
'''
(W/'REPORT.md').write_text(report)
combined = dict(v)
combined.update(status='AUTHOR_FINAL_PASS_ACTUAL_INITIAL_COLLAR_PATCH',
    complete_source_lines=sum(d['lines'] for d in freeze['sources'].values()),
    source_hashes={m:d['sha256'] for m,d in freeze['sources'].items()},
    native_gate_verification_sha256=sha(W/'evidence/verification.json'),
    source_object_freeze_sha256=sha(W/'SOURCE_OBJECT_FREEZE.json'),
    report_sha256=sha(W/'REPORT.md'),readonly_cache_link_count=len(links),
    source_body_frozen_before_gate=True,formal_gate_proof_repair_required=False,
    old_private_open_cover_proof_honestly_repeated=True,
    original_attaching_set_actual_compact_input_to_strong_J=True,
    prior_author_role_disclosed=True,old_closure_rebuilt=False)
save('verification.json',combined)
(W/'HANDOFF.md').write_text(f'''# Immutable author handoff

AUTHOR FINAL PASS: fresh2/all{v['all_compiled_declarations']},0diag,std3/strictsafe.
Source bodies and author evidence are now immutable, pending nonauthor review.

Source order: SampleCollarRegions, InitialCollarPatch.
Terminal: LashofInitialPatch.exists_initial_collar_patch.
It actually constructs regular F, whole original front, a single original
attaching common N with scaled-h agreement, actual endpoint total H/newh,
whole inner-annulus endpoint match and whole closed inner-disk avoidance of K.
Explicit special W/factorization/normalization inputs and remaining scope are
in REPORT.md, PROOF_NOTES.md and TARGET_AND_PRODUCERS.md.

Formal environment: environment.json, fresh objects: evidence/objects/.
The only old prefix is accepted-objects/, an exact certified per-file read-only
union of three ROOT_ACCEPTED peers. accepted-overlay.json binds every physical
source/cache choice. No current author/development target fallback exists.

verification SHA256: {sha(W/'verification.json')}
native gate SHA256: {sha(W/'evidence/verification.json')}
source freeze SHA256: {sha(W/'SOURCE_FREEZE.json')}
source/object freeze SHA256: {sha(W/'SOURCE_OBJECT_FREEZE.json')}
report SHA256: {sha(W/'REPORT.md')}

FINAL_FREEZE.json excludes itself and the entire independent-review/ subtree.
No remaining-time good-position consumer, general original-germ reduction,
prescribed support, full Lashof B or original Poincare completion is claimed.
''')
(W/'checkpoint.md').write_text('''# Final checkpoint

The actual first-time sample-collar patch task is AUTHOR FINAL PASS and frozen.
All original-input/output interfaces, actual cover/overlap, total regularity,
common attaching germ, same endpoint/newh and whole inner-disk avoidance are
proved. Await nonauthor review/root acceptance. No remaining-time branch or
delta-band helper was started; root owns that continuation. No old/canonical
file was edited. Independent-review/ is excluded from this author freeze.
''')
files = {}
for p in sorted(W.rglob('*')):
    n = p.relative_to(W)
    if n.parts[0] == 'independent-review' or p.name == 'FINAL_FREEZE.json': continue
    if p.is_file() and not p.is_symlink(): files[str(n)] = sha(p)
final = dict(status='AUTHOR_FINAL_FROZEN_PENDING_NONAUTHOR_REVIEW',
    recorded_utc=datetime.now(timezone.utc).isoformat(),mathematical_author='proper_joint_review',
    independent_verification=False,root_acceptance_performed=False,
    sources=freeze['sources'],source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),
    verification_sha256=sha(W/'verification.json'),gate_verification_sha256=sha(W/'evidence/verification.json'),
    report_sha256=sha(W/'REPORT.md'),fresh_whole_sources=2,all_owned=v['all_compiled_declarations'],
    actual_loader_count=v['actual_loader_count'],tracked_hash_count=v['tracked_hash_count'],
    readonly_cache_links=len(links),regular_artifact_count=len(files),files=files,
    fresh_compiler_artifacts=arts,actual_initial_patch_F_and_endpoint_H_newh_proved=True,
    same_whole_front_and_original_attaching_common_germ_proved=True,
    whole_closed_inner_disk_same_K_avoidance_proved=True,
    arbitrary_germ_domain_reduction_proved=False,full_good_position_or_B_proved=False,
    original_poincare_complete=False,canonical_writes=False,old_closure_rebuilt=False,
    excluded_subtrees=['independent-review/'],self_hash_excluded=True)
save('FINAL_FREEZE.json',final)
print(json.dumps(dict(status=final['status'],sources=freeze['sources'],
    all_owned=v['all_compiled_declarations'],loader=v['actual_loader_count'],hashes=v['tracked_hash_count'],
    regular_artifacts=len(files),readonly_cache_links=len(links),
    verification_sha256=sha(W/'verification.json'),native_gate_sha256=sha(W/'evidence/verification.json'),
    report_sha256=sha(W/'REPORT.md'),final_freeze_sha256=sha(W/'FINAL_FREEZE.json')),indent=2),flush=True)
