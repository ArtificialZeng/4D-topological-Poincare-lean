"""Freeze this author result after its actual fresh/all-owned gate has passed.
Never writes the mathematical sources or any prior artifact.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json
W = Path(__file__).resolve().parent; ROOT = W.parents[2]
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
save = lambda n,d: (W/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
assert not (W/'FINAL_FREEZE.json').exists()
v = read(W/'evidence/verification.json')
assert v['pass'] and v['author_verification'] and not v['independent_verification']
assert v['fresh_whole_sources'] == 2 and v['whole_source_zero_diagnostics']
assert v['hashes_unchanged'] and v['fresh_artifacts_unchanged']
assert v['all_owned_private_generated_audited']
freeze = read(W/'SOURCE_FREEZE.json'); lock = read(W/'INPUT_LOCK.json')
before = read(W/'evidence/hashes-before.json'); after = read(W/'evidence/hashes-after.json')
assert before == after
for m,d in freeze['sources'].items(): assert sha(ROOT/d['source']) == d['sha256']
for n,h in {**lock['control_files'],**lock['frozen_artifacts']}.items():
    assert sha(ROOT/n) == h, ('final accepted control drift',n)
artifacts = read(W/'evidence/fresh-object-artifacts.json')
for n,h in artifacts.items(): assert sha(ROOT/n) == h
rows = read(W/'evidence/all-compiled-declarations.json')
assert len(rows) == v['all_compiled_declarations']
save('SOURCE_OBJECT_FREEZE.json',dict(status='AUTHOR_FRESH2_SOURCE_AND_OBJECTS_FROZEN',
    sources=freeze['sources'],artifacts=artifacts,
    source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),
    native_gate_verification_sha256=sha(W/'evidence/verification.json'),
    independent_verification=False,root_acceptance_performed=False))
report = f'''# Retained-witness initial collar family — AUTHOR FINAL PASS

The two complete new sources, {sum(d['lines'] for d in freeze['sources'].values())} lines,
fresh-compile under official Lean4.35.0 with zero diagnostics. The actual native
ownership census finds {v['all_compiled_declarations']} declarations:
{v['public_count']} public, {v['private_count']} private and
{v['generated_nonprivate_count']} generated nonprivate. Every owned declaration,
including any private/generated declarations, is checked with exporting false,
actual module ownership and collectAxioms. Own axioms, unsafe, partial and
implemented_by are rejected; only propext, Classical.choice and Quot.sound are
allowed. This is AUTHOR verification, not an independent review or root acceptance.

The terminal takes the original h4/k/Ω/W/D₂/h/C data, with compact closure D₂⊂W,
fiber injectivity, all values in Ω and only h((0,0),x)=x normalization. It takes
no B, J, ε or desired-overlap certificate. It genuinely calls the proved
cubical_extension at the ORIGINAL time-zero slice, producing B and open Nb
containing closure D₂ inside W. It then calls the accepted actual
relative-support uniform producer with N₀=D₂ and retains its real compact
T⊂D₂. An actual metric time ball gives ε=min(d/2,1)>0 and the continuous
r(t)=ε*t into the actual local V. Pullback gives a family of actual Ω
homeomorphisms on the WHOLE unit interval, jointly continuous in both directions.
The SAME compact S supports both directions, J(0,0)=id, and the SAME common
N containing C lies in D₂ and has J(q,t)=h(q,ε*t). The SAME T gives J(q,t)=J(q,0)
on whole Ω\\T. The actual whole Nb has J(q,0)=h(q,0). Exact statements and
construction are in TARGET_AND_PRODUCERS.md and PROOF_NOTES.md.

The loader has {v['actual_loader_count']} actual modules: two fresh targets and
{v['accepted_prerequisite_matches']} exact accepted reused modules, including
{v['accepted_research_object_count']} old research objects. Recursive native
source headers exactly match this loader. All actual old source/main-object
pairs and full existing selected cache families match the ROOT_ACCEPTED old J2
peer, with the fullC5/uniform015 frozen provenance. All
{v['tracked_hash_count']} tracked source/cache/tool/control hashes and fresh
compiler artifacts remain unchanged across the gate. The {v['accepted_peer_frozen_artifacts_checked']}
accepted frozen regular artifacts are checked. Unlike the preceding peer's
bounded main-object rehash, this gate rehashes selected native companion
families against their accepted manifest digests too. Earlier mathematical
closures are not rebuilt or newly all-declaration-audited. There is no current
target author/development fallback. Prior authorship of the old J2 sources is
explicitly disclosed; only their independently ROOT_ACCEPTED objects are reused.

Both sources passed on the first development whole-source attempt; the formal
fresh2/native gate required no mathematical repair. Complete actual compiler
logs and native readers are retained in evidence/. No canonical integration or
default Lake build is claimed. Old sources and evidence stayed read-only.

This does not assert identity outside T: it asserts time stationarity relative
to J(q,0). Identity in both directions holds outside the constructed compact S,
whose inclusion in a preassigned U₁ is not proved. Nb\\T is not assumed fixed
by the separate vertical q. A genuine initial collar patch still requires the
actual geometric protection bands and open-cover proof. No patch, global
good-position, full Lashof B, smoothing, S² result or original Poincare
completion is claimed. No publication or novelty claim is made.

Evidence: evidence/verification.json, evidence/all-compiled-declarations.json,
evidence/actual-loader.json, INPUT_LOCK.json, SOURCE_FREEZE.json and
SOURCE_OBJECT_FREEZE.json. The final freeze excludes the entire independent-review/
subtree so an independent reviewer can work without changing this author receipt.
'''
(W/'REPORT.md').write_text(report)
combined = dict(v)
combined.update(status='AUTHOR_FINAL_PASS_RETAINED_WITNESSES_AND_WHOLE_I_RESCALE',
    complete_source_lines=sum(d['lines'] for d in freeze['sources'].values()),
    source_hashes={m:d['sha256'] for m,d in freeze['sources'].items()},
    native_gate_verification_sha256=sha(W/'evidence/verification.json'),
    source_object_freeze_sha256=sha(W/'SOURCE_OBJECT_FREEZE.json'),
    report_sha256=sha(W/'REPORT.md'),actual_cubical_extension_used=True,
    old_weak_terminal_imported=False,prior_author_role_disclosed=True,
    future_initial_collar_patch_constructed=False,
    q_fixed_on_Nb_minus_T_assumed=False)
save('verification.json',combined)
(W/'HANDOFF.md').write_text(f'''# Immutable author handoff

AUTHOR FINAL PASS: fresh2/all{v['all_compiled_declarations']}, zero diagnostics,
strict safety and only std3. Mathematical sources and author evidence are now
frozen. This is pending independent review and root acceptance.

The exported actual-data terminal is
LashofInitialCollar.exists_initial_collar_extension. It returns retained T/Nb,
positive ε, continuous literal ε*t into local V, and actual whole-I J with
original h(q,ε*t) agreement on common N, joint inverse, compact support and
relative stationarity off the same T. See TARGET_AND_PRODUCERS.md and REPORT.md.

Source modules: InitialTimeRescale, InitialCollarExtension.
Exact author environment: environment.json; fresh objects: evidence/objects/.
The only old paths are ROOT_ACCEPTED old J2 peer objects and its exact accepted
union. This author's development objects are not a formal prerequisite.

verification SHA256: {sha(W/'verification.json')}
native gate SHA256: {sha(W/'evidence/verification.json')}
source freeze SHA256: {sha(W/'SOURCE_FREEZE.json')}
source/object freeze SHA256: {sha(W/'SOURCE_OBJECT_FREEZE.json')}
report SHA256: {sha(W/'REPORT.md')}

FINAL_FREEZE.json freezes every author regular artifact except itself and the
whole independent-review/ subtree. No old proof/cache/canonical source changed.
Full regular initial collar gluing, prescribed U₁ support, full good-position,
Lashof B and original Poincare completion remain unproved here.
''')
(W/'checkpoint.md').write_text('''# Final checkpoint

The sole assigned strong-J task is AUTHOR FINAL PASS. Both mathematical bodies
are frozen. Actual fresh/all-owned evidence and exact accepted reuse are final.
No mathematical source failed the development or final compiler gate. No old
file was edited. Await nonauthor review/root acceptance. Root's proposed next
sample-collar F/new-h consumer is a separate pending task; no extra source,
q-fixed overlap hypothesis or weak helper branch has been started here.
''')
files = {}
for p in sorted(W.rglob('*')):
    local = p.relative_to(W)
    if local.parts[0] == 'independent-review' or p.name == 'FINAL_FREEZE.json': continue
    if p.is_file() and not p.is_symlink(): files[str(local)] = sha(p)
final = dict(status='AUTHOR_FINAL_FROZEN_PENDING_INDEPENDENT_REVIEW',
    recorded_utc=datetime.now(timezone.utc).isoformat(),mathematical_author='proper_joint_review',
    independent_verification=False,root_acceptance_performed=False,
    sources=freeze['sources'],source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),
    verification_sha256=sha(W/'verification.json'),
    gate_verification_sha256=sha(W/'evidence/verification.json'),report_sha256=sha(W/'REPORT.md'),
    fresh_whole_sources=2,all_owned=v['all_compiled_declarations'],
    actual_loader_count=v['actual_loader_count'],tracked_hash_count=v['tracked_hash_count'],
    regular_artifact_count=len(files),files=files,fresh_compiler_artifacts=artifacts,
    retained_actual_T_Nb_proved=True,actual_positive_linear_time_rescale_proved=True,
    whole_I_actual_original_h_consumer_proved=True,prescribed_U1_support_proved=False,
    initial_collar_patch_proved=False,good_position_or_B_proved=False,
    original_poincare_complete=False,canonical_writes=False,old_closure_rebuilt=False,
    excluded_subtrees=['independent-review/'],self_hash_excluded=True)
save('FINAL_FREEZE.json',final)
print(json.dumps(dict(status=final['status'],sources=freeze['sources'],
    all_owned=v['all_compiled_declarations'],loader=v['actual_loader_count'],
    hashes=v['tracked_hash_count'],regular_artifacts=len(files),
    verification_sha256=sha(W/'verification.json'),native_gate_sha256=sha(W/'evidence/verification.json'),
    report_sha256=sha(W/'REPORT.md'),final_freeze_sha256=sha(W/'FINAL_FREEZE.json')),indent=2),flush=True)
