"""Finalize this nonauthor review only after its exact fresh5 gate has passed."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
W=Path(__file__).resolve().parent;ROOT=W.parents[3]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
write=lambda n,v:(W/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
v=read(W/'evidence/verification.json');assert v['pass']and v['fresh_whole_sources']==5 and v['all_compiled_declarations']==10
sf=read(W/'SOURCE_FREEZE.json')
for d in sf['sources'].values():assert sha(ROOT/d['source'])==d['sha256']
before=read(W/'evidence/hashes-before.json');after=read(W/'evidence/hashes-after.json');assert before==after
for n,h in after.items():assert sha(ROOT/n)==h,('post-gate frozen input drift',n)
fresh=read(W/'evidence/fresh-object-artifacts.json')
for n,h in fresh.items():assert sha(ROOT/n)==h
assert read(W/'evidence/overlay-before.json')==read(W/'evidence/overlay-after.json')
for n,p in read(W/'evidence/overlay-after.json').items():assert str((ROOT/n).resolve())==p
now=datetime.now(timezone.utc).isoformat()
rows=read(W/'evidence/all-compiled-declarations.json')
text=f'''# Actual open-Euclidean4 Theorem C — independent PASS

All five root-authored targets were read in full (270 lines) and independently fresh-compiled with official Lean4.35.0 from an empty target object directory. Every whole source has zero diagnostics. Native ownership census covers exactly10 compiled declarations:8public and2internal/generated,0private. All have only `propext`, `Classical.choice`, `Quot.sound`; own axioms, unsafe/partial declarations and `implemented_by` replacements are rejected. The full frozen source body is unchanged.

The actual endpoint is `LashofCubeExtension.theoremCOpenEuclidean : LashofHandleContract.TheoremCOpenEuclideanInput`. The all-k input is genuinely proved, then supplied to the old conditional adapter. The lower-dimensional induction first constructs real slice extensions; compact-parameter local time and the actual finite interval cover give one finite common spatial neighborhood/support. For a vertex-normalized original family, the genuine base-path extension first normalizes its entire distinguished face, and actual restoration recovers the SAME original family. Parameter-cube transport preserves the whole zero vector. No desired ambient extension, smoothing or C theorem is assumed. Complete proof reading is in [SEMANTIC_REVIEW.md](SEMANTIC_REVIEW.md).

The actual import loader has {v['actual_loader_count']:,} headers, exactly matching the recursive source graph:5fresh targets plus{v['accepted_prerequisite_matches']:,} readonly reused modules, including{v['accepted_research_object_count']} accepted research objects. Every selected old source/main-object pair matches one of the three ROOT_ACCEPTED prerequisite packs. The actual targets are loaded ONLY from this review's fresh object directory. A per-file accepted union prevents partial namespace shadowing; no root/development target fallback is available. All {v['tracked_hash_count']:,} tracked source, selected main-object, research companion, receipt and configuration hashes are unchanged, and all fresh artifacts and union-link physical destinations remain fixed.

The three accepted packs are the joint one-parameter/cube-adapter review, the compact-parameter uniform local-time review and ParametricNormalization. Their109 frozen regular artifacts and exact receipts are checked. We do NOT rebuild old prerequisites, re-audit old declarations or rehash every old native companion artifact: accepted native companion digests are reused through their frozen manifests; the actual old source and selected main objects are rehashed. No default Lake or canonical promotion is performed here. See `INPUT_LOCK.json`, `evidence/accepted-prerequisite-match.json`, `evidence/actual-loader.json` and `evidence/verification.json` for actual paths and measurements.

Role disclosure: the reviewer did not author any of these FIVE targets. The reviewer authored earlier FiniteParameterPasting and CubeParameters/CubicalExtensionInput/TheoremCAdapter prerequisites. Those are reused only through separately ROOT_ACCEPTED nonauthor objects; independence is claimed for this five-target semantic/fresh review, not for original authorship of the entire closure.

A mechanical preflight initially rejected the older ParametricNormalization verification schema because it has explicit `pass=true` but no `status` string. It invoked no Lean and produced no target object. The preserved attempt is `attempts/01-preflight-status-schema/`. The corrected guard still requires explicit `pass` or `pass_result=true`, exact ROOT_ACCEPTED receipts and every bound source/object hash. No mathematical source or accepted evidence was changed.

## C/B scope

This closes the exact displayed NORMALIZED open-Euclidean4 Theorem C contract, with full original cube×time, actual total ambient homeomorphism, common compact support and common original open agreement germ. The current `CubicalIndexOneHandleInput` is a different relative lifting proposition: it requires preservation of the entire prescribed time-zero front plus agreement with a separately supplied attaching-family germ. These five targets contain no proof of that relative consumer. The old contract module only defines that B-side input. See [C_VS_B.md](C_VS_B.md) for the exact signatures and source lines. This is not a claim about failure of the published implication; it identifies the next missing formal consumer.

Full relative B, smoothing/open immersion realization, a proper h-cobordism product and the original Poincare theorem remain outside this batch. Root acceptance is a separate action.

## Frozen source hashes

'''
for m,d in sf['sources'].items():text+=f"- `{m}` ({d['lines']} lines): `{d['sha256']}`\n"
(W/'REPORT.md').write_text(text)
(W/'HANDOFF.md').write_text('''# Handoff

Independent five-source semantic and fresh review is FINAL PASS. No target or old source/cache was edited. The only writable directory is this independent-review.

- `REPORT.md`: exact scope, role disclosure, reuse boundary and preserved failed preflight.
- `SEMANTIC_REVIEW.md`: complete source-level argument for all270 lines.
- `C_VS_B.md`: actual proved C versus still-unproved relative handle B consumer.
- `verification.json`: combined result; `evidence/verification.json`: native fresh5/all10 gate.
- `SOURCE_FREEZE.json`: exact unchanged mathematical source hashes.
- `INPUT_LOCK.json`: ROOT_ACCEPTED receipts and exact old source/object pairs.
- `evidence/objects/`: the five newly compiled review objects.
- `FINAL_REVIEW_FREEZE.json`: all regular review artifacts; accepted symlink cache is excluded as data but every physical destination is recorded and checked.

Do not count the old prerequisite closure as freshly rebuilt or newly nonauthor-reviewed. The reviewer authored some old parameter/adapter sources; only their accepted independent objects were consumed. Root must separately accept this review. This batch proves the exact open-Euclidean4 normalized C contract; it does not prove the B input or final original theorem.
''')
combined=dict(v,status='INDEPENDENT_REVIEW_PASS',complete_semantic_review=True,complete_source_lines_read=270,
 source_defects=[],source_body_edits=False,source_hashes=sf['sources'],
 native_gate_verification_sha256=sha(W/'evidence/verification.json'),
 report_sha256=sha(W/'REPORT.md'),semantic_review_sha256=sha(W/'SEMANTIC_REVIEW.md'),
 C_B_boundary_review_sha256=sha(W/'C_VS_B.md'),
 exact_root_TheoremCOpenEuclideanInput_actually_proved=True,
 CubicalIndexOneHandleInput_proved=False,root_acceptance_performed=False)
write('verification.json',combined)
write('PROGRESS.json',dict(status='INDEPENDENT_FINAL_PASS_ROOT_ACCEPTANCE_PENDING',recorded_utc=now,
 fresh_sources=5,all_owned=10,public=8,internal=2,private=0,complete_semantic_reading=True,
 exact_C_proved=True,B_input_proved=False,source_body_edits=False,
 preserved_mechanical_preflight_failures=1,original_poincare_complete=False))
# Freeze regular files only; the 54k readonly accepted links are bound by exact
# accepted-overlay/overlay-before/after tables rather than copied or counted as fresh.
files={str(p.relative_to(W)):sha(p)for p in sorted(W.rglob('*'))if p.is_file()and not p.is_symlink()
 and p.name!='FINAL_REVIEW_FREEZE.json'and '__pycache__'not in p.parts}
write('FINAL_REVIEW_FREEZE.json',dict(status='FROZEN_INDEPENDENT_REVIEW_PASS_ROOT_ACCEPTANCE_PENDING',
 recorded_utc=now,mathematical_author='root',reviewer_authored_targets=[],prior_authorship_disclosed=True,
 sources=sf['sources'],whole_lines_read=270,fresh_whole_sources=5,all_owned=10,public=8,internal=2,private=0,
 actual_loader_count=v['actual_loader_count'],reused_old_modules=v['accepted_prerequisite_matches'],
 tracked_hash_count=v['tracked_hash_count'],all_hashes_unchanged_after_final_check=True,
 selected_old_source_main_object_pairs_verified=True,old_native_companions_not_rehashed_globally=True,
 regular_artifact_count=len(files),files=files,fresh_compiler_artifacts=fresh,
 verification_sha256=sha(W/'verification.json'),gate_verification_sha256=sha(W/'evidence/verification.json'),
 report_sha256=sha(W/'REPORT.md'),source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),
 exact_TheoremC_input_proved=True,B_input_proved=False,canonical_writes=False,old_closure_rebuilt=False,
 root_acceptance_performed=False,original_poincare_complete=False,self_hash_excluded=True))
print('FINAL',len(files),'regular artifacts',sha(W/'verification.json'),sha(W/'FINAL_REVIEW_FREEZE.json'),flush=True)
