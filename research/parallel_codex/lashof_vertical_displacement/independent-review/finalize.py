"""Freeze this nonauthor review after its fresh2/native-all17 gate."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
W=Path(__file__).resolve().parent;ROOT=W.parents[3];A=W.parent
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
write=lambda n,v:(W/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
v=read(W/'evidence/verification.json');assert v['pass']and v['compiled_declarations']==17 and v['fresh_source_count']==2
for d in read(W/'SOURCE_FREEZE.json')['sources'].values():assert sha(d['path'])==d['sha256']
b=read(W/'evidence/hashes-before.json');a=read(W/'evidence/hashes-after.json');assert b==a
for n,h in a.items():assert sha(n)==h,('post-gate frozen input drift',n)
fresh=read(W/'evidence/fresh-object-artifacts.json');assert len(fresh)==2
for n,h in fresh.items():assert sha(n)==h
rows=read(W/'evidence/compiled-declarations.json');assert len(rows)==17
sf=read(W/'SOURCE_FREEZE.json');authorlock=read(W/'AUTHOR_INPUT_LOCK.json');now=datetime.now(timezone.utc).isoformat()
report=f'''# Vertical displacement — independent FINAL PASS

Both supported_avoidance-authored mathematical sources were read completely (147 lines), together with the immutable author REPORT/HANDOFF/source record and the original Lashof printed317 scan. No mathematical issue was found. The reviewer did not author either target. This is a nonauthor review of these two sources; unchanged native mathematics is reused, not re-reviewed or rebuilt. Full argument review is in [SEMANTIC_REVIEW.md](SEMANTIC_REVIEW.md).

Official Lean4.35.0 independently fresh-compiles both WHOLE sources into an initially empty own object directory, with zero diagnostics and no author/development target fallback. Native ownership audit includes EVERY17 compiled declarations:12public and5internal/generated,0private (2+15 by module). All pass recursive collectAxioms with only propext/Classical.choice/Quot.sound and strict rejection of own axioms, unsafe/partial and implemented_by. No category was filtered. Reader probes run on stdin and produce no audit object. The only fresh artifacts are the two actual target objects.

## Actual mathematical production

The compact-escape theorem constructs the positive scalar d=(R+S+1)/||v|| from actual finite norm bounds on C,D and v≠0. A supposed intersection would force R+S+1≤R+S. Thus one actual displacement uniformly avoids the ENTIRE compact target. Neither desired avoidance nor finite-dimensionality/completeness is an input.

The literal map (t,a,y)↦(t,a,y+tχ(a)d v) and its actual subtracting inverse form a whole-product homeomorphism; both joint continuities, time/base preservation and whole time-zero identity are proved. χ=0 fixes the entire corresponding fiber at EVERY time. The endpoint theorem projects the entire actual compact K to snd''K and constructs d there, yielding escape of every point of L×C from K when χ=1 on L. The protected R×F is fixed at every time when χ=0 on R. No compactness/closedness of L or R, separation of A, or range bound for χ is silently assumed.

The actual transferred map is E⁻¹ q E for E=id_I×(id_A×e), with e:B≃F an explicitly given genuine direction coordinate. Its full ± formulas and inverse are real, not a domain certificate. The final theorem forms actual compact images through e and id_A×e, invokes the preceding construction and transports avoidance back. The coordinate homeomorphism, nonzero direction and cutoff remain legitimate geometry for the downstream actual-chart consumer; endpoint avoidance and the wanted isotopy are NOT caller inputs.

This has honest nonempty nonconstant applications: the singleton obstacle at0 on F=R with v=1 and χ=1 is displaced away by actual d>0. This example is semantic interpretation of the proved formulas, not a newly compiled example theorem.

## Exact scope / remaining geometry

There is NO compact-support conclusion. Indeed the translation can act on every point of a noncompact vertical fiber. It also does not produce a direction coordinate or cutoff for arbitrary geometric sets. A physical closed-box frontier extension, the complete printed317 squeeze with its prescribed fixed regions, full good position and relative handle B remain downstream. This is the actual translation/conjugation ingredient, not those completed consumers, smoothing or Poincare.

## Native reuse / frozen evidence

The actual loader has {v['actual_header_count']:,} headers and exactly equals the recursive source graph:2fresh plus{v['readonly_prerequisite_count']:,} readonly native Mathlib/package/toolchain modules. No research, canonical Poincare or DifferentialGeometry module is loaded. Every old source/main physical object pair matches accepted independent peer provenance. Native cache families are additionally hashed in their CURRENT selected paths before/after, without claiming a full old rebuild or new old-declaration audit. The configured unused/nonexistent Cli prefix is explicitly removed/recorded. The actual target names are only loaded from this review's own new object prefix.

All {v['tracked_hash_count']:,} source/cache-family/tool/configuration/control hashes are unchanged, including the author's {authorlock['author_regular_artifact_count']} frozen regular artifacts. A final read-only recheck confirms those hashes and both fresh target artifacts. All mathematical source hashes equal the original freeze. There was no failed Lean stage or retry in this independent gate. No default Lake, canonical integration, root-state or old-cache mutation occurred.

Evidence is `evidence/verification.json`, `evidence/compiled-declarations.json`, `evidence/actual-loader.json`, `evidence/exact-accepted-reuse.json`, `evidence/readonly-cache.json` and `FINAL_REVIEW_FREEZE.json`. Root acceptance is separate.

## Frozen target sources

'''
for m,d in sf['sources'].items():report+=f"- `{m}`: `{d['sha256']}`\n"
(W/'REPORT.md').write_text(report)
(W/'HANDOFF.md').write_text('''# Independent handoff

FINAL PASS: full147-line semantic reading, official435 fresh2/all17, zero diagnostics, standard3/strict safety, no author target fallback. Exactly two independent objects are in `evidence/objects`; configuration is `evidence/environment.json`. Old source/main objects match accepted peer provenance; actual loaded closure is native Mathlib/package/toolchain only, with no research/canonical/reference theorem import.

`REPORT.md` records the actual d/translation/conjugation production and remaining geometric inputs. `SEMANTIC_REVIEW.md` gives the full statement/proof audit. `verification.json` combines semantic and native results; `evidence/verification.json` is the exact fresh native gate. `AUTHOR_INPUT_LOCK.json` and `FINAL_REVIEW_FREEZE.json` bind original/final artifacts. Root must separately accept this review before dependent consumers treat the object prefix as accepted.

No compact support, physical frontier extension, full squeeze/good-position/B/smoothing/Poincare claim. All author sources/evidence and old caches remain untouched. Stop after this handoff.
''')
combined=dict(v,status='INDEPENDENT_REVIEW_PASS',complete_semantic_review=True,complete_source_lines_read=147,
 mathematical_author='supported_avoidance',reviewer_authored_targets=[],source_defects=[],source_body_edits=False,
 author_freeze_sha256=sha(A/'FINAL_ARTIFACT_FREEZE.json'),author_final_inputs_sha256=sha(W/'AUTHOR_INPUT_LOCK.json'),
 native_gate_verification_sha256=sha(W/'evidence/verification.json'),report_sha256=sha(W/'REPORT.md'),
 semantic_review_sha256=sha(W/'SEMANTIC_REVIEW.md'),actual_uniform_displacement_produced=True,
 actual_whole_product_homeomorphism_and_inverse=True,actual_coordinate_conjugation=True,
 compact_support_claimed=False,full_geometric_squeeze_claimed=False,root_acceptance_performed=False)
write('verification.json',combined)
write('PROGRESS.json',dict(status='INDEPENDENT_FINAL_PASS_ROOT_ACCEPTANCE_PENDING',recorded_utc=now,
 fresh_sources=2,all_owned=17,public=12,internal=5,private=0,complete_semantic_reading=True,
 compact_support=False,full_geometric_squeeze=False,B_proved=False,source_body_edits=False,
 original_poincare_complete=False))
files={str(p.relative_to(W)):sha(p)for p in sorted(W.rglob('*'))if p.is_file()and not p.is_symlink()
 and p.name!='FINAL_REVIEW_FREEZE.json'and '__pycache__'not in p.parts}
write('FINAL_REVIEW_FREEZE.json',dict(status='FROZEN_INDEPENDENT_REVIEW_PASS_ROOT_ACCEPTANCE_PENDING',
 recorded_utc=now,mathematical_author='supported_avoidance',reviewer_authored_targets=[],sources=sf['sources'],
 whole_lines_read=147,fresh_whole_sources=2,all_owned=17,public=12,internal=5,private=0,
 actual_loader_count=v['actual_header_count'],reused_old_modules=v['readonly_prerequisite_count'],
 old_research_modules_loaded=0,old_canonical_modules_loaded=0,reference_library_modules_loaded=0,
 tracked_hash_count=v['tracked_hash_count'],all_hashes_unchanged_after_final_check=True,
 regular_artifact_count=len(files),files=files,fresh_compiler_artifacts=fresh,
 verification_sha256=sha(W/'verification.json'),gate_verification_sha256=sha(W/'evidence/verification.json'),
 report_sha256=sha(W/'REPORT.md'),author_final_freeze_sha256=sha(A/'FINAL_ARTIFACT_FREEZE.json'),
 actual_uniform_compact_escape=True,actual_family_and_coordinate_conjugation=True,
 compact_support=False,full_geometric_squeeze=False,B_proved=False,canonical_writes=False,
 old_closure_rebuilt=False,root_acceptance_performed=False,original_poincare_complete=False,self_hash_excluded=True))
print('FINAL',len(files),'regular artifacts',sha(W/'verification.json'),sha(W/'FINAL_REVIEW_FREEZE.json'),flush=True)
