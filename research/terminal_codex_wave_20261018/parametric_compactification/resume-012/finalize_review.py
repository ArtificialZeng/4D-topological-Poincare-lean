"""Freeze this independent review only; never writes any reviewed/prior input."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json

R = Path(__file__).resolve().parent
ROOT = R.parents[3]
A = ROOT / 'research/terminal_codex_wave_20261018/proper_joint_handles/resume-007'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
save = lambda p, v: p.write_text(json.dumps(v, indent=2, ensure_ascii=False) + '\n')
now = datetime.now(timezone.utc).isoformat()
v = json.loads((R / 'evidence/native-verification.json').read_text())
semantic = json.loads((R / 'semantic-review.json').read_text())
assert v['status'] == 'NATIVE_PASS_SEMANTIC_REVIEW_IN_PROGRESS'
assert semantic['source_errors_found'] == [] and semantic['original_supplier_signature_comparison']['exact_match']
f = json.loads((R / 'SOURCE_FREEZE.json').read_text())
for n, h in f['author_frozen_artifacts'].items():
    assert sha(A / n) == h, ('author frozen drift at handoff', n)
assert sha(A / 'final-freeze.json') == f['author_final_freeze_sha256']
assert sha(A / 'verification.json') == f['author_verification_sha256']
before = json.loads((R / 'evidence/hashes-before.json').read_text())
after = json.loads((R / 'evidence/hashes-after.json').read_text())
assert before == after
print('Final read-only lock recheck', len(after), flush=True)
assert all(sha(p) == h for p, h in after.items()), 'locked read-only input changed before handoff'

decl = json.loads((R / 'evidence/all-owned-declarations.json').read_text())
author_decl = json.loads((A / 'evidence/all-compiled-declarations-axioms.json').read_text())
normalize = lambda rows: {d['name']: (d['module'], d['internal'], d['private'], tuple(sorted(d['axioms']))) for d in rows}
assert normalize(decl) == normalize(author_decl), 'measured native declaration inventory differs from author final'
objects = {}
for n in v['fresh_math_modules'] + v['fresh_command_modules']:
    src, obj = A / (n + '.lean'), R / 'objects' / (n + '.olean')
    objects[n] = dict(source=str(src), source_sha256=sha(src), lines=len(src.read_text().splitlines()),
                      object=str(obj), object_sha256=sha(obj),
                      object_is_independent_regular_fresh_output=obj.is_file() and not obj.is_symlink(),
                      author_frozen_object_sha256=sha(A / 'evidence/objects' / (n + '.olean')),
                      independent_and_author_object_bytes_identical=sha(obj) == sha(A / 'evidence/objects' / (n + '.olean')),
                      owned_declarations=v['compiled_counts'][n])
assert all(d['object_is_independent_regular_fresh_output'] for d in objects.values())
native_manifest = R / 'evidence/actual-loader-provenance.json'
header_manifest = R / 'evidence/real-headers.json'
read_lock = {d['source']: d['sha256'] for d in semantic['reference_reads']}
assert all(sha(p) == h for p, h in read_lock.items())
save(R / 'evidence/semantic-reference-source-lock.json', read_lock)
readers = {n: dict(sha256=sha(R / 'evidence' / n), emits_object=False)
           for n in ['prior-loader.input', 'all-owned.input']}
save(R / 'SOURCE_OBJECT_FREEZE.json', dict(recorded_utc=now,
     reviewed_whole_sources_and_fresh_objects=objects,
     independent_native_reader_sources=readers,
     complete_actual_loader_manifest=dict(path=str(native_manifest.relative_to(R)), sha256=sha(native_manifest), module_count=v['actual_native_loader_count']),
     recursive_header_manifest=dict(path=str(header_manifest.relative_to(R)), sha256=sha(header_manifest), module_count=v['recursive_header_count']),
     reused_source_object_pair_count=v['reused_accepted_native_source_object_pairs'],
     reused_cache_manifest=dict(path='evidence/cache-reuse.json', sha256=sha(R / 'evidence/cache-reuse.json')),
     semantic_reference_read_lock=dict(path='evidence/semantic-reference-source-lock.json', sha256=sha(R / 'evidence/semantic-reference-source-lock.json')),
     own_compiled_source_set_exactly_eleven=True, fresh_reference_sources=[],
     old_native_libraries_rebuilt=False, no_author_target_object_fallback=True))
save(R / 'source-sha256.json', f['sources'])
(R / 'source-sha256.txt').write_text(''.join(h + '  ' + str(A / n) + '\n' for n, h in f['sources'].items()))

steering = []
for p in [R / 'STEERING.md', R.parent / 'STEERING.md', A / 'STEERING.md']:
    if p.is_file():
        steering.append(dict(source=str(p), sha256=sha(p), text=p.read_text()))
save(R / 'STEERING_READOFF.json', dict(recorded_utc=now, files=steering,
     interpretation='Latest explicit resume-012 user assignment controls. Parent steering has earlier assignments; author steering confirms equal-value and native-transport limitations. No broader task taken.'))
semantic['status'] = 'PASS_BOUNDED_NATIVE_ROUNDED_PRODUCER'
semantic['native_gate_pass'] = True
semantic['recorded_utc'] = now
save(R / 'semantic-review.json', semantic)

receipt = json.loads((R / 'evidence/accepted-prerequisites.json').read_text())
trace_count = len(receipt['additionally_locked_trace_metadata_without_prior_proof_receipt'])
public = v['public_count']
counts_table = '\n'.join('| `' + n + '` | ' + str(v['compiled_counts'][n]) + ' |' for n in v['fresh_math_modules'] + v['fresh_command_modules'])
byte_equal = sum(x['independent_and_author_object_bytes_identical'] for x in objects.values())
report = f'''Independent nonauthor review: **PASS for the bounded rounded-adjunction and native comparison-family producer.** No mathematical or source defect was found within the frozen claim. The original upper-sublevel crossing is still unproved. This review neither accepts canonical integration nor establishes handle calculus, DET, S2, or the original topological four-dimensional Poincare theorem.

The reviewed directory is `research/terminal_codex_wave_20261018/proper_joint_handles/resume-007`. I authored none of its nine mathematical sources or two command modules. I read the entire HANDOFF, GAP, SIGNATURE_AND_PRODUCERS, final freeze, verification, and all eleven Lean sources ({semantic['source_line_count']} lines). The 62 author-frozen artifacts and all eleven literal source hashes matched initially and at handoff. `SOURCE_FREEZE.json`, `source-sha256.txt`, and `SOURCE_OBJECT_FREEZE.json` give exact hashes and physical paths. The author used Astra Ultra; this independent review used gpt-6.1-sol with maximum reasoning throughout.

The concrete consumer is `Poincare4D.NativeCriticalAttachment.exists_actual_joint_handles_and_native_rounded_attachments` in `ActualNativeRoundedAttachments.lean:19`. It invokes the accepted `Poincare4D.NativeRegularSlabProduct.exists_actual_joint_handles_and_native_regular_slab_products` exactly once and appends `HasJointRoundedAttachments U g f₀ f₁ ℓ` to that supplier's output. It constructs rounded attachments for every actual interior critical point of every supplied original JointFamily and every positive requested width, together with simultaneous compact support geometry. It does not construct a map to the original upper sublevel.

The original witness tuple is preserved literally. Removing the one new rounding conjunct and specializing the predecessor's `M : Type u` to `M : Type` makes the complete conclusion text identical after whitespace removal. I also read the complete predecessor supplier and the new proof. The same U, original capped W, a, b, R, S, K, g, f₀, f₁, ℓ, D, original StepControl statements, properness, compact sublevels, nondegenerate and finite critical sets, boundary noncritical neighborhood, product end germs, regular endpoint levels, separated charts, slab handles, both Morse-half families, all three JointFamily strata, and all field/local-dynamics/complete-dynamics/entire-regular-slab-product outputs are returned unchanged. The original U nonemptiness and U homeomorphic to Euclidean4 are retained. This is the same W with native J = (Euclidean4 model).prod(halfspace1), a five-dimensional capped cylinder. A coordinate linear equivalence to `MorseModel 5` changes the vector coordinates only.

The native reference homeomorphism requires Type0 ambient/model carriers. The terminal supplier explicitly declares `M : Type`, and its documentation says so. This is a genuine restriction relative to the universe-polymorphic predecessor, not a claim of a universe-polymorphic crossing. The compatible puncture chart c and its IsManifold proof hc remain genuine explicit inputs. No Boundaryless instance is introduced for W. The two local instances named chartedCap select the existing open-subtype charted space; the terminal IsManifold instance is the native capped boundary instance. There is no replacement g, replacement W, input desired transport map, or assumed attachment homeomorphism in the terminal theorem.

`NativeRoundingParameters` proves the real scale inequalities by explicit choices. Writing b = min(requested width, ρ²/16), its choices include ε=b/4, r=√b/2, δ=θ=b/20, τ=b/200, inner rounding radius √(2b), transition radius 3ρ/4 and outer smooth radius 7ρ/8. Positivity and every needed strict margin, including 40δ < R₁²−R₀² and the thin-strip inequality, are proved. `NativeRoundingData` refines only the chart's numerical R and ε, using ρ=min(original R, original smoothRadius)/8. It keeps the same center, partial homeomorphism, smoothness data, function and native model. It restricts the inherited normal form and closed-ball source inclusion by the proved radius inequality. All resulting parameters are genuinely supplied for every positive requested width; no geometric conclusion is packaged as an assumed numerical datum.

`JointRoundingSupports.roundingRegion_inside_original_handle` proves an inclusion in the original **complete closed handle**, not just its chart target. For ν=min(original R, original smoothRadius), original handle height is ν²/16 and radius is ν/4. A point in the new closed rounding region has Morse norm at most ν/8. The negative/positive squared norm decomposition gives the two actual `modelHandle` inequalities. The reference `modelHandleMap_range` then supplies a standard handle point mapping to that same model point, and applying the original χ supplies membership in the original closedHandle range. I read the reference range theorem's explicit inverse construction and the definitions of the original height, radius and closedHandle. The argument works at both extreme indices; no 0<k<5 restriction is introduced.

The simultaneous disjointness theorem uses the original InteriorFamily.separated property for full closed-handle ranges and this actual inclusion. Finiteness is the original actual critical set's finiteness, so its union is compact. Avoidance covers both entire original ends and the full unions of old bottom/top closed end boxes. The chart-interior property excludes the native physical boundary using boundary_eq_ends; original chart avoidance excludes the end boxes. No critical-value injectivity or unique-critical-value hypothesis appears. Distinct critical points at the same critical value are allowed. Each point has its own constructed scale; this does not yet produce common simultaneous crossing scales or a single combined rounded function/quotient/homeomorphism.

`NativeRoundedAdjunction` uses the genuine reference `morseHandleAdjunctionEquivRoundedSublevel`, whose type is a Homeomorph despite “Equiv” in its name. It is built by a homeomorphism of lower sublevels with explicit rounding/unrounding inverse identities and continuity, an actual quotient gluing homeomorphism, and proved equality of sublevel sets. The gluing reference constructs its union realization using continuity, a closed-map proof, injectivity and surjectivity. It does not assume the wanted quotient homeomorphism. I read these actual consumed definitions and their restrictions in the physical ported ManifoldHandle source selected by the loader. The separate Morse-chart producer and adjunction charted-space APIs have Boundaryless premises; the used rounding homeomorphism has none.

The attaching map is exactly χ(modelHandleMap hk ε r (attachingInclusion d)); its original g height is c−ε. The full sharp-handle preimage of the original lower sublevel is equivalent to the complete negative-factor boundary equation ‖d.1‖=1, not a selected boundary face. The rounded homeomorphism maps the lower copy by morseCapRoundedLowerRound and the cell by handleRoundEmbedding. These formulas agree on the attaching region by the reference gluing proof. The lower map is the identity outside the actual chart target.

Protection is not only pointwise fixation or a one-sided inclusion. For **every** T⊆protectedEnds, attachment(z)∈T iff z is an original lower-copy point whose original value lies in T. The proof exhausts actual quotient representatives by cell_lower_cover; images of the cell and of modified lower points stay in the chart, hence cannot enter T. The inverse-protected theorem proves original lower-sublevel membership from the outside formula roundedFunction=g+ε and then identifies the actual inverse with the literal lower copy of that same point. The protected set includes both whole physical ends and all old closed end boxes. Neither compactness of the ends nor a caller-supplied inverse certificate is assumed. These are statements about the portions of those sets occurring in the sublevel domains; they do not assert that every end point belongs to a fixed sublevel.

Nonemptiness is genuine at each actual chart. `InteriorRounding.rounded_nonempty` takes the zero point in both factors of StandardHandle, sends its cell class through the constructed attachment, and obtains an actual rounded-sublevel point. It does not invent a nonempty critical stratum when the original critical set is empty. The original cap nonempty witnesses remain separately preserved.

The scalar rounded function is constructed by the reference cutoff formula on the actual chart image and equals g+ε outside the closed rounding region. It is smooth in native J. Its perturbation relative to g+ε has compact topological support, and all its sublevels are compact by closedness and containment in the union of that compact region and an original g sublevel. An actual full-W open neighborhood of both ends is the complement of the compact rounding region. Intersecting it with the original open end collars proves the original bottom/top product formulas for the rounded function and comparison family. These are full ambient W neighborhoods, not merely end-restriction neighborhoods.

The comparison is the explicit smooth family

F_s(x)=(1−s)(roundedFunction(x)−c)+s(g(x)−c−ε).

At s=0 its zero sublevel is the rounded sublevel at c; at s=1 it is the original upper sublevel at c+ε. The proved compact set is the **thin zero strip** |F_s(x)|≤2τ, 0≤s≤1. The function F itself is not asserted compactly supported on W×R. Outside the rounding region F_s=g−c+ε(1−2s). The original lower set g≤c−ε−(r²+δ)/2 is separated from the whole thin strip and has the same endpoint sign. This supplies relative premises for a future transport; it does not itself construct that transport or assert a new flow fixes that set.

Regularity remains conditional in exactly the honest way stated by the author. The interior-family field takes the original-band condition “x=D.p or g is not critical at x throughout [c−a,c+a]”; the end-family field takes original f₀/f₁ regularity throughout that band. These imply comparison-strip native scalar regularity by the actual reference derivative computation and scalar translations of the end restrictions. I read the complete consumed no-critical strip proof: the model calculation is transferred through the genuine chart derivative inverse, while the outside compact region uses the original-band condition and constant-shift derivative identity. The needed numerical slope bound is proved locally. Crucially these antecedents occur inside InteriorRounding fields; neither exists_joint_interior_rounding nor the terminal all-witness supplier requires them as extra inputs. The final choice T is made before and independently of any such proof. Equal critical values therefore remain allowed. One cannot infer those conditional antecedents from the supplied arbitrary JointFamily.

The first missing analytic producer remains native boundary-tangent time-dependent transport for this family. The boundaryless reference `RegularLevel/Isotopy.lean:1703` unit-speed-family field theorem cannot be instantiated with J on W. Its relative sublevel transport at line 2571 also requires Boundaryless and uses boundaryless compact-support completeness/joint suspended flow at lines 2889–2892. I read those actual signatures and proof calls as gap evidence. The accepted autonomous native regular-slab result does not supply this time-dependent suspension transport. Even with isolated-band regularity available, a new native field/transport proof preserving both ends, inverse and joint dependence, and the deep relative set is still needed. General equal-critical-value crossing also needs a combined simultaneous construction; simultaneous support separation alone does not prove it. Author resume-008 is outside this review and was not imported or used.

The independent native gate used the fixed official Lean4.35.0 arm64 toolchain and existing Mathlib. No toolchain, dependency, configuration, canonical source, reference source, author source, or old evidence was edited. The initially empty `resume-012/objects` prefix contains eleven fresh regular olean files. All eleven whole original sources were compiled with explicit -o. There were no newly missing reference modules, and no unaffected native library was rebuilt. The nine mathematical logs are empty. Both original command modules compiled without warnings or errors; their outputs are intentional census text, so this report does not call all logs “zero diagnostics.”

| Whole freshly compiled module | Owned compiled declarations |
|---|---:|
{counts_table}

The independent final stdin reader imports NativeAttachmentAuditCheck and uses `(getEnv).setExporting false`. It checks every constant owned by all eleven modules without filtering private or generated names. It rejects axiom declarations, unsafe, partial and implemented_by declarations, and runs native collectAxioms against exactly propext/Classical.choice/Quot.sound. The measured inventory is {v['all_owned_declaration_count']} mathematical declarations, {public} public declarations, {v['private_count']} private names and {v['internal_count']} internal names (private/internal classifications overlap), and zero declarations owned by either command module. The complete normalized inventory matches the author's frozen 159-name inventory; no count was forced. Fresh object bytes match the author's frozen object bytes for {byte_equal} of eleven objects, independently of the explicit fresh-build/no-fallback evidence.

The recursive source-header inventory and final native findOLean loader both contain {v['actual_native_loader_count']} modules: eleven fresh modules plus {v['reused_accepted_native_source_object_pairs']} reused exact accepted source/physical-object pairs. The author's 7196 count is its earlier math-stage loader, before the two command modules; this independent final loader includes both. No declaration discrepancy results from that two-module difference. All actual loader paths, source hashes, physical object hashes and tracked sidecars are recorded in evidence. For every old pair, source and object bytes also match the author's frozen final provenance. Forty physical selections intentionally differ from the author: they select independent root-accepted peer caches with identical object bytes. The accepted006 `proper_flow_review/resume-002/objects` prefix precedes its accepted005 parent overlay and earlier frozen dependencies. No author003/004/005/006/007/008 object directory or target development fallback loads.

Root receipts for accepted006 and accepted005 bind their verification, reports and final freezes; their frozen regular artifacts were rechecked. Earlier accepted native prerequisites are reused read-only on that exact evidence, not claimed newly proved or newly reviewed here. The actual consumed compatibility sources, including the ported ManifoldHandle path, are recorded literally. {v['tracked_hash_count']} source/native artifact/configuration/evidence hashes agree before and after the gate and again at final handoff. In addition to accepted proof artifacts the runner locks {trace_count} .trace build-metadata files not covered by the prior proof receipt. Their new before/after locks are clearly identified as metadata; they are not presented as accepted proof provenance. The native source/olean/private/server/IR/ilean proof pairs still require exact prior receipt matches.

One independent setup failure is retained under `attempts/setup-001`: the first runner asked the accepted proof receipt to cover an additional Aesop.trace file, stopped before compiling anything, and left an empty object prefix. A preflight showed all 4650 such extra files were .trace metadata. The final runner keeps separate metadata locks without weakening any source/object receipt requirement. The failed setup log, original runner copy, empty directories and failure explanation remain. It is not a source error. The author likewise discloses its earlier failed gate; none of that failed output was used. No target source was repaired or changed.

`verification.json` is the independent bounded PASS, pending root acceptance. `SOURCE_OBJECT_FREEZE.json` binds every reviewed source/fresh object pair and the full 7198-module loader/header manifests. `FINAL_FREEZE.json` binds all controlled review artifacts and raw logs, excluding only the explicitly listed live runtime files and its own self-hash. Root retains acceptance/integration ownership. The bounded node is sound within its stated assumptions and limitations; the original upper-sublevel crossing, simultaneous crossing, full handle calculus, DET, S2 and original Poincare objective remain incomplete.
'''
(R / 'REPORT.md').write_text(report)

verification = dict(v)
verification.update(status='PASS', native_gate_pass=True, independent_mathematical_review_pass=True,
     semantic_review='semantic-review.json', mathematical_source_errors_found=[],
     reviewed_author_directory=str(A), reviewer_authored_targets=[],
     author_final_freeze_sha256=f['author_final_freeze_sha256'],
     author_verification_sha256=f['author_verification_sha256'],
     author_frozen_artifact_count=len(f['author_frozen_artifacts']),
     author_frozen_artifact_hash_mismatches=0,
     whole_new_lean_source_line_count=semantic['source_line_count'],
     original_supplier_conclusion_exact_after_type0_and_new_conjunct_projection=True,
     same_original_W_native_halfspace_g_tuple_controls_and_three_strata=True,
     compatible_puncture_smoothing_c_hc_genuine_explicit_input=True,
     type_zero_restriction_explicit=True, boundaryless_W_assumed=False,
     replacement_g_or_W_used=False, desired_transport_or_attachment_certificate_input=False,
     actual_rounded_adjunction_homeomorphism_proved=True,
     entire_original_attaching_lower_handle_formulas_proved=True,
     protected_subset_preimage_iff_and_actual_inverse_proved=True,
     actual_rounded_target_nonempty_from_handle_zero=True,
     complete_rounding_region_inside_original_closed_handle_proved=True,
     simultaneous_disjoint_compact_regions_avoid_full_original_ends_and_end_boxes=True,
     equal_critical_values_allowed=True, common_simultaneous_crossing_scale_constructed=False,
     native_smooth_comparison_and_compact_thin_strip_proved=True,
     comparison_isolated_original_band_and_end_regularity_remain_conditional=True,
     unique_critical_premise_added_to_full_supplier=False,
     combined_simultaneous_modification_or_quotient_proved=False,
     native_time_dependent_sublevel_transport_proved=False,
     original_upper_sublevel_crossing_proved=False, whole_critical_crossing_proved=False,
     handle_calculus_proved=False, DET_proved=False, global_S2_proved=False,
     original_poincare_theorem_complete=False, root_acceptance_claimed=False,
     canonical_integration_performed=False, subsequent_author008_imported=False,
     fresh_objects_equal_author_count=byte_equal,
     all_native_owned_names_and_axioms_equal_author_final_inventory=True,
     accepted_prerequisite_receipts='evidence/accepted-prerequisites.json',
     additionally_locked_nonproof_trace_metadata_count=trace_count,
     extra_trace_metadata_used_as_prior_proof_evidence=False,
     final_locked_read_only_hash_recheck_pass=True,
     attempts=[dict(path='attempts/setup-001', kind='runner setup receipt-scope failure',
                   target_source_error=False, compiled_sources=0, retained=True)],
     mechanical_infrastructure_provenance=[
         dict(source=str(A / 'verify007.py'), sha256=sha(A / 'verify007.py')),
         dict(source=str(R.parent / 'resume-011/verify.py'), sha256=sha(R.parent / 'resume-011/verify.py'))],
     steering_read_before_handoff='STEERING_READOFF.json',
     source_object_freeze_sha256=sha(R / 'SOURCE_OBJECT_FREEZE.json'),
     report_sha256=sha(R / 'REPORT.md'), recorded_utc=now)
save(R / 'verification.json', verification)
(R / 'HANDOFF.md').write_text(f'''Independent nonauthor bounded PASS for proper_joint_handles/resume-007. Root acceptance is pending. I authored none of its nine mathematical sources or two auditors; all earlier/author/canonical/reference files remain unchanged.

The actual consumer is `Poincare4D.NativeCriticalAttachment.exists_actual_joint_handles_and_native_rounded_attachments`. It preserves the same original W, g, tuple, nonempty cap witnesses, controls, complete ends and all three handle strata; it adds constructed Type0 rounded adjunction homeomorphisms, actual native smooth comparison families and simultaneously disjoint compact rounding regions contained in the original complete closed handles. Complete protected-subset preimages and inverse formulas, exact attaching/lower/handle maps, original end product germs and actual rounded-target nonemptiness are proved. c/hc remains an explicit genuine smoothing input. No BoundarylessW, replacement g, or desired map certificate is assumed.

The isolated original-band and regular-original-end conditions remain conditional fields; they are not added to the all-witness supplier. Equal critical values remain allowed. The rounded target is not yet the original upper sublevel. Native time-dependent comparison transport and a combined simultaneous equal-value crossing are still missing. This batch does not prove critical crossing, handle calculus, DET, S2 or original Poincare. Author008 is not imported.

Fresh official4.35 gate: eleven whole sources (nine mathematical plus both auditors), zero warnings/errors, empty nine math logs; {v['all_owned_declaration_count']} all-owned declarations / {public} public, with {v['private_count']} private and {v['internal_count']} internal names, classifications overlapping. Both auditors own zero declarations. Independent setExporting-false reader rejects own axiom/unsafe/partial/implemented_by and permits std3 only. Final actual loader/header count {v['actual_native_loader_count']}; reused exact accepted source/object pairs {v['reused_accepted_native_source_object_pairs']}; before/after and final hash locks {v['tracked_hash_count']}. No fresh reference rebuilds and no author target/development fallback. Forty old physical selections change to independent accepted peer objects with identical bytes. Accepted006 and accepted005 receipts are revalidated.

Read REPORT.md and verification.json for full semantics and provenance. SOURCE_FREEZE.json and source-sha256.txt pin all author sources; SOURCE_OBJECT_FREEZE.json pins every fresh source/object and full loader/header manifests. FINAL_FREEZE.json inventories every controlled artifact and raw log. The precompile .trace metadata receipt setup failure is retained under attempts/setup-001; no mathematical source failure occurred. STEERING was read at handoff. Root owns all acceptance/integration and next direction.
''')
save(R / 'progress.json', dict(status='complete_pending_root_acceptance',
     milestone='independent_bounded_semantic_and_native_pass_frozen', model='gpt-6.1-sol',
     model_reasoning_effort='max', independent_nonauthor_review=True, reviewer_authored_targets=[],
     write_scope='resume-012 only', fresh_whole_sources=11, mathematical_modules=9,
     all_owned_declarations=v['all_owned_declaration_count'], public_declarations=public,
     native_loader_count=v['actual_native_loader_count'], reused_native_pairs=v['reused_accepted_native_source_object_pairs'],
     tracked_hash_count=v['tracked_hash_count'], source_errors_found=[],
     original_upper_sublevel_crossing_proved=False, original_poincare_theorem_complete=False,
     root_owns_acceptance_and_integration=True, updated_utc=now))
runtime = ['FINAL.txt', 'events.jsonl', 'exit.json', 'finalization.log', 'previous-process.json',
           'process.json', 'stderr.log']
files = {}
for p in sorted(R.rglob('*')):
    if not p.is_file(): continue
    name = str(p.relative_to(R))
    if name == 'FINAL_FREEZE.json' or name in runtime: continue
    assert not p.is_symlink(), ('unexpected own output symlink', name)
    files[name] = dict(sha256=sha(p), bytes=p.stat().st_size)
save(R / 'FINAL_FREEZE.json', dict(status='INDEPENDENT_BOUNDED_PASS_PENDING_ROOT_ACCEPTANCE',
     frozen_files=files, controlled_regular_artifact_count=len(files),
     regular_fresh_module_objects=[str(Path(d['object']).relative_to(R)) for d in objects.values()],
     namespace_overlay_link_count=0, runtime_files_excluded=runtime,
     freeze_self_hash_excluded=True, model='gpt-6.1-sol', model_reasoning_effort='max',
     write_scope='resume-012 only', reviewer_authored_targets=[],
     root_owns_acceptance_and_integration=True, original_upper_sublevel_crossing_proved=False,
     original_poincare_theorem_complete=False, recorded_utc=now))
ff = json.loads((R / 'FINAL_FREEZE.json').read_text())
assert all(sha(R / p) == d['sha256'] for p, d in ff['frozen_files'].items())
print('FROZEN', len(files), 'controlled artifacts', flush=True)
for file in ['REPORT.md', 'verification.json', 'SOURCE_OBJECT_FREEZE.json', 'FINAL_FREEZE.json']:
    print(file, sha(R / file), flush=True)
