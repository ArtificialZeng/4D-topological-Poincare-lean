"""Finalize only resume-013 after independent semantic and native review."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json
R = Path(__file__).resolve().parent; ROOT = R.parents[3]
A = ROOT / 'research/parallel_codex/edwards_kirby_expanded_derived_chart'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
save = lambda p, x: p.write_text(json.dumps(x, indent=2, ensure_ascii=False) + '\n')
now = datetime.now(timezone.utc).isoformat()
v = json.loads((R / 'evidence/native-verification.json').read_text())
s = json.loads((R / 'semantic-review.json').read_text())
f = json.loads((R / 'SOURCE_FREEZE.json').read_text())
assert s['source_defects_found'] == [] and s['all44_whole_sources_read']
assert v['status'] == 'NATIVE_PASS_SEMANTIC_REVIEW_IN_PROGRESS'
assert sha(A / 'FINAL_FREEZE.json') == f['author_final_freeze_sha256']
assert sha(A / 'evidence/verification.json') == f['author_verification_sha256']
ff = json.loads((A / 'FINAL_FREEZE.json').read_text())
for n, h in ff['files'].items(): assert sha(A / n) == (h['sha256'] if isinstance(h, dict) else h)
before = json.loads((R / 'evidence/hashes-before.json').read_text())
after = json.loads((R / 'evidence/hashes-after.json').read_text()); assert before == after
print('Final read-only lock recheck', len(after), flush=True)
assert all(sha(ROOT / n) == h for n, h in after.items()), 'read-only input changed before final handoff'
decl = json.loads((R / 'evidence/compiled-declarations.json').read_text())
author_decl = json.loads((A / 'evidence/compiled-declarations.json').read_text())
norm = lambda rows: {d['name']: (d['module'], d['internal'], d['private'], tuple(sorted(d['axioms']))) for d in rows}
assert norm(decl) == norm(author_decl), 'measured full owner inventory differs from frozen author'
old_decl = json.loads((R.parent / 'resume-011/evidence/compiled-declarations.json').read_text())
old_names = set(f['accepted_prior_task_modules'] + f['accepted_reference_modules'])
assert norm([d for d in decl if d['module'] in old_names]) == norm(old_decl)
objects = {}
for n, d in f['sources'].items():
    p = Path(d['source']); obj = R / 'objects' / Path(*n.split('.')).with_suffix('.olean')
    auobj = A / 'evidence/objects' / Path(*n.split('.')).with_suffix('.olean')
    assert obj.is_file() and not obj.is_symlink() and sha(p) == d['sha256']
    objects[n] = dict(**d, object=str(obj), object_sha256=sha(obj),
        author_frozen_object_sha256=sha(auobj), object_bytes_equal_author=sha(obj) == sha(auobj),
        fresh_regular_output=True, all_owned_declarations=v['compiled_counts'][n])
loaded = json.loads((R / 'evidence/actual-loader.json').read_text())
headers = json.loads((R / 'evidence/real-headers.json').read_text())
full_loader = {n: dict(**d, source=str(ROOT / headers[n]), source_sha256=sha(ROOT / headers[n])) for n, d in loaded.items()}
save(R / 'evidence/actual-loader-provenance.json', full_loader)
source_locks = {d['source']: d['sha256'] for d in s['additional_reference_reads'] + s['primary_page_images_read']}
assert all(sha(p) == h for p, h in source_locks.items())
save(R / 'evidence/semantic-reference-lock.json', source_locks)
links = json.loads((R / 'evidence/namespace-overlay.json').read_text())
for n, d in links.items():
    p = R / n
    assert p.is_symlink() and str(p.readlink()) == d['target'] and sha(p) == d['sha256']
save(R / 'SOURCE_OBJECT_FREEZE.json', dict(recorded_utc=now,
    whole_fresh_source_object_pairs=objects,
    categories=dict(new_modules=f['new_task_modules'], previously_accepted_task_modules=f['accepted_prior_task_modules'],
                    previously_accepted_reference_modules=f['accepted_reference_modules'], uniform_frozen_model=f['uniform_model_modules']),
    all_owned_count=v['all_compiled_declaration_count'], new_owned_count=v['new_task_all_compiled_count'],
    whole_loader_manifest=dict(path='evidence/actual-loader-provenance.json', sha256=sha(R / 'evidence/actual-loader-provenance.json'), modules=len(loaded)),
    native_reuse_manifest=dict(path='evidence/cache-reuse.json', sha256=sha(R / 'evidence/cache-reuse.json'), modules=v['reused_native_count']),
    recursive_header_manifest=dict(path='evidence/real-headers.json', sha256=sha(R / 'evidence/real-headers.json'), modules=len(headers)),
    native_cache_links=dict(path='evidence/namespace-overlay.json', sha256=sha(R / 'evidence/namespace-overlay.json'), count=len(links)),
    audit_inputs={n: dict(sha256=sha(R / 'evidence' / n), reader_emits_no_object=True) for n in ['prior-loader.input', 'all-owned.input']},
    no_author_or_development_target_fallback=True, all_prior_sources_recompiled=True,
    old_native_library_rebuilt=False, root_acceptance_claimed=False))
save(R / 'source-sha256.json', {n: dict(source=d['source'], sha256=d['sha256']) for n, d in objects.items()})
(R / 'source-sha256.txt').write_text(''.join(d['sha256'] + '  ' + d['source'] + '\n' for d in objects.values()))
steering = []
for p in [R / 'STEERING.md', R.parent / 'STEERING.md', A / 'STEERING.md']:
    if p.is_file(): steering.append(dict(source=str(p), sha256=sha(p), text=p.read_text()))
save(R / 'STEERING_READOFF.json', dict(recorded_utc=now, files=steering,
    interpretation='Continue only the bounded nonauthor resume-013 chart review; no canonical writes or route changes.'))
s.update(status='PASS_BOUNDED_ACTUAL_EXPANDED_DERIVED_CHART', native_gate_pass=True, recorded_utc=now)
save(R / 'semantic-review.json', s)
byte_equal = sum(d['object_bytes_equal_author'] for d in objects.values())
table = '\n'.join('| `' + n + '` | ' + str(f['sources'][n]['lines']) + ' | ' + str(v['compiled_counts'][n]) + ' |' for n in f['new_task_modules'])
report = f'''Independent nonauthor review: **PASS for the bounded actual all-index expanded derived-chart producer.** No mathematical or source defect was found in its stated scope. Root acceptance and integration remain separate. The batch does not construct the finite patch from arbitrary C/D/V data, compose the finite deformations, triangulate arbitrary topological four-manifolds, establish global E-K/S2 or smoothing, or complete the original topological four-dimensional Poincare formalization.

The frozen author directory is `research/parallel_codex/edwards_kirby_expanded_derived_chart`. I authored none of its 23 new proof sources or the prior inputs reviewed here. I read all 23 whole new sources (2,368 lines), reread all 20 precise ROOT_ACCEPTED review011 sources (2,824 lines: fourteen task and six unchanged reference sources), and read the exact 274-line frozen RectangularHandleGeometry model. All 44 whole source bodies, 5,466 lines in total, were freshly compiled in this independent gate. Every source hash matches the author's final SOURCE_FREEZE. The author finished HANDOFF/REPORT/FINAL_FREEZE before this review result. Its final manifest has 139 regular artifacts; all were checked unchanged, not inferred from a draft claim.

Author FINAL_FREEZE SHA256 is `{f['author_final_freeze_sha256']}`; author verification SHA256 is `{f['author_verification_sha256']}`; author SOURCE_FREEZE SHA256 is `{f['author_source_freeze_sha256']}`. The precise prior20 match my accepted review011 source freeze and its root receipt, verification, report and final freeze. Those prior sources are read-only and freshly rebuilt here. RectangularHandleGeometry SHA256 is `bb3a08867419d8dd54a044d0874e3e82e6da38eabbcb9d1a9d25ae6583d5b439`, exactly the uniform15 frozen source. Its 64 declarations are independently checked in this review; the other fourteen uniform-consumer sources and their separate periodic012 review are not imported or implicitly accepted.

The concrete terminal is `EdwardsKirbyExpandedDerivedChart.exists_physical_protected_chart` in `PhysicalProtectedChart.lean:20`. Inputs are the actual finite geometric complex K in a normed real ambient space E of finrank4, the actual combinatorial-manifold-with-boundary4 predicate, an actual interior face s of cardinality k+1 for k in Fin5, the original open U, original open V, original closed D0, and the real finite-patch conditions A⊆U, Disjoint A D0 and lowerTrace⊆V, where A is the SAME derivedNeighborhoodCell K s. F is an actual subset of K.faces with no member containing s, and the protected Dp is contained in D0∪faceCarrier K F. No chart, pair homeomorphism, collar, unbounded-factor equivalence, extension, or wanted deformation certificate is a terminal input.

These geometric premises are explicit and necessary for this bounded application. In particular A∩D0⊆lowerTrace is not substituted for Disjoint A D0. A closed ambient D0 could otherwise approach the lower trace from outside A. The separate actual_cell_disjoint_of_property_three lemma derives Disjoint A D0 when finite selection supplies A⊆closure(R\\L) and original E-K property(3). That cell-in-gap premise, the original finite cover and incidence data, and finite deformation composition are not proved by this batch. The ambient whole complex K need not lie in U. The separate old invariant Dp⊆V used by the uniform deformation consumer is not asserted for an arbitrary V by the geometry theorem.

I inspected the provided primary images of E-K printed pp71–72. They distinguish the original closed D_i separation from the old lower-face carrier geometry. The conditional finite-patch scope in these sources respects that distinction. The actual chart/protection construction is more than the earlier closed pair, but it is not a proof of every global finite-selection step on those pages.

AllIndexFactors constructs the actual lower and upper PL-ball factors for every applicable dimension from actual lower/upper links. For k=1,2,3, the lower link is the barycentric subdivision of the boundary of the actual original simplex s, and the upper link is recognized as a PL sphere from the genuine interior-face hypothesis. The dimensions are k−1 and 3−k with the required strict bounds explicit. Cone/dual-cell recognition then produces the actual k and 4−k ball factors. I checked the consumed native BoundaryFaces, StdSimplexCone, BoundaryOfBall and ConeSphereBoundary APIs and their proof restrictions: they transport whole combinatorial boundaries, do not require an ambient boundaryless finite manifold, and do not accept the wanted pair/collar as a premise.

AllIndexDerivedPair proves a genuine TOPOLOGICAL round closed pair for k=0,1,2,3,4 with the entire sphere×disk image exactly equal to the SAME lowerTrace. For k=0, cardinality1 makes the proper nonempty lower-face trace empty, RoundDisk0 is a singleton, and its unit sphere is empty. For k=4, the actual manifold face-cardinality bound proves maximality, the accepted maximal interior pair supplies the complete boundary, and the free RoundDisk0 is a singleton. Neither endpoint is incorrectly processed by a positive-dimensional cone-sphere theorem. The actual lower/upper factor parameters are also supplied separately at both endpoints; zero-cone singleton and empty-base statements are proved. The native normed-simplex-ball API has no positive-dimension premise, and its complete sphere iff is used to pass between genuine Euclidean disks and native sup-norm coordinate disks. The larger all-index PL-product predicate from the preceding batch remains unproved and unused; the rational product homeomorphism is not relabeled PL.

PositiveCenterGeometry proves positiveCenter L v = the actual openStar L v, with positive center coordinate, not the stronger old maximum-coordinate condition. A positive coordinate forces v into every actual simplex containing the point; conversely an actual carrier open simplex in the open star contains v with positive weight. I read the native openStar definition, which is space minus the union of faces avoiding v. No ambient openness in arbitrary higher-dimensional E is silently inferred from this equality.

ActualOpenProduct uses the exact original lower/upper cones and the accepted actual barycentric mass/moment projections. The normalized projections have positive mass and land in their actual positive-center cone regions. Lower and upper masses add to 1 plus the center coordinate. The forward map is the same original rational ambient-vector recombination

(a+b−ab)⁻¹ • (b•y+a•z−ab•v).

The proof constructs nonnegative barycentric weights with sum1 and the correct moment, proves the positive denominator, and gives every coordinate identity. The exact two projection/recombination inverse identities are proved by those identities and the actual cone union/intersection flag structure. OpenProductHomeomorph proves both continuous directions on the entire positive-center regions. It agrees literally with the accepted closed actualProductHomeomorph on the two old factors. Exact original-cell and WHOLE lowerTrace membership are proved; no trace component or selected center is substituted.

OtherCoordinateMaximum uses the finite maximum of all noncenter barycentric coordinates together with zero, so singleton and empty-block cases are valid. Dual-factor membership is exactly maximum≤center, and the ENTIRE actual base is exactly maximum=center within positiveCenter. RadialCoordinates constructs the affine weights for centered scaling even with scale greater than1; nonnegativity of the new center is a real proved condition. Thus the radial extension is checked in an actual original simplex, not assumed to stay in a cone.

For each produced boundary-marked disk parameter f, UnboundedFactorMap defines y=f(unitClamp u), R=max(1,‖u‖), a=the actual center coordinate of y, and extends by v+[R/(a+R(1−a))]•(y−v). The denominator is strictly positive, the new center is a/[a+R(1−a)]>0, and continuity is proved, including the unit seam. On the entire unit disk the extension is literally f. Outside it, the actual maximum/center ratio equals ‖u‖. UnboundedFactorInjective recovers norm, scale and unitClamp from equal images and then recovers u. UnboundedFactorSurjective normalizes EVERY positive-center point outside the dual factor onto the complete actual base using d=1−center+maximum, y=v+d⁻¹•(x−v); the produced boundary-marked disk inverse and explicit multiplier maximum/center yield an actual preimage. The inside case uses f.symm. These are genuine bijectivity proofs, not a supplied desired equivalence. AllFactorParametrizations supplies every needed f from K and s, including the zero factors.

EuclideanProductChart combines these continuous bijections with the actual whole open-product homeomorphism. productParam_range is exactly the FULL actual open star. Only with explicit finrank E=4 and k≤4 does invariance of domain turn the continuous injective ambient map into an open embedding. The source CoordinateProduct k has finrank k+(4−k)=4. I read the native equal-finrank invariance-of-domain proof: it transfers both spaces by actual continuous linear equivalences to the same Euclidean space. It has no desired open-image or embedding certificate input. I also checked the native IsOpenEmbedding.toOpenPartialHomeomorph source/target and inverse directions: source is univ and target is the actual range. ActualOpenChart therefore has exactly the full original open star as target. This statement is about the uncompressed chart; the final compressed chart has an open image contained in that star, not a falsely asserted equality with the entire star.

CompactProductTubes produces a real a>1. It uses the actual compact closed unit product and its entire side-sphere×closed-unit-free product in compact-open function spaces. Continuity gives an open parameter neighborhood of dilation1 for image in U\\D0 and V respectively. Choosing 1+ε/2 and normalizing each bounded coordinate proves the entire closed radius-a tube statements. It works when the side sphere is empty or the free factor is a singleton. The source condition is the real whole A image in U\\D0 and the real whole lowerTrace image in V; no ambient whole K⊆U or guessed uniform collar is assumed.

RadialTubeCompression constructs C_a(x)=[a/max(a,a−1+‖x‖)]•x with source all space and target ball(0,a), for every a>1. Its displayed inverse is proved in both directions, continuity and inverse continuity are proved on the correct domains, and it fixes the entire unit ball. Unit sublevel and unit level are preserved iff. Attribution to the read-only radius-two radial compression is explicit; the generalized construction is proved locally rather than imported from an unchecked new object. CompressedProtectedChart composes the original open chart with C_a in the side coordinates and C_a(2z) in the free coordinates. Its entire image lies in the original U and avoids the original closed D0. All attaching-side points, with arbitrary free coordinate, lie in the original V. The same original A is exactly side norm≤1 and free norm≤1/2; its WHOLE lowerTrace is exactly side norm=1 and free norm≤1/2. Surjectivity onto A is proved by representing each original unit-product point using unchanged side coordinates and halved free coordinates.

PhysicalCoordinateSplit is the literal first-k / last-(4−k) coordinate homeomorphism of Fin4→R, with the displayed Fin indices in both directions. It proves the actual norm equalities against the frozen rectangular model's sideProjection/freeProjection masks, including empty blocks. There is no incompatible replacement source topology or informal L2-to-sup identification. The terminal chart is the actual composite with this split; its whole source is univ, hence the entire closed supcube5 is in source. Its whole image lies in original U, hence the required closed supcube5 image does. The full physical attaching collar through free size5 follows from the stronger arbitrary-free side collar. It returns original-cell membership iff actual targetSet k and actual freeSize≤1/2, exact whole lowerTrace membership, and an actual same-Source-k representative of every point of A. Since source free radius is4, free≤1/2 is a strict margin inside the consumer's free≤1 core.

ExpandedCarrierSeparation handles the full closed-side/unbounded-free carrier. Positive center coordinates for s and an old t force both centroids into one actual original flag, so s and t are comparable. For strictly earlier t, the actual lower-factor maximum comparison forces the expanded point back into original A, and then precisely into the whole lowerTrace. The full open star avoids every other same-index cell.

ProtectedFaceComparison extends this to arbitrary-dimensional old face collections F. The needed condition is no coface, not “every old face has smaller dimension.” If an open-star point belongs to C(t), the t center is positive; common-flag comparability and ¬s⊆t force t⊂s. Thus high-cardinality initial-L faces are handled correctly. old_subcomplex_and_preceding_no_coface derives the condition for L.faces union all other faces of cardinality at most s.card from actual down-closure, L≤K and s∉L. expanded_carrier_fixed_faces_subset_trace applies to the entire carrier. Its iff/equality version explicitly requires F to contain every proper nonempty face of s; that is the appropriate condition for equality with the WHOLE trace. The general terminal Dp assumption is only containment in D0∪faceCarrier F, so the terminal correctly proves a protected preimage inclusion rather than an unconditional equality with the trace for arbitrary Dp.

The protected point proof first eliminates D0 by the whole-image avoidance. For the F case it uses the actual common-flag result, the whole earlier-carrier/trace iff, and the exact physical trace formula. Consequently a protected point on actual Target k has actual attaching side AND free size≤1/2. Restriction to actual Source k gives the whole sourceBoundary via the side-boundary alternative; it is stronger than a mere possibly-free-cap boundary claim. The actual CLOSED free-size≥1 annulus is disjoint from Dp by the incompatible simultaneous inequalities free≥1 and free≤1/2. No open-annulus weakening or arbitrary supplied avoidance certificate is used. At k=4 the free block is zero and the annulus is correctly empty; at k=0 the side attaching set and lowerTrace are correctly empty.

NonemptyOpenChartExample uses the accepted actual barycentric subdivision of a genuine affine four-simplex in FourSpace=EuclideanSpace R(Fin4). Its triangle flag consists of a vertex, an edge, and the full simplex; the interior barycenter makes this actual triangle not a boundary-complex face. The same derived cell is nonempty and the theorem supplies a genuine full-source ambient chart with exact physical free-half cell characterization. It does not invoke a false codimension condition, an assumed nonempty compact boundaryless manifold in R4, or an arbitrary manifold triangulation. It is an existential real affine-basis example, not a claim of specified rational vertex coordinates.

The official independent gate freshly compiled exactly 44 whole sources into initially absent regular outputs under resume-013/objects with explicit -o. It used the fixed Lean4.35.0 arm64 toolchain, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, and fixed native Mathlib. No toolchain, dependency, configuration, canonical/reference source, author source, accepted source, old evidence, or prior review artifact was changed. All research fallback directories were removed from LEAN_PATH except this new output prefix. The six previously accepted reference modules were determined to be missing from that native-only cache path and freshly replayed along with fourteen old task sources, twenty-three new sources and the one frozen rectangular model. No other uniform consumer or root finite-cell selector is in the actual proof closure.

| New whole source | Lines | Newly owned compiled declarations |
|---|---:|---:|
{table}

The measured all-owned count is {v['all_compiled_declaration_count']}, split {v['new_task_all_compiled_count']} NEW + {v['prior_task_all_compiled_count']} accepted prior task + {v['prior_reference_all_compiled_count']} accepted reference + {v['uniform_model_all_compiled_count']} frozen rectangular model. It is not described as 509 new declarations. Public noninternal/nonprivate count is {v['public_count']}, internal/generated {v['internal_count']}, private {v['private_count']} actually present. The independent reader uses setExporting false and actual module ownership for all 44 objects, with no private/generated name filter. Native collectAxioms permits only propext/Classical.choice/Quot.sound, and own axiom/unsafe/partial/implemented_by are rejected. The independently measured full name/owner/classification/axiom inventory matches the final author inventory. The old20 227-name subinventory also matches my accepted review011. Counts were measured before comparison, not forced.

All 44 mathematical compiler logs have zero diagnostic bytes. The prior-loader and all-owned auditor are independent stdin readers and emit no object; their intentional loader/census outputs are preserved, rather than called zero diagnostics. No compiled auditor module is silently omitted from the source/object inventory: the exact object set is the forty-four mathematical sources. {byte_equal} of the 44 fresh objects match the author's object bytes, while independent absent-output commands and actual loader paths establish that no author target fallback supplied them.

The actual recursive headers and findOLean closure both contain {v['actual_header_count']} modules:44 fresh regular objects and {v['reused_native_count']} reused native objects. Every reused native source/physical-object pair exactly matches root-accepted canonical750 integration evidence in integration-relative-foundations, and matches the author's final source/cache-family lock. The old native libraries were not rebuilt or fully re-censused; prior exact accepted identity is the evidence reused here. The new prefix has {v['namespace_overlay_link_count']} bound native DifferentialGeometry cache-family symlinks so that native package-prefix resolution can load the six fresh reference objects together with the original accepted remainder. Every actual loaded fresh path is the new regular object; each reused physical path/hash matches the prior native probe. No old research object, author target object, development object or subsequently growing worker file is imported. The known failed full DerivedNeighborhoodRetraction module/object remains absent; its exact attributed coordinate-only extraction is part of the freshly checked prior20.

All {v['tracked_hash_count']} source/cache-family/compiler/configuration/control/evidence hashes agree before and after the gate and at final handoff. The 139 final author artifacts,190 preceding author-frozen artifacts and78 accepted review011 controlled artifacts are checked read-only. Full literal sources and every fresh output pair are in SOURCE_FREEZE.json and SOURCE_OBJECT_FREEZE.json. The complete enriched actual loader, real headers, native pair receipts, symlink bindings, raw44 compiler logs and both reader inputs/outputs are retained in evidence.

One setup failure is preserved under attempts/setup-001. The first runner used the author's manifest key `files` for the different review011 manifest schema `artifacts`, and stopped before any compilation. Its raw log, original runner copy and empty output/evidence directories remain. The schema fix affects only this review runner; no target body or assumption changed. Mechanical infrastructure reuse from my accepted review011 gate and the frozen author verify_fresh.py is disclosed. Mathematical review, source/interface interpretation and scope conclusions are independent.

This is a bounded independent PASS pending root acceptance. The terminal supplies actual raw/uniform chart geometry from the explicit finite-complex/manifold and original neighborhood/incidence data. It does not select that finite patch from arbitrary closed/compact data, prove its global coverage, compose deformations, upgrade the separate all-index PL-product target, prove global E-K/Lees/S2 or smoothing, or complete original Poincare. Root alone owns acceptance, integration and subsequent direction.
'''
(R / 'REPORT.md').write_text(report)
verification = dict(v)
verification.update(status='PASS', native_gate_pass=True, independent_mathematical_review_pass=True,
    source_defects_found=[], independent_nonauthor_review=True, reviewer_authored_targets=[],
    author_final_freeze_present_and_all_artifacts_matched=True, author_frozen_artifact_count=len(ff['files']),
    all44_whole_bodies_read=True, new_source_line_count=2368, prior20_source_line_count=2824, model_source_line_count=274,
    prior011_exact_source_and_227_name_inventory_match=True, uniform15_exact_model_source_and_64_declarations_checked=True,
    uniform15_other_fourteen_sources_imported_or_accepted=False, root_finite_selection_imported=False,
    actual_all_five_closed_topological_pairs=True, whole_boundary_zero_dim_endpoints_checked=True,
    actual_positive_center_full_open_star_product=True, original_rational_map_and_projection_inverse_identities=True,
    unbounded_factor_actual_surjective_and_injective=True, IoD_only_actual_finrank4=True,
    uncompressed_chart_target_full_actual_star=True, compressed_chart_image_only_subset_star=True,
    actual_compact_U_D0_V_tubes_produced=True, ambient_whole_complex_subset_U_premise=False,
    full_source_supcube5_and_image_original_U=True, full_original_V_attaching_free5_collar=True,
    literal_first_k_split_actual_rectangular_model=True, actual_same_A_exact_free_half_characterization=True,
    whole_lowerTrace_exact_physical_boundary_characterization=True,
    protected_preimage_actual_attaching_and_free_half=True, closed_free_ge_one_annulus_disjoint=True,
    previous_faces_arbitrary_dimensions_with_actual_no_coface=True,
    old_initial_subcomplex_high_faces_handled_by_actual_common_flag=True,
    actual_nonempty_R4_four_simplex_triangle_example=True,
    wanted_chart_pair_collar_deformation_certificate_input=False,
    geometric_finite_patch_inputs_remain_explicit=True, finite_patch_selection_proved_here=False,
    finite_deformation_composition_proved_here=False, arbitrary_manifold_triangulation_proved=False,
    all_index_PL_product_claimed=False, global_EK_proved=False, global_S2_proved=False,
    smoothing_existence_proved=False, original_poincare_complete=False,
    root_acceptance_claimed=False, canonical_integration_performed=False,
    full_native_old_recensus_claimed=False, native_readers_emit_no_object=True,
    full_new_and_rebuilt_native_inventory_matches_author=True, fresh_object_bytes_equal_author_count=byte_equal,
    final_readonly_lock_recheck_pass=True, all_old_inputs_and_evidence_unchanged=True,
    semantic_review='semantic-review.json', report_sha256=sha(R / 'REPORT.md'),
    source_object_freeze_sha256=sha(R / 'SOURCE_OBJECT_FREEZE.json'),
    failed_attempts=[dict(path='attempts/setup-001', stage='precompilation manifest schema', compiled_sources=0,
                          target_source_defect=False, retained=True)],
    mechanical_gate_provenance=[dict(source=str(R.parent / 'resume-011/verify.py'), sha256=sha(R.parent / 'resume-011/verify.py')),
                               dict(source=str(A / 'verify_fresh.py'), sha256=sha(A / 'verify_fresh.py'))],
    steering_read_at_handoff='STEERING_READOFF.json', recorded_utc=now)
save(R / 'verification.json', verification)
(R / 'HANDOFF.md').write_text(f'''Independent NONAUTHOR bounded PASS for edwards_kirby_expanded_derived_chart; root acceptance/integration is pending. I authored none of the23 new sources. All prior/author/canonical/reference/toolchain/configuration files remain read-only.

Terminal: `EdwardsKirbyExpandedDerivedChart.exists_physical_protected_chart`. All k in Fin5 are covered. It constructs the actual original derived-cell chart, full-source supcube5/image-in-original-U inputs, entire original-V attaching collar, exact same-A free-half coverage, exact whole lowerTrace, protected carrier only on actual attaching side/free-half, and actual CLOSED free>=1 annulus disjointness. The literal first-k split uses the exact frozen rectangular model. Common actual flag comparability handles arbitrary high-dimensional initial-L old faces under genuine no-coface; dimension-zero factors are handled explicitly. Actual R4 nonvacuity comes from a genuine four-simplex/interior triangle.

All original finite-patch premises stay explicit: finite geometric combinatorial4manifold K, interior face, A subset original U, A disjoint original closed D0, lowerTrace subset original open V, and old no-coface face/protected-set incidences. No wanted chart/collar/pair/deformation certificate is a terminal input. Finite patch selection/coverage and finite deformation composition remain separate; no arbitrary manifold triangulation, all-index PL product, global E-K/S2, smoothing or Poincare completion is claimed.

Fresh official4.35 gate:44 whole mathematical sources, all0diagnostics. Native all-owned509 =218new +174 accepted task +53 accepted references +64 exact frozen model;353 public,156 internal/generated,0 private measured. All private/generated categories are checked with exporting disabled; ownaxiom/unsafe/partial/implemented_by rejected; std3 only. Both native readers emit no object. The old20 source/name inventory matches ROOT_ACCEPTED review011. The other14 uniform consumer sources are not imported/accepted by this review.

Actual loader/headers5899 =44fresh +5855 exact root-accepted canonical/native pairs reused read-only. Native libraries are not rebuilt/re-censused. Before/after and final hash locks63807;1412 bound native cache-family symlinks; no author/development/research target fallback. Author FINAL_FREEZE SHA `{f['author_final_freeze_sha256']}`; its139 final artifacts, old190 author artifacts and own011's78 controlled artifacts remain unchanged. One precompilation receipt-schema setup failure is preserved in attempts/setup-001; no target source error was found or repaired.

REPORT.md gives the full semantic review and limitations. verification.json is the bounded independent PASS. SOURCE_FREEZE.json / source-sha256.txt pin all44 bodies; SOURCE_OBJECT_FREEZE.json binds all fresh pairs and complete loader/header/native-cache evidence. FINAL_FREEZE.json inventories all controlled artifacts and native symlink bindings. STEERING was read at handoff. Stop here for root's acceptance and next direction.
''')
save(R / 'progress.json', dict(status='complete_pending_root_acceptance',
    milestone='independent_bounded_expanded_chart_review_and_fresh44_gate_pass_frozen',
    model='gpt-6.1-sol', model_reasoning_effort='max', write_scope='resume-013 only',
    independent_nonauthor_review=True, reviewer_authored_targets=[], fresh_whole_sources=44,
    new_sources=23, rebuilt_accepted_sources=20, exact_frozen_model_sources=1,
    all_owned=509, new_owned=218, old_task_owned=174, old_reference_owned=53, model_owned=64,
    native_loader_count=v['actual_header_count'], reused_native_pairs=v['reused_native_count'],
    tracked_hash_count=v['tracked_hash_count'], source_defects_found=[],
    finite_patch_selection_or_global_composition_proved=False, original_poincare_complete=False,
    root_owns_acceptance_and_integration=True, updated_utc=now))
runtime = ['FINAL.txt', 'events.jsonl', 'exit.json', 'finalization.log', 'previous-process.json', 'process.json', 'stderr.log']
artifacts = {}; bindings = {}
for p in sorted(R.rglob('*')):
    n = str(p.relative_to(R))
    if n == 'FINAL_FREEZE.json' or n in runtime: continue
    if p.is_symlink(): bindings[n] = dict(target=str(p.readlink()), resolved_target=str(p.resolve()), sha256=sha(p))
    elif p.is_file(): artifacts[n] = dict(sha256=sha(p), bytes=p.stat().st_size)
assert set(bindings) == set(links)
save(R / 'FINAL_FREEZE.json', dict(status='INDEPENDENT_BOUNDED_PASS_PENDING_ROOT_ACCEPTANCE',
    recorded_utc=now, model='gpt-6.1-sol', model_reasoning_effort='max', reviewer_authored_targets=[],
    write_scope='resume-013 only', artifacts=artifacts, controlled_regular_artifact_count=len(artifacts),
    fresh_regular_objects={n: dict(path=str(Path(d['object']).relative_to(R)), sha256=d['object_sha256'], category=d['category']) for n, d in objects.items()},
    native_cache_symlinks=bindings, native_cache_symlink_count=len(bindings),
    excluded_runtime_names_and_self=runtime + ['FINAL_FREEZE.json'],
    verification_sha256=sha(R / 'verification.json'), report_sha256=sha(R / 'REPORT.md'),
    source_freeze_sha256=sha(R / 'SOURCE_FREEZE.json'), source_object_freeze_sha256=sha(R / 'SOURCE_OBJECT_FREEZE.json'),
    root_acceptance_performed=False, canonical_integration_performed=False, original_poincare_complete=False))
ff = json.loads((R / 'FINAL_FREEZE.json').read_text())
assert all(sha(R / n) == d['sha256'] for n, d in ff['artifacts'].items())
print('FROZEN', len(artifacts), 'controlled regular artifacts;', len(bindings), 'bound native cache symlinks', flush=True)
for n in ['REPORT.md', 'verification.json', 'SOURCE_OBJECT_FREEZE.json', 'FINAL_FREEZE.json']:
    print(n, sha(R / n), flush=True)
