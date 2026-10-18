"""Mechanical adaptation of the accepted008/004 gate; writes this directory only."""
from pathlib import Path
import difflib
H=Path(__file__).resolve().parent
base=H.parent/'resume-008/verify.py';s=base.read_text()
s=s.replace('Adapted accepted independent gate: frozen resume-005 fresh4, two accepted peers.','Adapted accepted independent gate: frozen resume-006 fresh7, three accepted peers.')
s=s.replace("casson_whitehead_geometry/resume-005'", "casson_whitehead_geometry/resume-006'")
s=s.replace("PRIOR004 = AUTHOR.parent / 'resume-004'", "PRIOR004 = AUTHOR.parent / 'resume-004'\nPRIOR005 = AUTHOR.parent / 'resume-005'")
s=s.replace("PEER004 = ROOT / 'research/parallel_codex/casson_clasp_intersection_independent'", "PEER004 = ROOT / 'research/parallel_codex/casson_clasp_intersection_independent'\nPEER005 = HERE.parent / 'resume-008'")
s=s.replace("OBJECTS = HERE / 'objects-fresh2'", "OBJECTS = HERE / 'objects'")
s=s.replace("FRESH = ['ClaspHomologyProduct', 'ClaspComplementHomology', 'ClaspPunctureExcision', 'Audit005']", "FRESH = ['ReverseClaspDisk', 'ReverseClaspIntersections', 'ReverseClaspAssembly', 'ReverseClaspNormalCoordinates', 'ReverseClaspLocalHomology', 'ReverseClaspClassNormalization', 'Audit006']")
s=s.replace("AUDIT = 'IndependentHomologyReviewAudit'", "AUDIT = 'IndependentReverseClaspAudit'")
s=s.replace("FROZEN_FINAL_TARGETS_AND_TWO_ACCEPTED_PRIORS", "FROZEN_FINAL_TARGETS_AND_THREE_ACCEPTED_PRIORS")
s=s.replace("    av = load(AUTHOR / 'verification.json')", "    assert sha(PEER005 / 'verification.json') == inputs['accepted005_verification_sha256'] == 'a7010b0ac6c4f0c1c7eda86199b209ffb35da790a01eedad1cb9f7b295d302af'\n    v005 = load(PEER005 / 'verification.json')\n    r005 = load(PEER005 / 'root-acceptance.json')\n    assert v005['pass'] and v005['independent_mathematical_review'] and v005['all_compiled_declaration_count'] == 95\n    assert r005['status'] == 'ROOT_ACCEPTED_BOUNDED_CASSON005_HOMOLOGY_BRIDGES'\n    assert r005['verification_sha256'] == sha(PEER005 / 'verification.json')\n    av = load(AUTHOR / 'verification.json')")
s=s.replace("av['all_own_compiled_declarations'] == 95", "av['all_own_compiled_declarations'] == 195")
s=s.replace("loader = [PEER004 / 'objects', PEER003 / 'objects'] + oldpath[1:]", "loader = list(map(Path, load(PEER005 / 'environment.json')['LEAN_PATH'].split(':')))\n    assert loader == [PEER005 / 'objects-fresh2', PEER004 / 'objects', PEER003 / 'objects'] + oldpath[1:]")
s=s.replace("load(PEER004 / 'actual-loader.json')]", "load(PEER004 / 'actual-loader.json'), load(PEER005 / 'actual-loader.json')]")
s=s.replace("load(PEER004 / 'hashes-before.json')]", "load(PEER004 / 'hashes-before.json'), load(PEER005 / 'hashes-before.json')]")
s=s.replace("    prior = {**prior003, **prior004}", "    prior005 = {name: ROOT / item['source'] for name, item in v005['sources'].items() if name != 'Audit005'}\n    assert len(prior005) == 3\n    prior = {**prior003, **prior004, **prior005}")
s=s.replace("peer, author_old, verification = (PEER003, PRIOR003, v003) if name in prior003 else (PEER004, PRIOR004, v004)", "peer, author_old, verification = (PEER003, PRIOR003, v003) if name in prior003 else ((PEER004, PRIOR004, v004) if name in prior004 else (PEER005, PRIOR005, v005))")
s=s.replace("accepted = peer / 'objects' / (name + '.olean')", "accepted = peer / ('objects-fresh2' if name in prior005 else 'objects') / (name + '.olean')")
s=s.replace("oldloaders[0 if name in prior003 else 1][name]", "oldloaders[0 if name in prior003 else (1 if name in prior004 else 2)][name]")
s=s.replace("import Audit005", "import Audit006")
s=s.replace('let mut count := 0','let mut count : Nat := 0')
start=s.index('#check Poincare4D.ClaspHomology.product_decomposition')
end=s.index("''')",start)
s=s[:start]+'''#check Poincare4D.ReverseClasp.reverseDisk_boundary
#check Poincare4D.ReverseClasp.disk_hits_core_iff
#check Poincare4D.ReverseClasp.root_tight_bounds
#check Poincare4D.ReverseClasp.frozen_parallel_homology_sum
#check Poincare4D.ReverseClasp.domain_factorization
#check Poincare4D.ReverseClasp.normalCoordinate_hasFDerivAt
#check Poincare4D.ReverseClasp.normalDerivative_sign
#check Poincare4D.ReverseClasp.actual_normal_local_homology
#check Poincare4D.ReverseClasp.localizedDiskClass_eq_origin
#check Poincare4D.ReverseClasp.meridianAt_homology
#print Poincare4D.ClaspSpanning.ZeroFraming
'''+s[end:]
s=s.replace('Exact ROOT_ACCEPTED resume003 and/or resume004 independent source/object closure','Exact ROOT_ACCEPTED resume003/004/005 independent source/object closure')
s=s.replace('accepted_research_prefixes=list(map(str,loader[:2]))','accepted_research_prefixes=list(map(str,loader[:3]))')
s=s.replace('Three complete new mathematical sources and the frozen author command-audit source freshly rebuilt; both ROOT_ACCEPTED peer prefixes','Six complete new mathematical sources and the frozen author command-audit source freshly rebuilt; three ROOT_ACCEPTED peer prefixes')
s=s.replace('== 95\n    counts =', '== 195\n    counts =')
s=s.replace('AuthorAudit005Fresh','AuthorAudit006Fresh').replace("AUTHOR / 'Audit005.lean'", "AUTHOR / 'Audit006.lean'")
s=s.replace('throwError "Unexpected helper declarations: {count}"','throwError "Unexpected helper declarations"')
start=s.index("    result = dict(independent_mathematical_review=True")
end=s.index("    result['pass'] = True", start)
s=s[:start]+'''    frozen_rows = load(AUTHOR / 'evidence/final/compiled-declarations.json')
    frozen_simple = [dict(module=row['module'], name=row['name'], private=row['private'], internal=row['internal'], axioms=sorted(row['axioms'])) for row in frozen_rows]
    assert sorted(frozen_simple, key=lambda row:row['name']) == sorted([dict(row,axioms=sorted(row['axioms'])) for row in rows],key=lambda row:row['name'])
    assert all(not row[key] for row in frozen_rows for key in ['own_axiom','unsafe','partial','implemented_by'])
    save('author-frozen-census-comparison.json', dict(independent_count=len(rows),frozen_author_count=len(frozen_rows),exact_names_flags_axioms_match=True))
    extra = {name:record for name,record in cache.items() if record['provenance'].startswith('Additional')}
    save('additional-native-closure.json', extra)
    print('ADDITIONAL NATIVE', len(extra), *sorted(extra), sep='\\n', flush=True)
    result = dict(status='INDEPENDENT_FRESH_GATE_PASS_PENDING_REPORT', independent_mathematical_review=True, independent_verification=True, author_verification=False, reviewer_authored_targets=[], model='gpt-6.1-sol', model_reasoning_effort='max', sources=inputs['sources'], fresh_modules=FRESH, fresh_mathematical_source_count=6, fresh_command_audit_source_count=1, all_compiled_declaration_count=len(rows), mathematical_declaration_count=sum(counts[n] for n in FRESH[:-1]), compiled_counts=counts, internal_or_private_count=sum(row['private'] or row['internal'] for row in rows), public_count=sum(not(row['private'] or row['internal']) for row in rows), axioms=sorted({axiom for row in rows for axiom in row['axioms']}), all_owned_private_generated_public_checked=True, own_axioms_rejected=True, unsafe_partial_implemented_by_rejected=True, reviewer_compiled_helper_declarations=0, whole_sources_zero_diagnostics=True, actual_header_count=len(actual), author_expected_header_count=6970, header_count_matches_author_expectation=len(actual)==6970, reused_old_object_count=len(cache), accepted_research_prerequisite_reuse_count=len(used_prior), accepted_research_available_count=len(prior), accepted_native_object_reuse_count=accepted_native, additional_native_object_reuse_count=additional_native, additional_native_closure='additional-native-closure.json', all_author_target_fallback_excluded=True, actual_loader_matches_recursive_source_headers=True, author_fresh_auditor_matches_independent=True, author_frozen_census_matches_independent=True, tracked_hash_count=len(before), hashes_unchanged=True, previous_files_unchanged=True, author_fixed_artifacts_unchanged=True, mutable_author_event_stream_excluded=True, source_bugs=[], scope='Literal actual reverse disk for frozen corrected reflected parallel; exhaustive four cubic core preimages; direct original-core-complement H1 excision assembly; actual orientedTube normal parameters and common-meridian H1 transport; actual Frechet-derivative/local singular H2 sign action; localization of WHOLE disk relative class at each puncture to common origin class. No excision-summand shrinking comparison or punctured-tube H1 comparison is asserted.', local_excision_summand_comparison_proved=False, punctured_tube_boundary_comparison_proved=False, intrinsic_zero_framing_proved=False, linking_symmetry_proved=False, geometric_linking_invariant_identified=False, whitehead_recognition_proved=False, casson_standardness_proved=False, original_poincare_complete=False, toolchain=version, runs=runs, final_fresh_prefix=str(OBJECTS), fresh_object_sha256=fresh_hashes, fresh_objects_equal_author_final=all(fresh_hashes[name]==av['object_sha256'][name] for name in FRESH), gate_framework_source=inputs['gate_framework'], gate_framework_sha256=inputs['gate_framework_sha256'], mechanical_prior_gate=inputs['mechanical_prior_gate'], mechanical_prior_gate_sha256=inputs['mechanical_prior_gate_sha256'], recorded_utc=datetime.now(timezone.utc).isoformat())
'''+s[end:]
s=s.replace('INDEPENDENT CLASP005 PASS','INDEPENDENT CLASP006 PASS')
# The zero-declaration helper and full audit remain genuine native passes.
compile(s,str(H/'verify.py'),'exec')
(H/'verify.py').write_text(s)
(H/'gate-adaptation.diff').write_text(''.join(difflib.unified_diff(base.read_text().splitlines(True),s.splitlines(True),fromfile='ROOT_ACCEPTED008/verify.py',tofile='resume-009/verify.py')))
print('Created gate for seven complete frozen targets, three accepted prefixes; initially empty output required.')
