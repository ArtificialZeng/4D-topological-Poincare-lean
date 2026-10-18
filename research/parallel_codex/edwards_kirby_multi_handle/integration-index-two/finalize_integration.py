"""Finalize measured canonical integration while preserving the frozen preflight."""
from common import *
import subprocess
assert not (EV/'FINAL_PROMOTION_FREEZE.json').exists()
authorization()
fresh=load(EV/'fresh-verification.json');lake=load(EV/'default-lake-build.json');native=load(EV/'default-native-verification.json')
gf=load(EV/'generated-fresh/verification.json');gn=load(EV/'generated-native/verification.json')
assert all(x['pass'] for x in [fresh,lake,native,gf,gn]) and not fresh['staged_only']
assert gf['context_renamings']==gn['context_renamings']
assert gf['actual_new_owner_count']==native['new_all_compiled_count']
assert gf['no_coalescing_or_explicit_user_declaration_omission'] and gn['no_coalescing_or_explicit_user_declaration_omission']
plan=load(EV/'manifest.json');reviews={n:peer_record(n) for n in NAMES}
assert all(reviews[r['original_module']]==r['peer_review'] for r in plan['sources'])
old=load(EV/'old759-canonical-source-hashes.json');oldobjects=load(EV/'old759-native-object-hashes.json')
assert all(sha(ROOT/p)==h for p,h in old.items()) and all(sha(p)==h for p,h in oldobjects.items())
assert all(sha(p)==h for p,h in load(EV/'research-input-hashes.json').items())
assert source_inventory()=={**old,**{r['destination']:r['rewritten_sha256'] for r in plan['sources']}}
assert len(source_inventory())==768==native['actual_canonical_source_count']
assert fresh['loaded_name_owner_count']==native['all_canonical_name_owner_count']
assert fresh['new_compiled_count']==native['new_all_compiled_count']
assert native['all_canonical_name_owner_count']-17975==native['new_all_compiled_count']
assert load(EV/'default-native-census.json')==load(EV/'fresh-canonical-census.json')
assert sum(len(r['import_changes']) for r in plan['sources'])==14
counts=native['module_counts'];newcount=native['new_all_compiled_count'];allcount=native['all_canonical_name_owner_count']
prediction=load(EV/'ownership-precheck.json')['standalone_count_prediction_only']
preflight_unchanged()
save('generated-ownership-difference.json',dict(standalone_prediction_retained=prediction,measured_new_owner_count=newcount,
 anonymous_instance_context_renamings=gf['context_renamings'],
 other_exact_name_owner_axiom_matches=gf['other_exact_name_owner_axioms_matches'],
 generated_instance_type_value_level_axioms_exactly_equal=True,
 native_and_isolated_fresh_instance_metadata_equal=True,
 no_coalescing_or_user_explicit_declaration_omitted=True,proof_bodies_edited=False))
version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
v=load(EV/'integration-verification.json')
v.update(dict(status='FINAL_IMPORT_ONLY_PROMOTION_PASS',recorded_utc=utc(),toolchain=version,
 actual_canonical_filesystem_source_count=768,actual_final_canonical_name_owner_count=allcount,
 old_canonical_source_count=759,accepted_baseline_name_owner_count=17975,
 peer_gates_all_pass_exact_hashes=True,peer_records=reviews,canonical_writes_performed=True,
 default_lake_executed=True,default_native_census_verified=True,new_compiled_count=newcount,module_counts=counts,
 standalone_prediction_only=prediction,actual_owner_counts_derived_not_standalone_sums=True,
 generated_ownership_difference=load(EV/'generated-ownership-difference.json'),
 frozen_preflight_unchanged=True,integrator_authored=[],integrator_peer_reviewed_targets=[],
 independent_mathematical_review_claimed_by_integrator=False,
 scope='Import-only9: selected-coordinate full E4 extension/Alexander; physical two-side cylinder/torus; actual original Emb2 alpha/conjugation/bounded lift/deformation with entire physical boundary, central unit spatial cube, inclusion normalization and arbitrary original open-Q full-time control. No index3 original deformation/global E-K/Lees/Poincare.',
 original_poincare_formalization_complete=False));save('integration-verification.json',v)
rows='\n'.join('| '+r['original_module']+' | '+str(counts[r['module']]['compiled'])+' | '+str(counts[r['module']]['public'])+' | `'+r['source_sha256']+'` |' for r in plan['sources'])
report=f'''# Canonical index-two integration

FINAL PASS for migration and preservation. Nine complete frozen source bodies
were promoted with exactly14 import-line rewrites. The umbrella appends only
IndexTwoDeformation, reaching every new module. No old proof, reference source,
dependency pin, Lake configuration, research source or peer receipt changed.
All31 frozen preparation artifacts remain unchanged; their pending status is
historical. This final receipt is integration-verification.json, not the old
preflight verification.json.

Measured canonical filesystem:768 sources. Measured native census:{allcount}
exact name/owner pairs. Measured newly owned constants:{newcount}. The old759
source bodies,2277 native artifact files and17,975 old names/owners are unchanged.
These are verification counts, not a completion percentage.

| Frozen research source | New compiled | Public | Frozen raw SHA256 |
|---|---:|---:|---|
{rows}

The historical standalone prediction is{prediction}; the actual count was
measured independently rather than enforced. {gf['anonymous_renamed_count']}
anonymous local-instance names change with module context. Their complete raw
ConstantInfo type/value expressions, universe parameters and collected axioms
match the exact independent research objects and the fresh canonical objects;
the default native umbrella metadata matches in turn. No instance coalesces
in this batch, and no explicit declaration is omitted. The other
{gf['other_exact_name_owner_axioms_matches']} declarations match by exact
normalized name/owner and private/internal/axiom records. No proof was edited
to obtain a count. The previous batch's353→352 explanation remains frozen.
One metadata-only driver was initially started before the native census file
existed. It stopped before invoking Lean; its empty output directory was
removed and its precondition record retained, then it ran after the native
audit completed. No proof gate, source or cache was changed by that event.

Fresh9 plus the umbrella: all10 complete-source logs empty. All newly owned
private/generated/public declarations use only propext, Classical.choice and
Quot.sound; own axioms, unsafe/partial and implemented_by are rejected.
The isolated complete namespace overlay exposes the old759 object families
through read-only links and excludes research-short or author/development
target fallback. Actual loader/source/cache/control paths and hashes were
verified before/after. Old libraries were reused, not fully rebuilt.

The real default Lake build ran with no research LEAN_PATH and no research
objects copied: exit{lake['exit_code']}, {lake['successful_jobs']} successful
jobs, zero new-source warnings. It replayed{lake['inherited_canonical_source_warning_count']}
canonical and{lake['inherited_reference_warning_count']} reference source
warnings, exactly matching the accepted759 log, plus
{lake['module_system_advisory_count']} module-system advisories. Therefore the
whole Lake log is not zero-diagnostics. The post-Lake native census and new
axioms equal the isolated fresh audit and use no research object paths.

The integrator authored none of these9 proofs and claims no new mathematical
peer review here. The first4 have prior root independent reviews; the final5
have the separate proper_joint_review acceptance. Exact source/peer/root hashes
and explicit root authorization were checked before canonical writes. The
ClosedExtensionFamily independent review was completed before this promotion,
as required by that authorization; it is not part of this9-source batch.

The terminal constructs an actual original Emb2 open neighborhood and actual
deformation from the same original mixed-coordinate embedding: physical
SidePair remains unquotiented, the complete original source boundary is fixed,
the full central spatial unit cube becomes inclusion at time1, inclusion is
fixed for all times, and an actual compact-time parameter shrink keeps the
whole trajectory in any prescribed original open Q. The bounded cylinder/lift
and supported family are constructed along this chain, not input certificates
to the terminal. CONSUMERS_AND_SCOPE.md gives the intermediate contracts.
No arbitrary spatial-relative control, original index3 deformation, finite
fragmentation, global E-K Theorem5.1, Lees/S2 or Poincare completion is claimed.

Toolchain:{version}. See promotion.json, fresh-verification.json,
default-lake-build.json, default-native-verification.json,
generated-ownership-difference.json and FINAL_PROMOTION_FREEZE.json.
'''
(EV/'FINAL_INTEGRATION_REPORT.md').write_text(report)
(EV/'HANDOFF.md').write_text(f'FINAL import-only9 PASS:768/{allcount}; new{newcount}; old759/17975 preserved. Root accepts integration-verification.json and FINAL_INTEGRATION_REPORT.md. Frozen preflight verification/REPORT stay historical. Original theorem incomplete.\n')
progress('canonical_promotion_verified_handoff_ready',status='complete',canonical_writes_performed=True,
 canonical_source_count=768,canonical_name_owner_count=allcount,new_compiled_count=newcount)
files={str(p.relative_to(EV)):sha(p) for p in sorted(EV.rglob('*')) if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and p.name!='FINAL_PROMOTION_FREEZE.json'}
save('FINAL_PROMOTION_FREEZE.json',dict(status='FINAL_IMPORT_ONLY_PROMOTION_PASS',recorded_utc=utc(),files=files,
 exact_source_hashes=EXPECTED,actual_canonical_source_count=768,actual_name_owner_count=allcount,
 new_compiled_count=newcount,integrator_authored=[],integrator_peer_reviewed_targets=[],
 verification_filename='integration-verification.json',frozen_preflight_unchanged=True,
 original_poincare_formalization_complete=False))
print('FINAL IMPORT_ONLY9 PASS',768,allcount,newcount,flush=True)
