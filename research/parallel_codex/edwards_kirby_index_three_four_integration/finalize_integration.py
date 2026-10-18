"""Finalize measured index3+4 promotion; no mathematical source edits."""
from common import *
import subprocess
assert not (EV/'FINAL_PROMOTION_FREEZE.json').exists()
authorization()
fresh=load(EV/'fresh-verification.json');lake=load(EV/'default-lake-build.json');native=load(EV/'default-native-verification.json')
gf=load(EV/'generated-fresh/verification.json');gn=load(EV/'generated-native/verification.json')
oldgate=load(EV/'old-complete-verification.json');fg=load(EV/'fresh-complete-verification.json');ng=load(EV/'native-complete-verification.json')
assert all(v['pass'] for v in [fresh,lake,native,gf,gn,oldgate,fg,ng])
assert gf['anonymous_full_metadata_matches']==gn['anonymous_full_metadata_matches']
assert all(v['old_owner_preserved'] and v['only_one_authorized_equation_overlap'] and v['no_other_coalescing_or_explicit_declaration_omitted'] for v in [gf,gn])
plan=load(EV/'manifest.json');promotion=load(EV/'promotion.json');reviews={n:peer_record(n) for n in NAMES}
assert all(reviews[r['original_module']]==r['peer_review'] for r in plan['sources'])
old=load(EV/'old768-canonical-source-hashes.json');oldobj=load(EV/'old768-native-object-hashes.json');owners=load(EV/'old18432-name-owners.json')
assert source_inventory()=={**old,**{r['destination']:r['rewritten_sha256'] for r in plan['sources']}}
assert len(source_inventory())==777 and all(sha(p)==h for p,h in oldobj.items())
assert sum(len(r['import_changes']) for r in plan['sources'])==15
u=FORMAL/'Poincare4D.lean';before=(EV/'umbrella-before.lean').read_bytes();appended=('\n'.join(PLAN['planned_umbrella_imports'])+'\n').encode()
assert u.read_bytes()==before+(b'' if before.endswith(b'\n') else b'\n')+appended
assert all(sha(p)==h for p,h in load(EV/'baseline-config-and-umbrella-hashes.json').items() if p!=str(u))
assert all(sha(p)==h for p,h in load(EV/'research-input-hashes.json').items())
merged={}
for fn in ['fresh-hashes-before.json','old-complete-hashes-before.json','fresh-complete-hashes-before.json','native-complete-hashes-before.json']:
 for p,h in load(EV/fn).items():
  assert p not in merged or merged[p]==h,('Input changed between recorded stages',p)
  merged[p]=h
assert all(sha(p)==h for p,h in merged.items())
save('final-input-merged-locks.json',merged)
cn=load(EV/'default-native-census.json');assert cn==load(EV/'fresh-canonical-census.json')
assert {n:cn[n] for n in owners}==owners and cn[ALLOWED_OVERLAP]==OLD_OVERLAP_OWNER
newcount=native['new_all_compiled_count'];allcount=native['all_canonical_name_owner_count']
assert allcount-len(owners)==newcount==gf['actual_new_owner_count']==gn['actual_new_owner_count']
assert load(EV/'fresh-all-owned-metadata.json')==load(EV/'native-all-owned-metadata.json')
assert load(EV/'fresh-flagged-expression-metadata.json')==load(EV/'old-flagged-expression-metadata.json')==load(EV/'native-flagged-expression-metadata.json')
assert all(not(d['unsafe'] or d['partial'] or d['own_axiom'] or d['implemented_by'] is not None) for d in load(EV/'native-all-owned-metadata.json').values() if d['module'] in {MAP[n] for n in NAMES})
parents=load(EV/'old-recursion-parents/verification.json');assert parents['pass'] and parents['all16_parent_definitions_kernel_safe'] and parents['all16_parent_raw_values_contain_no_unsafe_rec_name']
preflight_unchanged();counts=native['module_counts'];version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
save('generated-ownership-difference.json',dict(standalone_prediction_retained=426,actual_new_owner_count=newcount,
 sole_existing_equation_overlap=ALLOWED_OVERLAP,old_owner=OLD_OVERLAP_OWNER,
 overlap_full_type_value_levels_axioms_flags_exact=True,old_owner_preserved=True,
 anonymous_full_metadata_matches=gf['anonymous_full_metadata_matches'],anonymous_renamed_count=gf['anonymous_renamed_count'],
 no_other_coalescence_or_user_explicit_declaration_omission=True,proof_bodies_edited=False,actual_counts_not_forced=True))
v=dict(pass_=True,status='FINAL_IMPORT_ONLY_PROMOTION_PASS',recorded_utc=utc(),toolchain=version,
 canonical_writes_performed=True,actual_canonical_filesystem_source_count=777,
 accepted_baseline_sources=768,accepted_baseline_name_owner_count=18432,accepted_baseline_native_artifact_files=2304,
 actual_final_canonical_name_owner_count=allcount,new_compiled_count=newcount,module_counts=counts,
 actual_counts_derived_not_standalone_sums=True,standalone_prediction_only=426,
 exact_import_only_rewrites=15,umbrella_added_import_count=2,peer_gates_all_pass_exact_hashes=True,peer_records=reviews,
 fresh_whole_sources=fresh,default_lake=lake,default_native=native,all_required_gates_pass=True,final_unique_input_lock_count=len(merged),
 old_all_flags_axioms_preserved=True,old_flagged_type_value_levels_preserved=True,old_all_declared_safe_not_claimed=True,
 new_all_private_generated_public_strict_safety_pass=True,whole_project_standard_three_axioms=True,
 complete_project_owned_axiom_query_count=allcount,initial_expanded_old_safety_failure_preserved=True,
 generated_ownership_difference=load(EV/'generated-ownership-difference.json'),
 frozen_preflight_unchanged=True,integrator_authored=[],integrator_peer_reviewed_targets=INTEGRATOR_PEER_REVIEWED,
 index_four_independent_mathematical_review_by_root=True,
 scope='Import-only actual original index3 and top-index4 bounded relative handle deformations. Not finite gluing, global E-K, Lees/S2 or Poincare.',
 original_poincare_formalization_complete=False)
v['pass']=v.pop('pass_');save('integration-verification.json',v)
rows='\n'.join('| '+r['original_module']+' | '+str(counts[r['module']]['compiled'])+' | '+str(counts[r['module']]['public'])+' | `'+r['source_sha256']+'` |' for r in plan['sources'])
flagged=oldgate['old_flagged_implementations']
flagrows='\n'.join('| `'+d['name']+'` | `'+d['module']+'` | '+str(d['unsafe'])+' | '+str(d['partial'])+' | `'+str(d['implemented_by'])+'` |' for d in flagged)
report=f'''# Canonical index-three and top-index integration

FINAL PASS for the authorized migration. Nine complete frozen sources were
promoted with exactly 15 import-line rewrites and two appended umbrella imports.
All 34 preparation artifacts remain unchanged; their read-only pending status
is historical. The final receipt is integration-verification.json. No old proof,
reference source, dependency pin, Lake configuration, research proof or accepted
peer receipt changed. No further promotion was performed.

Measured filesystem: 777 canonical sources. Measured native census: {allcount}
exact names and owners. Measured newly owned declarations: {newcount}. All 768
old sources, 2,304 old native artifact files and 18,432 old names/owners are
preserved. These are audit counts, not a completion percentage.

| Frozen research module | Actual new owned | Public | Raw source SHA256 |
|---|---:|---:|---|
{rows}

The standalone sum 426 was never enforced as a new-owner count. The sole
authorized old-name overlap is the compiler-generated internal equation lemma
MultiCoordinateBlock.carrier.eq_1. Its old canonical owner remains
{OLD_OVERLAP_OWNER}. The complete raw type, value, levels, flags and axioms
match the separately loaded accepted raw top-index object, the preserved old
native object, the fresh canonical environment and the final native environment.
The other declarations are all accounted for. {gf['anonymous_renamed_count']}
of the ten anonymous source instances have a context-dependent name change;
all ten complete raw type/value/level/flag/axiom comparisons pass against their
exact independent raw objects and between fresh and native canonical loads.
No other coalescence or explicit user declaration omission is allowed. See
generated-ownership-difference.json and generated-{{fresh,native}}/verification.json.

All nine whole sources and the umbrella freshly compiled from the initially
empty target prefix with empty logs. Actual fresh loader count is
{fresh['actual_loader_count']}; native loader count is
{native['actual_native_loader_count']}. Old namespace artifacts were exposed by
read-only links, and no research-short, author/development or native-new-target
fallback was used. The old dependency libraries were reused, not rebuilt as a
fresh audit. Source/cache/compiler/configuration paths and hashes are locked.

Every one of the {allcount} project-owned declarations was checked for standard
axiom dependencies and its safety metadata was recorded. All newly owned
private/generated/public declarations have no own axiom, unsafe, partial or
implemented_by declaration. The old library's complete flags and axioms equal
the separately loaded 18,432-name baseline; it is deliberately not described as
having no unsafe generated implementation. The initial expanded audit rejected
the first existing helper, while all ten source builds had succeeded. That
query/log/runs/failed receipt are retained unchanged. Only the metadata audit
was corrected, without repeating or changing the ten successful source builds.
The separate sorted-import baseline trial is also retained; it was rejected
because import order selected different old generated owners. The accepted
old umbrella's original order was then used and matched the exact baseline.
Neither metadata correction changed any source or compiler artifact.

| Preserved old flagged declaration | Original owner | Unsafe | Partial | implemented_by |
|---|---|---|---|---|
{flagrows}

For every listed old flagged implementation, the complete raw type/value and
universe parameters also agree across isolated baseline, fresh and native loads.
A separate actual native query verifies all sixteen corresponding logical parents
are safe/nonpartial with no implemented_by and no generated partial helper in
their values: fourteen use Nat.brecOn and two List.brecOn. Their exact full
values and source owners are retained in old-recursion-parents/verification.json
and OLD_RECURSION_IMPLEMENTATIONS.md. The ordinary collapse definition in Poincare4D/FiniteIntervalCollapse.lean:81
is structurally recursive on Nat (zero=id, successor=collapse n composed with
lastFold n); the source does not declare unsafe, partial or implemented_by.
The recorded implementation metadata, rather than its namespace or the file
basename, determines the actual owner and compiler-helper role. No old helper
is adopted as a new proof assumption. See old-all-owned-metadata.json and the
three *-flagged-expression-metadata.json files for exact implementation details.

The real default Lake build used no research LEAN_PATH or copied research
objects: exit {lake['exit_code']}, {lake['successful_jobs']} successful jobs.
It had zero new-source warnings, replayed
{lake['inherited_canonical_source_warning_count']} accepted canonical and
{lake['inherited_reference_warning_count']} reference warnings, and emitted
{lake['module_system_advisory_count']} module-system advisories. The complete
Lake log is therefore not called zero-diagnostics. The native post-build census,
all metadata and axioms agree with the isolated fresh audit; every target load
comes from the actual default native build, with no research object path.

The integrator authored none of the nine proofs. The eight index-three sources
have this integrator's separate accepted independent review; root independently
reviewed the full top-index source. This migration does not relabel root's
review as ours. All exact source, peer, acceptance and authorization hashes
were checked before promotion and at finalization.

The actual original index-three embedding may mix all spatial side coordinates;
its constructed deformation preserves the whole physical boundary, makes the
central unit region inclusion at the final time, fixes inclusion at every time,
and stays within any prescribed original open Q after a real neighborhood
shrink. The actual top-index compact-cube input is a boundary-fixed continuous
injection; surjectivity, joint inversion and the full deformation are produced,
not assumed. CONSUMERS_AND_SCOPE.md preserves these precise contracts. Finite
protected-handle gluing, arbitrary relative closed spatial flags, global E-K
Theorem5.1, Lees/S2, compatible smoothing and the original Poincare theorem
remain outside this batch.

Toolchain: {version}. See promotion.json, fresh-verification.json,
default-lake-build.json, default-native-verification.json,
integration-verification.json and FINAL_PROMOTION_FREEZE.json.
'''
(EV/'FINAL_INTEGRATION_REPORT.md').write_text(report)
(EV/'HANDOFF.md').write_text(f'FINAL import-only9 PASS:777/{allcount}; actual new{newcount}; old768/2304artifacts/18432owners preserved. Two terminal roots,15 import rewrites. One metadata-identical generated old-owner equation preserved. Old safety metadata unchanged; all new constants strict-safe/std3. Root final acceptance pending. No further promotion.\n')
progress('canonical_promotion_verified_handoff_ready',status='complete',canonical_writes_performed=True,canonical_source_count=777,canonical_name_owner_count=allcount,new_compiled_count=newcount)
files={str(p.relative_to(EV)):sha(p) for p in sorted(EV.rglob('*')) if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and p.name!='FINAL_PROMOTION_FREEZE.json'}
save('FINAL_PROMOTION_FREEZE.json',dict(status='FINAL_IMPORT_ONLY_PROMOTION_PASS',recorded_utc=utc(),files=files,exact_source_hashes=EXPECTED,actual_canonical_source_count=777,actual_name_owner_count=allcount,new_compiled_count=newcount,verification_filename='integration-verification.json',frozen_preflight_unchanged=True,original_poincare_formalization_complete=False))
print('FINAL IMPORT_ONLY9 PASS',777,allcount,newcount,flush=True)
