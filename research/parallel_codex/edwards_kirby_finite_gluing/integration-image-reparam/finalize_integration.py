"""Finalize exact two-source migration and native dependency identity."""
from common import *
import subprocess
assert not(EV/'FINAL_PROMOTION_FREEZE.json').exists();authorization()
fresh=load(EV/'fresh-verification.json');native=load(EV/'native-verification.json');lake=load(EV/'default-lake-build.json')
gf=load(EV/'generated-fresh/verification.json');gn=load(EV/'generated-native/verification.json')
assert all(v['pass'] for v in [fresh,native,lake,gf,gn])
assert gf['anonymous_context_mapping']==gn['anonymous_context_mapping'] and gf['canonical']['rows']==gn['canonical']['rows']
assert gf['full_type_value_levels_flags_axioms_alpha_exact'] and gn['no_coalescing_or_explicit_declaration_omitted']
plan=load(EV/'manifest.json');old=load(EV/'old777-canonical-source-hashes.json');oldobj=load(EV/'old777-native-object-hashes.json');prior=load(EV/'old18857-name-owners.json')
assert source_inventory()=={**old,**{r['destination']:r['rewritten_sha256'] for r in plan['sources']}}
assert len(source_inventory())==779 and all(sha(p)==h for p,h in oldobj.items())
assert all(peer_record(r['original_module'])==r['peer_review'] for r in plan['sources'])
assert sum(len(r['import_changes']) for r in plan['sources'])==2
u=FORMAL/'Poincare4D.lean';before=(EV/'umbrella-before.lean').read_bytes()
assert u.read_bytes()==before+(b'' if before.endswith(b'\n') else b'\n')+('\n'.join(PLAN['planned_umbrella_imports'])+'\n').encode()
assert all(sha(p)==h for p,h in load(EV/'baseline-config-and-umbrella-hashes.json').items() if p!=str(u))
locks={}
for fn in ['accepted-input-locks.json','fresh-hashes-before.json','native-hashes-before.json']:
 for p,h in load(EV/fn).items():
  assert p not in locks or locks[p]==h
  locks[p]=h
assert all(sha(p)==h for p,h in locks.items());save('final-input-merged-locks.json',locks)
assert load(EV/'fresh-flags.json')==load(EV/'native-flags.json')
census=load(EV/'native-canonical-census.json');assert census==load(EV/'fresh-canonical-census.json')
assert {n:census[n] for n in prior}==prior
count=native['new_compiled_count'];total=native['all_canonical_name_owner_count']
assert total-len(prior)==count==gf['actual_new_owner_count']==gn['actual_new_owner_count']
family=load(EV/'canonical-family-identity.json');fm=family['module']
for tag in ['fresh','native']:
 q=load(EV/(tag+'-loader.json'))[fm];assert Path(q).resolve()==Path(family['object']) and sha(q)==family['object_sha256']
 assert fm in load(EV/(tag+'-native-cache-reuse.json'))
preflight_unchanged();version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
v=dict(pass_=True,status='FINAL_IMPORT_ONLY_GENERIC_TWO_SOURCE_PASS',recorded_utc=utc(),toolchain=version,canonical_writes_performed=True,actual_canonical_source_count=779,actual_canonical_name_owner_count=total,new_owned_declarations=count,module_counts=native['module_counts'],exact_import_only_rewrites=2,umbrella_added_import_count=1,old777_sources2331_native_artifacts18857_name_owners_and_flags_preserved=True,old_standard_axiom_evidence_reused_from_accepted777=True,old_axioms_not_freshly_requeried=True,new_direct_collectAxioms_count=count,new_all_private_generated_public_strict_safety_pass=True,axioms=native['axioms'],canonical_CompactEmbeddingFamily_actual_dependency_identity=family,anonymous_instance_mapping=gn['anonymous_context_mapping'],anonymous_full_type_value_levels_flags_axioms_alpha_exact=True,only_bound_binder_names_alpha_normalized=True,fresh_native_canonical_raw_literal_equal=True,no_old_overlap_or_user_explicit_declaration_omission=True,standalone_prediction_retained=44,counts_derived_from_actual_native_census=True,fresh=fresh,default_lake=lake,native=native,final_unique_input_lock_count=len(locks),all_required_gates_pass=True,frozen_preflight_22files_unchanged=True,integrator_authored=[],integrator_independent_mathematical_review_not_repeated=True,accepted_independent_review=str((PEER/'verification.json').relative_to(ROOT)),accepted_independent_review_sha256=sha(PEER/'verification.json'),original_poincare_formalization_complete=False)
v['pass']=v.pop('pass_');save('integration-verification.json',v)
rows='\n'.join('| '+r['original_module']+' | '+str(native['module_counts'][r['module']]['compiled'])+' | '+str(native['module_counts'][r['module']]['public'])+' | `'+r['source_sha256']+'` |' for r in plan['sources'])
report=f'''# Canonical generic image/source integration

FINAL PASS. Exactly the two authorized frozen sources were promoted, with two
import-line rewrites and one appended umbrella import. No proof text, old source,
dependency pin, Lake configuration, research proof or accepted receipt changed.
All 22 frozen preflight artifacts remain unchanged. The final receipt is
integration-verification.json; the old verification.json is preparation only.
No later index2-specific source, raw-entry producer or other batch was promoted.

Measured canonical filesystem: 779 sources. Measured native census: {total}
names/owners. Newly owned constants: {count}; public noninternal:
{sum(c['public'] for c in native['module_counts'].values())}. All 777 old sources,
2,331 old native artifacts, 18,857 old names/owners and all old safety flags are
unchanged. Counts come from actual fresh/native enumeration, not forced sums.

| Frozen research module | Actual owned | Public | Raw source SHA256 |
|---|---:|---:|---|
{rows}

Fresh complete two sources and the umbrella all produced empty logs. Every new
private/generated/public constant was directly checked by native collectAxioms:
only propext/Classical.choice/Quot.sound, with no own axiom, unsafe, partial or
implemented_by. The one anonymous compact-space instance has
{gn['anonymous_renamed_count']} module-context rename; its full raw type, proof
value, universe parameters, flags and axioms match the exact accepted independent
object modulo bound binder-name alpha conversion only. Three generated implicit
binder names have a module hygiene context/hash change; forall/lam/let names alone
are replaced with Name.anonymous in a structural Lean AST recursion. Every other
node, binderInfo, deBruijn index, constant/free/private name, level and metadata
is unchanged. Both full raw expressions and the initial rejected raw comparison
are retained. Fresh versus default-native canonical raw expressions additionally
match literally. No source/proof was modified or rebuilt for this metadata fix. All other normalized names, owners,
private/internal flags and axioms match the accepted inventory. There is no
old-name overlap, coalescence or user explicit declaration omission.

The direct new-axiom query scope is {count}, not the entire old project again.
The accepted prior 777 integration's complete old standard-axiom audit is reused
at its exact frozen hash. Every old source/object hash and every old name/owner
and safety flag were independently rechecked in both fresh and native loads.
Thus the sixteen historical generated partial compiler implementations are
preserved exactly; they are not hidden by a false global no-partial claim.
This bounded reuse was explicitly approved by root and is distinguished in
both verification files from the direct new declaration audit.

The actual rewritten dependency is
Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CompactEmbeddingFamily.
Its selected canonical native object SHA256 is
{family['object_sha256']}; source SHA256 is
{family['source_sha256']}. Both actual loaders select that exact accepted native
object; neither contains the raw short CompactEmbeddingFamily module. This is
the real dependency identity required by the unified handle consumer, rather
than a shadow source or duplicated raw-library identity.

Fresh and native loader count: {native['actual_loader_count']}. All target loads
are the new fresh files or the real default native files respectively, with no
author/research-short target fallback. Read-only namespace links expose the old
native artifacts; old libraries were reused, not fully rebuilt. All
{len(locks)} unique source/cache/compiler/control inputs stayed fixed.

The actual default Lake build exited {lake['exit_code']} with
{lake['successful_jobs']} successful jobs, no research LEAN_PATH or copied
research objects, and zero new-source warnings. It replayed
{lake['inherited_canonical_source_warning_count']} accepted canonical and
{lake['inherited_reference_warning_count']} reference warnings, plus
{lake['module_system_advisory_count']} module-system advisories. The whole Lake
log therefore is not described as zero diagnostics. Native metadata/ownership
equals fresh and all target objects are genuine native build outputs.

The integrator authored neither target and did not repeat its earlier accepted
independent mathematical review. The full four-source resume-009 review/root
receipt was verified, but only its first two modules were selected. These prove
complete image constancy for fixed-boundary compact-disk isotopies and construct
actual same-disk source homeomorphisms with joint inverse/forward continuity,
the whole formula, zero-time identity, boundary fixation and identity-parameter
normalization. They do not input image equality or the desired homeomorphism.
They do not complete raw handle entry, finite gluing/global fragmentation,
global E-K, Lees/S2, compatible smoothing, Casson/DET or Poincare.

Toolchain: {version}. See promotion.json, fresh-verification.json,
default-lake-build.json, native-verification.json, generated-native/verification.json,
integration-verification.json and FINAL_PROMOTION_FREEZE.json.
'''
(EV/'FINAL_INTEGRATION_REPORT.md').write_text(report)
(EV/'HANDOFF.md').write_text(f'FINAL canonical generic2 PASS:779/{total}, actual new{count}. Exact2 import rewrites+one umbrella; old777/2331artifacts/18857owners+flags preserved. Actual native CompactEmbeddingFamily identity confirmed. Independent source review reused exactly; old std3 evidence reused, new{count} direct axioms/strict-safe. No further promotion. Root acceptance pending.\n')
progress('canonical_generic_two_verified_handoff_ready',status='complete',canonical_source_count=779,canonical_name_owner_count=total,new_compiled_count=count)
files={str(p.relative_to(EV)):sha(p) for p in sorted(EV.rglob('*')) if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and p.name!='FINAL_PROMOTION_FREEZE.json'}
save('FINAL_PROMOTION_FREEZE.json',dict(status='FINAL_IMPORT_ONLY_GENERIC_TWO_SOURCE_PASS',recorded_utc=utc(),files=files,verification_filename='integration-verification.json',actual_canonical_source_count=779,actual_canonical_name_owner_count=total,new_owned_declarations=count,exact_raw_source_hashes=EXPECTED,original_poincare_formalization_complete=False))
print('FINAL GENERIC2 IMPORT_ONLY PASS',779,total,count,flush=True)
