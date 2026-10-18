"""Freeze the completed import-only relative-foundation integration."""
from common import *
import subprocess
assert EV.resolve()==INTENDED.resolve() and not (EV/'FINAL_PROMOTION_FREEZE.json').exists()
fresh=load(EV/'fresh-verification.json');lake=load(EV/'default-lake-build.json');native=load(EV/'default-native-verification.json')
assert fresh['pass'] and not fresh['staged_only'] and lake['pass'] and native['pass']
plan=load(EV/'manifest.json');reviews={n:peer_record(n) for n in NAMES}
assert all(reviews[r['original_module']]==r['peer_review'] for r in plan['sources'])
old=load(EV/'old745-canonical-source-hashes.json');oldobjects=load(EV/'old745-native-object-hashes.json')
assert all(sha(ROOT/p)==h for p,h in old.items())
assert all(sha(p)==h for p,h in oldobjects.items())
assert all(sha(p)==h for p,h in load(EV/'research-input-hashes.json').items())
actual=source_inventory();assert actual=={**old,**{r['destination']:r['rewritten_sha256'] for r in plan['sources']}}
assert len(actual)==len(old)+len(plan['sources'])==native['actual_canonical_source_count']
assert fresh['loaded_name_owner_count']==native['all_canonical_name_owner_count']
assert fresh['new_compiled_count']==native['new_all_compiled_count']
assert native['all_canonical_name_owner_count']-17449==native['new_all_compiled_count']
counts=native['module_counts'];newcount=native['new_all_compiled_count'];allcount=native['all_canonical_name_owner_count']
generated=load(EV/'generated-ownership-difference.json')
assert generated['old_generated_name_owner_preserved'] and generated['peer_census_matches_frozen_independent_receipt']
native_census=load(EV/'default-native-census.json')
assert all(native_census[r['name']]==r['accepted_old_owner'] for r in generated['context_reused_generated_names'])
version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
final=load(EV/'verification.json')
final.update(dict(pass_=True,status='FINAL_IMPORT_ONLY_PROMOTION_PASS',recorded_utc=utc(),toolchain=version,integration_agent='proper_joint_review',actual_canonical_filesystem_source_count=len(actual),actual_final_canonical_name_owner_count=allcount,old_canonical_source_count=len(old),accepted_baseline_name_owner_count=17449,peer_gates_all_pass_exact_hashes=True,peer_records=reviews,canonical_writes_performed=True,default_lake_executed=True,default_native_census_verified=True,module_counts=counts,new_compiled_count=newcount,new_whole_sources_zero_diagnostics=True,new_source_warning_count=0,inherited_canonical_source_warning_count=lake['inherited_canonical_source_warning_count'],inherited_reference_warning_count=lake['inherited_reference_warning_count'],default_lake_module_system_advisory_count=lake['module_system_advisory_count'],integrator_authored=[],integrator_peer_reviewed_targets=['OriginalCubeDeformation'],actual_owner_counts_derived_not_standalone_sums=True,scope='Import-only integration of accepted local collar, compact factorization, radial fixed-exterior, and k=0 cube-deformation foundations; no full relative-handle, global S2 or Poincare completion claim',original_poincare_formalization_complete=False))
final['pass']=final.pop('pass_');save('verification.json',final)
final['generated_ownership_difference']=generated
save('verification.json',final)
rows='\n'.join('| '+r['original_module']+' | '+str(counts[r['module']]['compiled'])+' | '+str(counts[r['module']]['public'])+' | `'+r['source_sha256']+'` |' for r in plan['sources'])
report=f'''# Accepted local foundations: import-only canonical integration

PASS for the integration and preservation gates. The accepted local
mathematical results below are now available through the canonical umbrella;
their mathematical scope and outstanding consumers remain unchanged. The
five whole new sources and umbrella passed fresh compilation, the actual
default Lake build, and post-Lake native loader/name-owner/declaration/axiom
comparison. All 745 prior source bodies and native artifact families, and all
17,449 prior names with exact owners, remain unchanged.

The actual source inventory is {len(actual)} canonical module files; the
actual native census is {allcount:,} names with owners, with {newcount} new
compiled constants. These numbers describe verification scope and are not a
measure of completion of the Poincare formalization. Counts come from actual
compiled module ownership, including private and generated declarations,
rather than sums of standalone research counts.

| Promoted source | All compiled | Public | Frozen research source SHA-256 |
| --- | ---: | ---: | --- |
{rows}

RadialFixedExterior has eight actual new declarations here. Its standalone
peer census also counted the generated `Homeomorph.radialCompactification.congr_simp`.
That name is already owned by the accepted old ParametricRadialCompactification
module in this canonical import context, and its old owner remains unchanged.
All eight explicit radial theorems are newly compiled and audited. The exact
frozen-peer/canonical ownership comparison is in generated-ownership-difference.json.

## Exact changes, authority, and roles

Only the research-short import lines listed in promotion.json were rewritten.
All five proof bodies, declarations, hypotheses and geometric witnesses were
retained byte-for-byte. Four root imports were appended to the umbrella:
HandleCollarExample, NearbyRegularImmersion, RadialFixedExterior, and
OriginalCubeDeformation at their canonical paths. HandleCollarStraightening is
imported through the example. The two collar sources, radial source and cube
source use the existing EdwardsKirby directory; NearbyRegularImmersion uses
the existing OpenImmersion directory.

All four distinct independent verification receipts and all four root
acceptance receipts were checked at exact hashes before the first canonical
write. The root-accepted745/17449 baseline and its fixed evidence were also
checked. Frozen research proofs and receipts, existing canonical proof files,
and native build configuration were read-only. This integrator authored none
of the mathematical sources. It previously provided the separate independent
OriginalCubeDeformation review; that role is explicitly disclosed in the
receipts and integration metadata. The present run is an integration and
preservation check, not an additional independent mathematical review.

## Verification and diagnostics

The fresh gate compiled the actual five canonical whole sources and umbrella
from absent new target outputs. All six logs are empty: zero warnings and
zero diagnostics. Actual loaded target objects were required to be the fresh
outputs. All other imports were identified accepted native objects exposed
through read-only links. No research-short module, author/development target
object, or prepared research object was a loader fallback.

Native Lean ownership enumeration inspected every constant owned by each new
module, including all private/generated/public constants. Lean.collectAxioms
permits only propext, Classical.choice and Quot.sound; own axiomatic, unsafe,
partial and implemented_by declarations are rejected. Explicit old canonical
imports provide a complete old-name/owner census. Source/cache/configuration
hashes and the actual loader are checked before and after the gates. Existing
native dependencies were reused, not claimed to have been freshly rebuilt.

Actual default Lake exited {lake['exit_code']} and reported
{lake['successful_jobs']} successful jobs, with no research LEAN_PATH or
injected prepared objects. It reported **zero new-source warnings**, exactly
**{lake['inherited_canonical_source_warning_count']} inherited canonical
source deprecation** and **{lake['inherited_reference_warning_count']} inherited
reference warnings**, plus **{lake['module_system_advisory_count']} module-system
advisories**. All 19 source-warning lines match the accepted prior build
exactly. The inherited canonical warning remains the accepted
ParametricRadialCompactification mem_setOf_eq deprecation. There were no errors
or sorry warnings. The full Lake build is not described as zero diagnostics.
The final native audit loaded the actual default-built objects and matched
every new name/owner/axiom record and the complete census to the fresh run.

## Mathematical scope remains local

- The collar source supplies the actual initial attaching-side collar
  deformation for the standard 1-handle, with full source-boundary
  preservation. Its example is an actual nonidentity coordinate-mixing input.
  It does not supply the full relative-handle identity endpoint or relative
  periodized torus/bounded-lift construction.
- NearbyRegularImmersion supplies the actual compact rectangular-neighborhood
  factorization of the same f/g and the normalized whole base slice, with an
  open total branch embedding under the genuine regular total-map assumption.
  An all-source metric-tolerance theorem, Theorem B and global S2 remain
  separate obligations.
- RadialFixedExterior proves preservation for actual full-dimensional radial
  compactification/rescaling of outward-invariant fixed exteriors and closed
  coordinate slabs. A bounded whole-space input fixing that exterior remains
  a genuine assumption; this does not construct a relative torus lift.
- OriginalCubeDeformation supplies the actual k=0 compact-open cube deformation,
  derived full ambient boundary margin and arbitrary open-Q full-time control.
  It supplies no attaching-side k=1 spatial relativity or global fragmentation.

The full Edwards--Kirby/global S2 consumers and the original four-dimensional
Poincare formalization remain incomplete. Root alone accepts this integration
and updates top-level state.

Toolchain: {version}. Evidence: verification.json, fresh-verification.json,
default-lake-build.json, default-native-verification.json, promotion.json,
complete compiler/loader/audit logs and source/cache hashes, and
FINAL_PROMOTION_FREEZE.json.
'''
(EV/'REPORT.md').write_text(report)
(EV/'HANDOFF.md').write_text(f'''# Root handoff

The five exact import-only local-foundation additions passed fresh5 plus
umbrella, actual default Lake, and native loader/census/all-new-constant checks.
Old 745 source/native families and all 17,449 names/owners are fixed. Actual
new compiled constants: {newcount}; actual source inventory {len(actual)} and
native census {allcount} are verification-scope facts, not completion metrics.
All new whole-source logs are empty. The actual Lake build's inherited 19
source warnings and module-system advisories are separately classified in the
receipts. Review REPORT.md, verification.json and FINAL_PROMOTION_FREEZE.json
before root acceptance. Four appended umbrella imports are disclosed.

The integrator previously peer-reviewed OriginalCubeDeformation and authored
none of these mathematical sources. Frozen originals and receipts remain
unchanged. Full relative-handle, global S2 and Poincare conclusions remain
unproved; root alone updates top-level state.
''')
progress('canonical_promotion_verified_handoff_ready',status='complete',canonical_writes_performed=True,canonical_source_count=len(actual),canonical_name_owner_count=allcount,new_compiled_count=newcount,new_source_warning_count=0,scope='Accepted local foundations integrated; no mathematical completion percentage inferred')
files={str(p.relative_to(EV)):sha(p) for p in sorted(EV.rglob('*')) if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and p.name!='FINAL_PROMOTION_FREEZE.json'}
save('FINAL_PROMOTION_FREEZE.json',dict(status='FINAL_IMPORT_ONLY_PROMOTION_PASS',recorded_utc=utc(),canonical_promotion_complete=True,files=files,exact_source_hashes=EXPECTED,actual_canonical_filesystem_source_count=len(actual),actual_final_canonical_name_owner_count=allcount,new_compiled_count=newcount,integrator_peer_reviewed_targets=['OriginalCubeDeformation'],original_poincare_formalization_complete=False))
print('FINAL_IMPORT_ONLY_PROMOTION_PASS',len(actual),allcount,newcount,flush=True)
