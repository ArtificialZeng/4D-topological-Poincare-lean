"""Freeze the completed three-source canonical/default/native integration."""
from common import *
import subprocess
assert EV.resolve()==INTENDED.resolve()
assert not (EV/'FINAL_PROMOTION_FREEZE.json').exists()
fresh=load(EV/'fresh-verification.json');lake=load(EV/'default-lake-build.json');native=load(EV/'default-native-verification.json')
assert fresh['pass'] and not fresh['staged_only'] and lake['pass'] and native['pass']
plan=load(EV/'manifest.json');reviews={n:peer_record(n) for n in NAMES}
assert all(reviews[r['original_module']]==r['peer_review'] for r in plan['sources'])
old=load(EV/'old742-canonical-source-hashes.json');oldobjects=load(EV/'old742-native-object-hashes.json')
assert all(sha(ROOT/p)==h for p,h in old.items())
assert all(sha(p)==h for p,h in oldobjects.items())
assert all(sha(p)==h for p,h in load(EV/'research-input-hashes.json').items())
actual=source_inventory();assert actual=={**old,**{r['destination']:r['rewritten_sha256'] for r in plan['sources']}}
assert len(actual)==len(old)+len(plan['sources'])==native['actual_canonical_source_count']
assert fresh['loaded_name_owner_count']==native['all_canonical_name_owner_count']
assert fresh['new_compiled_count']==native['new_all_compiled_count']
assert native['all_canonical_name_owner_count']-17413==native['new_all_compiled_count']
counts=native['module_counts'];newcount=native['new_all_compiled_count'];allcount=native['all_canonical_name_owner_count']
version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
final=load(EV/'verification.json')
final.update(dict(pass_=True,status='FINAL_IMPORT_ONLY_PROMOTION_PASS',recorded_utc=utc(),toolchain=version,integration_agent='proper_joint_review',actual_canonical_filesystem_source_count=len(actual),actual_final_canonical_name_owner_count=allcount,old_canonical_source_count=len(old),accepted_baseline_name_owner_count=17413,peer_gates_all_pass_exact_hashes=True,peer_records=reviews,canonical_writes_performed=True,default_lake_executed=True,default_native_census_verified=True,module_counts=counts,new_compiled_count=newcount,new_whole_sources_zero_diagnostics=True,new_source_warning_count=0,inherited_canonical_source_warning_count=lake['inherited_canonical_source_warning_count'],inherited_reference_warning_count=lake['inherited_reference_warning_count'],default_lake_module_system_advisory_count=lake['module_system_advisory_count'],integrator_authored=[],integrator_is_peer_reviewer=False,actual_owner_counts_derived_not_standalone_sums=True,ongoing_consumers=['boundary-fixed actual-cube deformation','nearby regular-immersion compact factorization'],original_poincare_formalization_complete=False))
final['pass']=final.pop('pass_');save('verification.json',final)
rows='\n'.join('| '+r['original_module']+' | '+str(counts[r['module']]['compiled'])+' | '+str(counts[r['module']]['public'])+' | `'+r['source_sha256']+'` |' for r in plan['sources'])
report=f'''# Import-only canonical promotion: Alexander and compact local inverse

PASS. Fresh compilation of the actual three promoted sources and umbrella,
the real default Lake build, and the post-Lake native complete name/owner and
new-declaration/axiom comparison all passed. The final actual filesystem has
**{len(actual)} canonical module sources** and **{allcount:,} compiled names
with owners**, adding **{newcount} actual compiled constants**. These are
native ownership census results, not sums of standalone research counts.

| New module | All compiled | Public | Frozen research source SHA-256 |
| --- | ---: | ---: | --- |
{rows}

The complete old inventory of 742 sources, all its accepted native artifact
families, and the 17,413 old compiled names with their owners are unchanged.
The separately disclosed umbrella modification is exactly two appended
imports: OriginalLocalExtensionAlexander and CompactLocalHomeomorph at their
canonical module paths. ParametricAlexander is imported transitively. Only
the short research import lines in OriginalLocalExtensionAlexander changed;
all three mathematical proof bodies and hypotheses are byte-for-byte retained.
Exact original/promoted hashes and changed lines are in promotion.json.

Both distinct independent peer receipts match the exact hashes authorized by
root, and both root acceptance receipts are checked and locked. The frozen
research proofs, existing evidence, native configuration, and old canonical
proofs were read-only. This integrator authored none of the three sources and
makes no additional mathematical peer-review claim.

The fresh gate began with absent new target outputs and compiled the three
whole canonical sources plus the umbrella. All four had zero warnings and
empty diagnostic logs. The actual loader used its fresh target objects and
accepted old native dependencies exposed through read-only links. No research
short module, author target object, or prepared research object was a fallback.
Every compiled declaration owned by a new module, including all private and
generated constants, was inspected with native Lean.collectAxioms. Only
propext, Classical.choice and Quot.sound are permitted; own axiomatic,
unsafe, partial and implemented_by declarations are rejected. Explicit old
canonical imports provide the complete name/owner census. Existing native
dependencies were reused, not claimed to have been freshly rebuilt.

Actual default Lake exited {lake['exit_code']} with {lake['successful_jobs']}
successful jobs, without research LEAN_PATH or object injection. It reported
**zero new-source warnings**, **{lake['inherited_canonical_source_warning_count']}
inherited canonical-source deprecation**, **{lake['inherited_reference_warning_count']}
inherited reference warnings**, and **{lake['module_system_advisory_count']}
module-system advisories**, with no errors or sorry warnings. Every source
warning line matches the accepted previous default-build log exactly. The
inherited canonical warning is the unchanged ParametricRadialCompactification
mem_setOf_eq deprecation. These warnings are classified separately from the
zero-diagnostic fresh sources; the entire Lake log is not described as clean.
The post-Lake audit loaded actual native targets and reproduced the fresh
census and every new name/owner/axiom record exactly.

The Alexander producer supplies actual joint parameter/real-time/point
continuity and inverse continuity, including time zero, for the existing
rescale operation and the exact original local extension. Its support
conclusion is on the unit time interval; it adds no spatially relative
conclusion. The compact local-homeomorphism theorem produces a genuine open
injectivity/embedding neighborhood of the compact set. These are accepted
prerequisites for the ongoing boundary-fixed actual-cube deformation and
nearby regular-immersion compact factorization consumers. Neither consumer,
the full Edwards--Kirby theorem, nor the original four-dimensional Poincare
formalization is claimed complete here.

Toolchain: {version}. Evidence: verification.json, fresh-verification.json,
default-lake-build.json, default-native-verification.json, complete raw logs,
source/cache hash manifests, and FINAL_PROMOTION_FREEZE.json. Root alone
accepts this promotion and updates top-level state.
'''
(EV/'REPORT.md').write_text(report)
(EV/'HANDOFF.md').write_text(f'''# Root handoff

Three exact import-only canonical additions passed fresh3 plus umbrella,
actual default Lake, and native loader/census/all-new-declaration checks.
Actual totals: {len(actual)} module sources / {allcount} compiled name-owner
pairs, adding {newcount} constants as measured in the canonical context.
All 742 old source/native families and all 17,413 names/owners are unchanged.
Two appended umbrella imports are disclosed in promotion.json. All fresh
sources have zero diagnostics. Lake diagnostics are inherited: one canonical
source deprecation, eighteen reference warnings, plus its separately counted
module-system advisories. See REPORT.md and exact receipts before root
acceptance. Root alone updates top-level state; the original theorem and
ongoing consumers remain incomplete.
''')
progress('canonical_promotion_verified_handoff_ready',status='complete',canonical_writes_performed=True,canonical_source_count=len(actual),canonical_name_owner_count=allcount,new_compiled_count=newcount,new_source_warning_count=0)
files={str(p.relative_to(EV)):sha(p) for p in sorted(EV.rglob('*')) if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and p.name!='FINAL_PROMOTION_FREEZE.json'}
save('FINAL_PROMOTION_FREEZE.json',dict(status='FINAL_IMPORT_ONLY_PROMOTION_PASS',recorded_utc=utc(),canonical_promotion_complete=True,files=files,exact_source_hashes=EXPECTED,actual_canonical_filesystem_source_count=len(actual),actual_final_canonical_name_owner_count=allcount,new_compiled_count=newcount,original_poincare_formalization_complete=False))
print('FINAL_IMPORT_ONLY_PROMOTION_PASS',len(actual),allcount,newcount,flush=True)
