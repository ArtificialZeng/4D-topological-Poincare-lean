"""Finalize only the actually completed canonical/default-Lake/native gates."""
from common import *
import subprocess

assert EV.resolve() == INTENDED.resolve()
assert not (EV / 'FINAL_PROMOTION_FREEZE.json').exists()
plan = load(EV / 'manifest.json')
fresh = load(EV / 'fresh-verification.json')
lake = load(EV / 'default-lake-accepted.json')
native = load(EV / 'default-native-verification.json')
assert fresh['pass'] and not fresh['staged_only'] and lake['pass'] and native['pass']
reviews = {name: peer_record(name) for name in NAMES}
assert all(row['status'] == 'PASS' for row in reviews.values())
for row in plan['sources']:
    assert reviews[row['original_module']]['sha256'] == row['peer_review']['sha256']
old = load(EV / 'old737-canonical-source-hashes.json')
oldobjects = load(EV / 'old737-native-object-hashes.json')
assert all(sha(ROOT / path) == digest for path, digest in old.items())
assert all(sha(path) == digest for path, digest in oldobjects.items())
assert all(sha(path) == digest for path, digest in load(EV / 'research-input-hashes.json').items())
actual = source_inventory()
expected = {**old, **{row['destination']: row['rewritten_sha256'] for row in plan['sources']}}
assert actual == expected
assert len(actual) == native['actual_canonical_source_count'] == 742
assert native['all_canonical_name_owner_count'] == 17413
assert native['new_all_compiled_count'] == fresh['new_compiled_count'] == 239
counts = native['module_counts']
version = subprocess.check_output([str(TOOL), '--version'], text=True).strip()
final = load(EV / 'verification.json')
final.update(dict(
    pass_=True, status='FINAL_IMPORT_ONLY_PROMOTION_PASS', recorded_utc=utc(),
    integration_agent='proper_joint_review', toolchain=version,
    actual_canonical_filesystem_source_count=len(actual),
    actual_final_canonical_name_owner_count=native['all_canonical_name_owner_count'],
    accepted_baseline_name_owner_count=17174,
    peer_gates_all_pass_exact_hashes=True, peer_records=reviews,
    canonical_writes_performed=True, default_lake_executed=True,
    default_native_census_verified=True, module_counts=counts,
    known_mem_setOf_eq_source_deprecation_warning_count=1,
    whole_sources_zero_diagnostics=False,
    default_lake_module_system_advisory_count=lake['module_system_advisory_count'],
    inherited_reference_warning_count=lake['inherited_reference_warning_count'],
    integrator_authored=[], integrator_is_peer_reviewer=False,
    original_bundle_preparer_authored=['ParametricRadialCompactification'],
    root_original_local_acceptance=reviews['OriginalLocalExtension']['root_acceptance'],
    original_poincare_formalization_complete=False))
final['pass'] = final.pop('pass_')
save('verification.json', final)
rows = '\n'.join('| ' + row['original_module'] + ' | ' +
    str(counts[row['module']]['compiled']) + ' | ' +
    str(counts[row['module']]['public']) + ' | `' + row['source_sha256'] + '` |'
    for row in plan['sources'])
report = f'''# Import-only canonical promotion: original local extension chain

PASS. The five promoted whole sources and the umbrella compiled afresh, the
actual unchanged-project default Lake build passed, and the native loader,
all-canonical name/owner census, and every new compiled declaration/axiom
record matched the fresh check. The actual final filesystem has **742**
canonical module sources and **17,413** compiled name/owner pairs. The five
new modules contribute **239** compiled constants, including private and
generated declarations.

| New module | All compiled | Public | Frozen research source SHA-256 |
| --- | ---: | ---: | --- |
{rows}

The complete 737-source baseline remains byte-for-byte fixed. Its old native
artifact families and all 17,174 old compiled names with their exact owners
remain unchanged. The separately disclosed umbrella change is one appended
import of `Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OriginalLocalExtension`.
Each new canonical proof source differs from its frozen accepted research
source only in the exact import lines listed in `promotion.json`. No proof
body, hypothesis, witness, or mathematical conclusion was edited. The five
frozen research sources, peer receipts, prior acceptance records, native
configuration, and old canonical source files were read-only.

All four distinct independent peer receipts are PASS for the exact five
source hashes. The exact OriginalLocalExtension root acceptance is also
checked and locked. Some peer reviewers authored earlier prerequisites, as
disclosed in their unchanged receipts. This integrator authored none of these
five proof sources and makes no new independent mathematical peer-review
claim. The original preparation-bundle author wrote
ParametricRadialCompactification; that authorship is kept distinct from this
canonical integration.

The fresh gate compiled the actual five promoted files plus the umbrella from
absent new outputs. Existing accepted native dependencies were reused through
read-only native artifact links; no research-short module or prepared target
object was a loader fallback. Native Lean module ownership enumeration checks
every new private/generated/public constant with `Lean.collectAxioms`, permits
only `propext`, `Classical.choice`, and `Quot.sound`, and rejects own axiomatic,
unsafe, partial, or `implemented_by` declarations. All old canonical modules
are explicitly imported for the name/owner census. The real default Lake
build used no research LEAN_PATH and no injected prepared objects; it exited
{lake['exit_code']} and reported {lake['successful_jobs']} successful jobs.
The post-Lake audit loaded the actual native objects and reproduced the fresh
census and all new declaration/axiom records exactly.

There is **one retained mathematical-source deprecation warning** per fresh
whole-source pass: ParametricRadialCompactification.lean:215:40 uses
`Set.mem_setOf_eq`. The actual first default Lake build reported the same one
source warning, **18 inherited reference warning replays**, and
**{lake['module_system_advisory_count']} module-system advisories**, with no
unknown new-source warnings, sorry warnings, or errors. All 18 reference
warning lines match the root-accepted previous default build exactly, and
every old source/native/tracked hash is unchanged. The bundle's original
diagnostic wrapper exited one because it did not account for inherited
warnings; its failed classifier receipt and the actual successful build log
are preserved unchanged. `default-lake-accepted.json` records the explicit
reconciliation; the actual Lake build was run once and exited zero. These are
separate diagnostic categories; the full source set is not described as zero
diagnostics. All other fresh whole sources and the umbrella had empty
diagnostic logs.

Counts are the actual ownership census, not sums of standalone research
counts. Generated helper names and owners depend on the canonical import
context. The frozen preparation bundle records that context difference;
`fresh-module-counts.json` and `default-native-declarations.json` record the
actual promoted context independently.

The concrete consumer `EdwardsKirbyPeriodization.exists_original_local_extension`
is imported through the canonical root. It constructs a genuine open
neighborhood of the original inclusion and a whole-space homeomorphism family
with joint forward/inverse continuity, inclusion identity, exact original-map
agreement on the closed unit cube, and both directions fixed outside the
strict three-cube. The full parameter/relative deformation theorem and the
original topological four-dimensional Poincare formalization remain incomplete.

Toolchain: {version}. Evidence: `verification.json`, `fresh-verification.json`,
`default-lake-build.json`, `default-lake-accepted.json`,
`default-native-verification.json`, complete raw
logs, exact import-only promotion manifest, source/cache hash manifests, and
`FINAL_PROMOTION_FREEZE.json`. Root alone accepts the promotion and updates
top-level formalization state.
'''
(EV / 'REPORT.md').write_text(report)
(EV / 'HANDOFF.md').write_text('''# Root handoff

The exact five-source import-only promotion passed fresh5 plus umbrella,
actual default Lake, and the native complete census/declaration comparison.
Actual canonical totals are 742 module sources and 17,413 compiled names with
owners, adding 239 constants. Old 737 sources/native artifact families and
17,174 names/owners are unchanged; the umbrella's single appended import is
disclosed separately. One new-source deprecation, 18 exact inherited reference
warning replays, and 1,413 module-system advisories are counted separately.
The actual Lake build exited zero; the initially failed diagnostic classifier
receipt is preserved and explicitly reconciled in default-lake-accepted.json.
Review verification.json and FINAL_PROMOTION_FREEZE.json before root
acceptance. Frozen research proofs and all peer receipts are unchanged.

Root alone updates top-level state. The original theorem remains incomplete.
''')
progress('canonical_promotion_verified_handoff_ready', status='complete',
         canonical_writes_performed=True, canonical_source_count=len(actual),
         canonical_name_owner_count=native['all_canonical_name_owner_count'],
         new_compiled_count=239, peer_gate_status={name: 'PASS' for name in NAMES},
         known_source_deprecation_warning_count=1,
         default_lake_module_system_advisory_count=lake['module_system_advisory_count'])
files = {str(path.relative_to(EV)): sha(path) for path in sorted(EV.rglob('*'))
         if path.is_file() and not path.is_symlink() and '__pycache__' not in path.parts
         and path.name != 'FINAL_PROMOTION_FREEZE.json'}
save('FINAL_PROMOTION_FREEZE.json', dict(
    status='FINAL_IMPORT_ONLY_PROMOTION_PASS', recorded_utc=utc(),
    canonical_promotion_complete=True, files=files, exact_source_hashes=EXPECTED,
    actual_canonical_filesystem_source_count=len(actual),
    actual_final_canonical_name_owner_count=native['all_canonical_name_owner_count'],
    original_poincare_formalization_complete=False))
print('FINAL_IMPORT_ONLY_PROMOTION_PASS', len(actual), native['all_canonical_name_owner_count'], flush=True)
