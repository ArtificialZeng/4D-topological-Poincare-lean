"""Write exact preparation or promotion reports; never relabel staged checks as promotion."""
from common import *
import subprocess
IS_PROMOTED = (EV / 'default-native-verification.json').exists()
name = 'FINAL_PROMOTION_FREEZE.json' if IS_PROMOTED else 'FINAL_PREPARATION_FREEZE.json'
assert not (EV / name).exists(), 'Completed freeze records are read-only'
plan = load(EV / ('manifest.json' if IS_PROMOTED else 'manifest-preparation.json'))
check = load(EV / ('default-native-verification.json' if IS_PROMOTED else 'staged-verification.json'))
assert check['pass']
reviews = {n: peer_record(n) for n in NAMES}
assert all(d['status'] == 'PASS' for d in reviews.values())
assert all(reviews[r['original_module']]['sha256'] == r['peer_review']['sha256'] for r in plan['sources'])
old = load(EV / 'old737-canonical-source-hashes.json')
assert all(sha(ROOT / p) == h for p, h in old.items())
assert all(sha(p) == h for p, h in load(EV / 'old737-native-object-hashes.json').items())
actual = source_inventory()
expected = {**old, **{r['destination']: r['rewritten_sha256'] for r in plan['sources']}} if IS_PROMOTED else old
assert actual == expected
counts = check['module_counts']
version = subprocess.check_output([str(TOOL), '--version'], text=True).strip()
status = 'FINAL_IMPORT_ONLY_PROMOTION_PASS' if IS_PROMOTED else 'STAGED_PREPARATION_PASS_CANONICAL_EXECUTION_BLOCKED'
summary = {'pass': IS_PROMOTED, 'preparation_pass': True, 'status': status, 'recorded_utc': utc(),
           'model': 'gpt-6.1-sol', 'reasoning_effort': 'max', 'toolchain': version,
           'actual_canonical_filesystem_source_count': len(actual), 'accepted_baseline_name_owner_count': 17174,
           'peer_gates_all_pass_exact_hashes': True, 'peer_records': reviews,
           'canonical_writes_performed': IS_PROMOTED, 'default_lake_executed': IS_PROMOTED,
           'default_native_census_verified': IS_PROMOTED, 'module_counts': counts,
           'known_mem_setOf_eq_deprecation_warning_count': 1, 'whole_sources_zero_diagnostics': False,
           'integrator_authored': ['ParametricRadialCompactification'], 'integrator_is_peer_reviewer': False,
           'original_poincare_formalization_complete': False,
           'execution_blocker': None if IS_PROMOTED else 'Managed sandbox denied creation of the assigned integration-original-local directory; allowed roots do not include the canonical destinations',
           'evidence': 'default-native-verification.json' if IS_PROMOTED else 'staged-verification.json'}
if not IS_PROMOTED:
    assert sha(FORMAL / 'Poincare4D.lean') == plan['umbrella_before_sha256']
    assert all(not (ROOT / r['destination']).exists() for r in plan['sources'])
    summary['staged_loaded_name_owner_count'] = check['loaded_name_owner_count']
    summary['staged_new_compiled_count'] = check['new_compiled_count']
    summary['actual_final_canonical_name_owner_count'] = 17174
    save('verification.json', summary)
else:
    final = load(EV / 'verification.json')
    final.update(summary)
    final['pass'] = True
    final['actual_final_canonical_name_owner_count'] = check['all_canonical_name_owner_count']
    save('verification.json', final)
rows = '\n'.join('| ' + r['original_module'] + ' | `' + r['source_sha256'] + '` | ' + str(counts[r['module']]['compiled']) + ' | ' + str(counts[r['module']]['public']) + ' |' for r in plan['sources'])
phase = ('The import-only canonical promotion passed the complete fresh five-source/umbrella audit, actual default Lake build, and default-native census/axiom comparison.' if IS_PROMOTED else 'The exact import-only copies passed the staged five-source/umbrella build and native declaration audit. Canonical promotion and the actual default Lake/native gates were not executed: the runtime sandbox denied the explicitly assigned integration directory.')
report = f'''# Original local extension chain: {'promotion' if IS_PROMOTED else 'preparation'} report

{phase}

All four named independent verification records show PASS on the exact five frozen source hashes. This worker authored ParametricRadialCompactification and acts only as integrator here; its nonauthor review is terminal-producers-independent. The other independent reviewers disclose their prerequisite authorship in their own unchanged receipts. No claim of independent review of the entire dependency closure is made by this worker.

| Module | Original source SHA256 | All compiled | Public |
| --- | --- | ---: | ---: |
{rows}

The source filesystem was inventoried before any promotion. The accepted baseline is 737 canonical module files and 17,174 compiled name/owner pairs. The final actual canonical filesystem inventory in this run is **{len(actual)}**. Exact old source hashes, old native artifact-family hashes, and the old name/owner census are preserved. The umbrella is the separately authorized import-only root and is excluded from the 737 module-body inventory.

The exact import mapping and line-by-line differences are in manifest-preparation.json. Only research-short import lines are rewritten to the existing Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby namespace. The sole planned umbrella addition is an import of OriginalLocalExtension, which transitively imports the other four new modules. No proof body, nonempty inclusion witness, actual source object, or hypothesis is changed.

The staged all-compiled total is 239: AlphaConjugatedFamily 68, OriginalTorusFamily 27, SmallTorusLift 76, ParametricRadialCompactification 16, and OriginalLocalExtension 52. Research-short-module peer totals are not copied into the promoted namespace census: anonymous instance names and generated helper ownership depend on the canonical import context. The exact name differences are preserved in peer-versus-staged-declaration-ownership.json and generated-ownership.log; every actual staged declaration is audited.

The native audit enumerates constants by module provenance, including private and generated declarations. It checks Lean.collectAxioms, rejects new axioms, unsafe/partial declarations and implemented_by, and permits only propext, Classical.choice and Quot.sound. The actual loader is checked against the recursively parsed source headers and explicit fresh object paths. No research-short module or previously built research target object is a fallback.

There is exactly one retained whole-source deprecation warning: ParametricRadialCompactification.lean:215:40 uses Set.mem_setOf_eq. Other freshly compiled complete sources, including the umbrella, have zero diagnostics. The source set is **not** described as zero diagnostics. Actual default Lake module-system advisories, if that gate is later run, must be counted separately from this source warning.

The concrete Lean consumer is EdwardsKirbyPeriodization.exists_original_local_extension, imported through the canonical OriginalLocalExtension module. It constructs an actual open neighborhood U of the original cube inclusion and one U-indexed family of whole-space homeomorphisms, with joint forward/inverse continuity, the genuine inclusion identity, exact agreement on the closed unit cube, and forward/inverse fixation outside the strict open three-cube. It does not assume that family as input. The complete parameter/relative deformation theorem and the original topological four-dimensional Poincare formalization remain incomplete.

Toolchain: {version}. Model: gpt-6.1-sol; reasoning effort max. Root retains acceptance and top-level state updates. Raw staged attempts, full source logs, loader/census logs and exact hashes are retained in this new preparation bundle; completed author and earlier promotion evidence remain unchanged.
'''
(EV / 'REPORT.md').write_text(report)
if IS_PROMOTED:
    handoff = '''# Root handoff

The five-source import-only canonical promotion passed. Review verification.json, fresh-verification.json, default-lake-build.json, default-native-verification.json, promotion.json, and FINAL_PROMOTION_FREEZE.json before root acceptance. Old 737 source/native artifact hashes and 17,174 name/owner pairs were carried unchanged; the final exact inventory and census are recorded, not inferred. One known mem_setOf_eq deprecation is explicitly reported.

Root alone updates the top-level formalization state. The integrator authored ParametricRadialCompactification and is not its peer reviewer. The original theorem remains incomplete.
'''
else:
    handoff = '''# Root handoff: execution requires the assigned writable scope

All named independent peer gates are now PASS on exact source hashes. The staged import-only five-source/umbrella audit passed, but canonical mutation, actual default Lake, and default-native final comparison have not been run. The current managed sandbox denied creation of research/parallel_codex/edwards_kirby_periodization/integration-original-local. Canonical files and the completed author evidence remain unchanged.

The next worker needs write access to the explicitly authorized integration directory, the five canonical source destinations, the Poincare4D umbrella import and the necessary native build outputs. This is an environment write restriction, not a request for renewed task authorization.

Copy only common.py, prepare_manifest.py, promote.py, verify_fresh.py, run_default_lake.py, verify_native.py and finalize.py into the newly writable integration-original-local directory. Preserve this complete preparation bundle and its freeze in place. Run these commands from that new directory, in order:

```sh
python3 prepare_manifest.py
python3 promote.py
python3 verify_fresh.py
python3 run_default_lake.py
python3 verify_native.py
python3 finalize.py
```

Do not copy a prepared object into native build storage. The canonical fresh audit compiles the actual five promoted files and umbrella anew, using only accepted old native libraries and its own fresh output prefix. The real default Lake gate uses the unchanged native project configuration and no research LEAN_PATH. The native audit requires exact equality with the fresh census and all new declaration/axiom records. Both baseline and final source totals come from filesystem inventories. Promotion rechecks every exact peer receipt hash immediately before its first canonical write.

Review REPORT.md and verification.json here for actual preparation results. The current canonical baseline remains 737/17,174. The integrator authored ParametricRadialCompactification and is not its peer reviewer. Root owns acceptance and top-level updates; the original theorem remains incomplete.
'''
(EV / 'HANDOFF.md').write_text(handoff)
files = {}
for p in sorted(EV.rglob('*')):
    if not p.is_file() or p.is_symlink() or '__pycache__' in p.parts or p.name == name: continue
    files[str(p.relative_to(EV))] = sha(p)
save(name, {'status': status, 'recorded_utc': utc(), 'canonical_promotion_complete': IS_PROMOTED,
            'files': files, 'exact_source_hashes': EXPECTED, 'actual_canonical_filesystem_source_count': len(actual),
            'original_poincare_formalization_complete': False})
progress('canonical_promotion_verified_handoff_ready' if IS_PROMOTED else 'staged_preparation_verified_execution_blocked',
         status='complete' if IS_PROMOTED else 'blocked_by_runtime_write_scope',
         canonical_writes_performed=IS_PROMOTED, canonical_source_count=len(actual), peer_gate_status={n: 'PASS' for n in NAMES},
         evidence_directory=str(EV), verification=str(EV / 'verification.json'), handoff=str(EV / 'HANDOFF.md'),
         final_freeze=str(EV / name), integrator_authored=['ParametricRadialCompactification'], integrator_is_peer_reviewer=False,
         known_mem_setOf_eq_deprecation_warning_count=1)
print(status, len(actual), flush=True)
