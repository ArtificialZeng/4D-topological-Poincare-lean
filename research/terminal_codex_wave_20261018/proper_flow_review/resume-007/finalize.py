"""Final local integration evidence; never changes mathematical input files."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3]
FORMAL=ROOT/'stable435/formal'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')

def main():
    assert not (HERE/'FINAL_INTEGRATION_FREEZE.json').exists(),'Preserve final frozen evidence'
    sf=load(HERE/'STAGED_FREEZE.json')
    for p,h in sf['files'].items():assert sha(HERE/p)==h,('staged artifact changed',p)
    ev=HERE/sf['staged_gate'];v=load(ev/'verification.json');assert v['pass_gate']
    plan=load(HERE/'candidate-manifest.json');decls=load(ev/'all-owned-declarations.json')
    rc=load(HERE/'receipt-inventory.json')
    assert rc['root_receipts_complete'] and rc['all_candidate_sources_matched']
    native=(load(HERE/'canonical-verification.json') if (HERE/'canonical-verification.json').exists() else None)
    blocked=None
    attempts=sorted(HERE.glob('promotion-attempt-*.json'))
    if attempts:
        d=load(attempts[-1])
        if d['status']=='PRECISE_CANONICAL_PROMOTION_WRITE_BLOCKED':blocked=d
    complete=bool(native and native['pass_gate'])
    assert complete or blocked,'Finish actual canonical gate or record an exact write blocker before finalizing'
    current={str(p.relative_to(ROOT)):sha(p) for p in (FORMAL/'Poincare4D').rglob('*.lean')}
    old=load(HERE/'baseline/canonical779-source-hashes.json')
    assert all(current[p]==h for p,h in old.items())
    if complete:
        assert len(current)==860
        status='CANONICAL_LASHOF_C_INTEGRATION_MECHANICAL_PASS_ROOT_ACCEPTANCE_SEPARATE'
    else:
        assert blocked and not blocked['canonical_mathematical_writes_performed'] and not blocked['umbrella_changed']
        assert current==old and len(current)==779
        status='STAGED_LASHOF_C_PASS_CANONICAL_WRITE_BLOCKED'
    before=load(ev/'hashes-after.json');allowed=set()
    if complete:
        allowed=set(load(HERE/'canonical-expected-umbrella-cache-changes.json'))
    for p,h in before.items():
        if p not in allowed:assert sha(p)==h,('readonly input changed',p)
    for r in plan['sources']:
        assert sha(ROOT/r['source'])==r['source_sha256']
        assert sha(ROOT/r['candidate'])==r['candidate_sha256']
    rows=['module\tname\tpublic\tprivate\tgenerated_nonprivate\taxioms']
    for d in sorted(decls,key=lambda r:(r['module'],r['name'])):
        rows.append('\t'.join([d['module'],d['name'],str(not d['internal']).lower(),
            str(d['private']).lower(),str(d['internal'] and not d['private']).lower(),','.join(sorted(d['axioms']))]))
    (HERE/'ALL_OWNED_DECLARATIONS.tsv').write_text('\n'.join(rows)+'\n')
    counts=['module\tall_owned\tpublic\tprivate\tgenerated_nonprivate']
    for r in plan['sources']:
        dd=[d for d in decls if d['module']==r['module']]
        counts.append('\t'.join(map(str,[r['module'],len(dd),sum(not d['internal'] for d in dd),
            sum(d['private'] for d in dd),sum(d['internal'] and not d['private'] for d in dd)])))
    (HERE/'MODULE_COUNTS.tsv').write_text('\n'.join(counts)+'\n')
    objects=load(ev/'fresh-object-artifacts.json')
    assert all(sha(p)==h for p,h in objects.items())
    save(HERE/'OBJECT_MANIFEST.json',dict(staged_fresh_artifacts=objects,
        staged_cache_selection_manifest_sha256=sha(HERE/'staged-cache-selections.json'),
        staged_native_loader_sha256=sha(ev/'actual-loader.json'),
        canonical_native_objects=(load(HERE/'canonical-actual-loader.json') if complete else None),
        old_objects_reused_not_fresh=True))
    save(HERE/'MECHANICAL_PROVENANCE.json',dict(
        accepted_shared_header_comment_cache_helpers=dict(source=str(HERE.parent/'verify.py'),sha256=sha(HERE.parent/'verify.py'),functions=['clean','imports','family']),
        prior_integration_reference='research/mainline_integration_20261018/{REPORT.md,promotion.json,integrate.py,verify.py}',
        exact_accepted_baseline='research/parallel_codex/edwards_kirby_finite_gluing/integration-image-reparam/root-acceptance.json',
        infrastructure_reuse_is_not_independent_mathematical_review=True,
        integrator_authored_prerequisite=['LashofHandleContract'],
        integrator_previously_reviewed_prerequisite=['SourceReparametrization'],
        initial_inventory_correction='The last two baseline promoted objects are bound by its accepted default-native-new-object-hashes.json, not its input-cache hash table. No Lean or canonical write occurred in the failed initial receipt inventory.',
        no_children_or_external_messages=True,no_network_submission=True,no_auth_config_or_security_changes=True))
    summary=dict(status=status,recorded_utc=datetime.now(timezone.utc).isoformat(),
        mechanical_integration_gate=True,independent_math_review_not_repeated=True,
        all_exact_semantic_root_receipts_present=True,root_receipt_packs=len(rc['packs']),
        original_recursive_research_sources=81,source_lines=9933,promoted_source_body_edits=0,
        original_research_graph_headers=6115,staged_umbrella_graph_headers=7808,
        native_cache_modules=7726,additional_exact_accepted_reference_modules=7,
        fresh_whole_mathematical_compiles=81,fresh_umbrella_compiles=1,
        all_fresh_source_logs_zero_diagnostics=True,all_owned_new=len(decls),
        public=sum(not d['internal'] for d in decls),private=sum(d['private'] for d in decls),
        generated_nonprivate=sum(d['internal'] and not d['private'] for d in decls),
        all_new_collectAxioms_std3_and_strict_safety_pass=True,
        own_axioms_unsafe_partial_implemented_by=False,
        endpoint='LashofCubeExtension.theoremCOpenEuclidean',
        endpoint_exact_type='LashofHandleContract.TheoremCOpenEuclideanInput',
        endpoint_closed_no_input_hypotheses=True,
        accepted_old_canonical_sources=779,accepted_old_name_owners=18901,
        actual_canonical_sources=len(current),staged_candidate_canonical_sources=860,
        staged_candidate_names=18901+len(decls),
        actual_names=(18901+len(decls) if complete else 18901),
        old_all_axioms_not_requeried=True,
        all_779_old_mathematical_bodies_unchanged=True,
        all_81_frozen_original_sources_unchanged=True,
        unchanged_staged_input_hashes=len(before)-len(allowed),
        only_expected_umbrella_cache_changes=len(allowed),
        canonical_promotion_performed=complete,actual_default_lake_target_run=complete,
        canonical_native_gate_pass=complete,canonical_write_blocker=blocked,
        staged_verification_sha256=sha(ev/'verification.json'),
        staged_freeze_sha256=sha(HERE/'STAGED_FREEZE.json'),
        original_theorem_proved=False,TheoremB_proved=False,S2_proved=False,
        submitted=False,root_canonical_acceptance_separate=True)
    save(HERE/'verification.json',summary)
    receipt_lines=[]
    for r in rc['packs']:
        receipt_lines.append(f"| {r['label']} | `{Path(r['receipt']).relative_to(ROOT)}` | `{r['receipt_sha256']}` |")
    disposition=(
        f"The exact 81 candidate files and one umbrella import were promoted. The actual default canonical Lake target and native new-only gate passed. Canonical now has 860 mathematical sources and {18901+len(decls):,} names/owners, combining the preserved accepted 18,901-name census with {len(decls):,} newly queried declarations. Root's independent integration gate and canonical acceptance remain separate."
        if complete else
        "The staged candidate passed, but canonical promotion could not be executed in this terminal's write surface. The precise first write failed before any canonical mathematical file or umbrella changed. Canonical remains the accepted 779-source/18,901-name baseline; 860 is the candidate count, not the canonical count. The actual canonical Lake target was not run. The candidate and guarded promotion/Lake runners remain complete and reviewable.")
    block_text=(f"\nThe attempted write was rejected with `{blocked['error_type']}: {blocked['error']}`. No permission, authentication, sandbox or security setting was changed and no alternate write route was attempted.\n" if blocked else '')
    report=f'''The bounded integration status is **{status}**.

{disposition}
{block_text}
This is integration of the named actual open-Euclidean4 Lashof Theorem C closure. It is not a new independent semantic review or a new mathematical proof of the 81 sources. Exact ROOT_ACCEPTED nonauthor semantics are reused, and the current integrator's fresh gate checks the import-only canonical candidate. The integrator authored the old LashofHandleContract prerequisite and previously reviewed SourceReparametrization; both have separate root-accepted peer evidence.

The public endpoint remains exactly:

```lean
theorem LashofCubeExtension.theoremCOpenEuclidean :
    LashofHandleContract.TheoremCOpenEuclideanInput
```

The native reader requires that exact constant type, no level parameters or input binders, and theorem status. It freezes the full raw type and proof value and prints the expanded contract. The `Input` suffix is retained for compatibility; this endpoint is a closed proof of that proposition, not a theorem assuming it. The proof genuinely constructs all cubical dimensions and supplies that proved result to the prior conditional adapter. The five root sources, OneParameterAmbientExtension and the exact TheoremCAdapter logic were read to map this endpoint; independent mathematical acceptance of the whole producer closure belongs to the named peer/root receipts below.

The contract retains the original whole Cube k × unitInterval parameter space, original open Euclidean4 ambient Ω, compact C⊆Ω and nested open source U⊆Ω. The given total regular family is injective and normalized only at the zero vertex. The output is an actual parameter-preserving total homeomorphism, hence a jointly continuous inverse, one compact support and one common open neighborhood of C on which it equals the original family for every parameter.

The precise dependency chain uses the actual finite PL/derived-cell/handle geometry and actual finite compact deformation, compact-support injective-isotopy image constancy, actual jointly continuous source reparametrization and inverse agreement, identity extension/local ambient extension, restriction/recentering, actual finite interval pasting and time-cover assembly, compact-parameter uniform local time, and actual base-path normalization/restoration. The five endpoint sources perform the cube-dimension induction. No theorem-input assumption is added during integration.

The current relative CubicalIndexOneHandleInput remains a different, unproved consumer: it prescribes the entire time-zero front and a separately supplied attaching-family germ. No C-to-relative-B theorem, S2, smoothing realization or original Poincare completion is claimed. The frozen original formalization remains incomplete and unsubmitted.

The exact closure and source correspondence are in candidate-manifest.json, module-map.json, research-closure.json and original-recursive-headers.json. There are 6,115 original headers and 81 research mathematical sources, totaling 9,933 lines. Every research body was compared with every one of the 779 existing canonical bodies after removing only imports; no already-promoted identical source was found under another name. Every candidate is then checked by exact reversible import substitution, including whitespace. There is no namespace/declaration/proof-body edit, no naming collision workaround and no copied auditor module. The single umbrella addition is `{plan['umbrella_added_import']}`.

The map places the actual E-K finite/handle/deformation producers under OpenImmersion.EdwardsKirby, general ambient/restriction/reparametrization producers under OpenImmersion.Ambient, and the exact contract/time/cube/C consumer under OpenImmersion.Lashof. These are all actual recursive dependencies of TheoremC; unrelated research is excluded. The original research and prior canonical mathematical bodies are preserved.

The accepted baseline receipt binds 779 sources/18,901 names. Its final freeze, all source bytes, 2,340 canonical object/cache artifacts and exact tool/config/umbrella identities were matched. Its 18,901 old axiom queries are reused through those fixed physical inputs rather than repeated.

All 12 required root receipt packs are present. Seventy-six predecessor sources and five endpoint sources match exact accepted source/physical-object pairs. The first matching accepted peer remains the selection, and equal-byte accepted alternatives are recorded. Author and development targets never substitute for accepted receipts or enter the staged loader for promoted modules. accepted-source-object-provenance.json, receipt-inventory.json and accepted-receipt-artifact-locks.json preserve the actual selections and hashes.

| Pack | Exact root receipt | SHA-256 |
| --- | --- | --- |
{chr(10).join(receipt_lines)}

Seven native reference modules are additional to the baseline loader: BallInterior, BallRegularClosed, BallStarring, ConePairExtension, ConeSphereBoundary, DerivedNeighborhoodCells and StarSubdivision, all under DifferentialGeometry.Topology.PiecewiseLinear. Their exact original source/physical-object pairs are already accepted through the local-ambient/finite-deformation closure. They are separately enumerated in additional-accepted-reference-inputs.json. Their staged physical objects may live in accepted research reference-build directories; they are native reference modules, never promoted research-mathematics fallbacks. No reference source is edited and no reference library was rebuilt for the staged gate.

Official Lean 4.35.0 freshly compiled all 81 complete mathematical sources plus the candidate umbrella, in real dependency order, into an initially empty output prefix. All 82 source logs are empty. The only old object prefix is a per-file enumerated full namespace overlay of accepted cache families. There is no author/development target prefix, short research target import or promoted-module fallback.

The native header/findOLean sets agree on exactly 7,808 modules: 82 fresh outputs and 7,726 reused native/cache modules. The command-reader imports add zero modules to that graph. Actual physical loader identities and all available cache families are frozen. Every new public/private/generated constant is queried using the actual owner index and setExporting false: **{len(decls):,} total, {summary['public']:,} public, {summary['private']:,} private and {summary['generated_nonprivate']:,} other generated**. Only propext, Classical.choice and Quot.sound occur; own axioms, unsafe/partial declarations and implemented_by are rejected. No old-universe safety/axiom census is rerun. ALL_OWNED_DECLARATIONS.tsv and MODULE_COUNTS.tsv give the actual complete census.

The staged input lock contains {len(before):,} hashes for actual sources, objects/families, exact receipts/frozen evidence, tools, configs and gate code; before/after are equal. The final check preserves all except any explicitly recorded rebuilt umbrella cache files in a completed canonical run. The endpoint has the exact closed contract type. SOURCE_FREEZE.json, OBJECT_MANIFEST.json, STAGED_FREEZE.json and FINAL_INTEGRATION_FREEZE.json bind the precise evidence.

Mechanical infrastructure reuses the accepted comment/header/cache helpers in proper_flow_review/verify.py and the prior integration gate patterns. That mechanically shared infrastructure is distinct from independent mathematics. MECHANICAL_PROVENANCE.json also records the initial receipt-inventory cache-table correction; it compiled no Lean source and wrote no canonical file. Root acceptance of this integration is a later separate action.
'''
    (HERE/'REPORT.md').write_text(report)
    (HERE/'HANDOFF.md').write_text(
        f"Status: {status}.\n\n"+disposition+"\n\n"
        "See REPORT.md, verification.json, STAGED_FREEZE.json, candidate-manifest.json and the full fresh logs. "
        "The guarded commands are python3 -B promote.py, followed by python3 -B run_canonical.py; "
        "they require the exact frozen candidate and accepted receipt set and do not authorize any source repair. "
        "Root/another assigned reviewer owns the separate independent integration gate and root acceptance. "
        "No Theorem B/S2/Poincare completion or submission is claimed.\n")
    include={p for p in HERE.rglob('*') if p.is_file() and not p.is_symlink()
             and not any(x in p.relative_to(HERE).parts for x in ['readonly-cache','__pycache__'])}
    exclude={'events.jsonl','process.json','previous-process.json','stderr.log','exit.json',
             'FINAL_INTEGRATION_FREEZE.json','artifact-sha256.json'}
    include={p for p in include if p.name not in exclude}
    artifacts={str(p.relative_to(HERE)):sha(p) for p in sorted(include)}
    save(HERE/'artifact-sha256.json',artifacts)
    save(HERE/'FINAL_INTEGRATION_FREEZE.json',dict(status=status,recorded_utc=datetime.now(timezone.utc).isoformat(),
        verification_sha256=sha(HERE/'verification.json'),report_sha256=sha(HERE/'REPORT.md'),
        artifact_manifest_sha256=sha(HERE/'artifact-sha256.json'),files=artifacts,
        canonical_promotion_complete=complete,root_acceptance_separate=True,
        original_poincare_formalization_complete=False))
    print(status,'FROZEN',len(artifacts),'artifacts; verification SHA256',sha(HERE/'verification.json'),flush=True)

if __name__=='__main__':main()
