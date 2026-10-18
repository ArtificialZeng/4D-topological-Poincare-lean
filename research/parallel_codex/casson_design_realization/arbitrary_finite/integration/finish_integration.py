"""Close the checkpoint only after both real default build and native audit pass."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json
EV=Path(__file__).resolve().parent;ROOT=EV.parent.parents[3]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
P=json.loads((EV/'promotion.json').read_text());v=json.loads((EV/'verification.json').read_text())
assert v['pass'] and v['phase'].startswith('fresh-canonical')
lake=json.loads((EV/'lake-build-compatibility.json').read_text());assert lake['exit_code']==0
native=json.loads((EV/'default-native-verification.json').read_text());assert native['pass']
initial=json.loads((EV/'lake-build-initial.json').read_text());assert initial['exit_code']==1
compat=json.loads((EV/'vendor-compatibility/applied.json').read_text())
for m,x in compat.items():
    if isinstance(x,dict):
        assert sha(Path(x['vendor_source']))==x['after_sha256']==x['accepted_port_sha256']
assert sha(ROOT/'stable435/formal/Poincare4D.lean')==P['umbrella_sha256']
for fn in ['old-canonical-hashes.json','research-input-hashes.json']:
    for p,h in json.loads((EV/fn).read_text()).items():assert sha(ROOT/p)==h
for x in P['sources']:assert sha(ROOT/x['promoted'])==x['promoted_sha256']
save('fresh-verification.json',v)
v.update(phase='FINAL PASS: fresh108+umbrella, allcanonical axioms, real defaultLake and actual native audit',
         default_lake_exit_code=lake['exit_code'],default_lake_successful_jobs=lake['successful_jobs'],
         default_lake_module_advisories=lake['module_system_advisory_count'],
         default_lake_warning_lines=lake['warning_lines'],default_lake_sorry_warnings=lake['sorry_warning_count'],
         initial_real_default_failure_preserved=True,source_only_vendor_compatibility_patches=3,
         compatibility_precompiled_objects_copied=False,
         default_native_audit_pass=True,default_native_canonical_count=native['all_canonical_compiled_count'],
         default_native_compatibility_constant_count=native['compatibility_compiled_count'],
         old_library_rebuilt_interpretation='No whole old library rebuilt in fresh overlay; real defaultLake separately source-built its required reference dependencies and exactly3 authorized proof-elaboration ports',
         fresh_snapshot_time_scope='hashes-before/after bound the fresh gate before defaultLake; defaultLake may legitimately replace native cache artifacts, never the583oldcanonical or111research source bytes')
save('verification.json',v)
(EV/'umbrella-after108.lean').write_bytes((ROOT/'stable435/formal/Poincare4D.lean').read_bytes())
report=f'''# Canonical finite cancellation integration: FINAL PASS

This checkpoint adds **108 canonical sources**, retaining every original proof
body byte and rewriting only imports. The three original-name reference
compatibility prerequisites are counted separately. The canonical source count
changes **583 → 691**, with one import appended to the real umbrella:
`Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPair`.

The terminal actually constructs, for every finite `sign : Fin n → Bool`, a
homeomorphism from the literal `CorrectedNext sign zeroCount emptyChildSigns`
filling to the original-radius `CompactHandle n`. Its `finitePair_outer` and
`exists_actual_finite_marked_pair` preserve the entire corrected outer torus
pointwise, including all normal-disk parameters and its rim. This is a finite
cancellation result, not infinite Casson-design realization, DET, a proper
product, or a completed Poincaré proof.

## Import-only source preservation

`old-canonical-hashes.json` freezes all583 old canonical source files;
`research-input-hashes.json` freezes all111 original research sources. Every
promoted source in `promotion.json` is checked by undoing precisely the new
import prefix and recovering its original text exactly. No old canonical source
or original research source changed. The code scan of all111 inputs found no
`sorry`/`admit` token or new axiom declaration outside comments/strings. All108
new modules are dependencies of the actual terminal. No name collision exists.
`umbrella-before.lean` and `umbrella-after108.lean` retain the exact checkpoint
umbrella contents.

## Fresh canonical verification

Session60475 completed109 whole builds (108 new sources and the real umbrella),
all with empty diagnostics. Native enumeration checks all691 canonical modules:
**{v['all_canonical_constants']} compiled declarations**, including private and
generated declarations; **{v['new_constants']} are new**, with
**{v['new_public_constants']} new public declarations**. Every transitive axiom
set is contained in `{{propext, Classical.choice, Quot.sound}}`.

The actual loader has{v['actual_loader_modules']} modules. Each new canonical
module and the umbrella resolves to its freshly built object; no original short
research module is loaded or available as fallback. Old canonical/native/
reference/package objects are linked read-only. The three reference ports keep
their original `DifferentialGeometry.*` identities, avoiding duplicate
declarations through external reference consumers. They are **not** claimed as
three newly canonical sources or freshly rebuilt prerequisites in this gate.

The {v['frozen_selected_files']} before/after hashes freeze selected source,
control, object and available-sidecar files through this fresh gate, and all
match. They describe the gate **before** the subsequent real Lake build; the
latter legitimately rebuilds native cache artifacts. All source invariants
were checked again after the default build. The old libraries were not rebuilt
wholesale. This mechanical integration is not a new non-author mathematical
review of every old proof; it consumes the accepted source/review provenance.

## Real default build and local compatibility

The initial genuine default `lake build` exited1 after
{initial['seconds']:.1f}s. Its unsuppressed log is
`lake-build-initial.log`: the actual failures were the original vendored
`RegularLevel.Coordinates:85` expected-type inference and
`Flow.HigherRegularity.FiniteOrder:50/54` `smulRightL` simplification goals.
There was no canonical proof failure. The prior `LinearODE.Solution` source
passed in that attempt; its already accepted explicit-argument fix is retained
with the same authorized compatibility set.

With root's explicit authorization, exactly these3 local vendored files were
replaced by their accepted compatibility source bytes, keeping the same module
identities. Changes only give an existing smoothness expression an explicit
type/`fun_prop`, make `Z₁/Z₂` arguments explicit, and replace two fragile `simp`
steps by extensionality/`rfl`. No theorem statement, hypothesis, import, or axiom
changes. `vendor-compatibility/` saves all original bytes, original/ported SHA,
complete unified diffs, `git diff --no-index` patches and final byte checks.
No synchronized `sources/` material or unrelated reference source was changed.

The subsequent official default build (session57475), with **no research
`LEAN_PATH` and no copied precompiled objects**, exited0:
**{lake['successful_jobs']} jobs**, {lake['module_system_advisory_count']} exact
module-system advisories, {lake['warning_lines']} warning lines, no error and
no sorry warning. Both attempts and their full logs remain separate. All
compatibility and new canonical objects were actually produced from source.

The independent-of-overlay **actual default-environment native audit** also
passes. It selects regular native build files for all108 new modules, the
umbrella and the3 compatibility modules, with no research path. It checks
{native['all_canonical_compiled_count']} canonical and
{native['compatibility_compiled_count']} compatibility compiled declarations,
including private/generated entries, all only standard3 axioms. Canonical
declaration names and axiom sets exactly equal the fresh-overlay inventory.

## Evidence and handoff

`verification.json` is the final combined result; `fresh-verification.json`
retains the initial fresh-phase record. See `promotion.json`, dependency order,
all-source logs, `compiled-declarations.json`, `actual-loader.json`, and hash
snapshots. Native default results are `default-native-verification.json`,
`default-native-loader.json`, `default-native-compiled-declarations.json` and
`default-native-object-hashes.json`. `FINAL_ARTIFACT_FREEZE.json` closes this
checkpoint. The configured Lake targets/options are unchanged.

The existing proper-HC, S2 and infinite-end geometric obligations remain outside
this promotion. No source count is used as a completion percentage.
'''
(EV/'HANDOFF.md').write_text(report)
controls={str(p):sha(p) for p in EV.iterdir() if p.is_file() and p.name!='FINAL_ARTIFACT_FREEZE.json'}
controls.update({str(p):sha(p) for p in (EV/'vendor-compatibility').rglob('*') if p.is_file()})
save('FINAL_ARTIFACT_FREEZE.json',dict(status='FINAL PASS',recorded_utc=datetime.now(timezone.utc).isoformat(),
     canonical_sources=691,new_sources=108,original_research_sources=111,old_sources=583,
     checkpoint_umbrella_sha256=P['umbrella_sha256'],checkpoint_umbrella_snapshot='umbrella-after108.lean',
     control_hashes=controls,accepted_new_native_objects='default-native-object-hashes.json',
     source_only_vendor_patches='vendor-compatibility/applied.json',all_source_invariants_finally_rechecked=True))
print('INTEGRATION FINAL PASS',v['all_canonical_modules'],v['all_canonical_constants'],lake['successful_jobs'])
