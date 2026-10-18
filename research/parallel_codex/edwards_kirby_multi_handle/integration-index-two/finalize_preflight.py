"""Finalize preflight receipts only; there is no canonical writer here."""
from pathlib import Path
import hashlib,json
from datetime import datetime,timezone
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
EV=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
assert not (EV/'PREFLIGHT_FREEZE.json').exists()
initial=load(EV/'preflight-verification.json');assert initial['pass_']
plan=load(EV/'preview-manifest.json');rows=plan['sources'];assert len(rows)==9
for row in rows:
 source=ROOT/row['source'];assert sha(source)==row['source_sha256']
 assert not (ROOT/row['destination']).exists()
 assert sha(EV/row['preview'])==row['rewritten_sha256']
 v=load(ROOT/row['verification']);assert sha(ROOT/row['verification'])==row['verification_sha256']
 n=row['original_module']
 if 'sources' in v:
  s=v['sources'][n]
  assert s['source']==row['source'] and s['sha256']==row['source_sha256']
 else:assert v['source_freeze_sha256']==row['source_freeze_sha256']
 if row['root_acceptance']:
  a=load(ROOT/row['root_acceptance']);assert a['status'].startswith('ROOT_ACCEPTED')
  assert a['verification_sha256']==row['verification_sha256']
  assert a['sources'][n]['source']==row['source'] and a['sources'][n]['sha256']==row['source_sha256']
  assert v['independent_mathematical_review'] and not v['author_verification']
 else:assert row['verification_role']=='author_only_pending_independent_review_and_root_acceptance'
assert sum(len(r['import_changes']) for r in rows)==14
assert sum(r['compiled_standalone'] for r in rows)==457
old=load(EV/'old759-canonical-source-hashes.json')
assert {str(p.relative_to(ROOT)):sha(p) for p in (ROOT/'stable435/formal/Poincare4D').rglob('*.lean')}==old
for f in ['old759-native-object-hashes.json','baseline-config-and-umbrella-hashes.json','source-input-hashes.json','actual-source-hashes.json']:
 assert all(sha(ROOT/p if not Path(p).is_absolute() else p)==h for p,h in load(EV/f).items()),f
cache=load(EV/'native-dependency-cache-index.json')
assert all(sha(d['object'])==d['object_sha256'] and sha(d['source'])==d['source_sha256'] for d in cache.values())
v={**initial,'pass':True,'stage':'READ_ONLY_PREFLIGHT_COMPLETE_AWAITING_AUTHORIZATION',
 'recorded_utc':datetime.now(timezone.utc).isoformat(),
 'accepted_receipts_bind_exact_source_and_object_inventory':True,
 'new_index_two_peer_and_root_acceptance_still_required':True,
 'all_source_and_native_dependency_snapshot_hashes_rechecked':True,
 'metadata_note':'Initial preflight-verification.json used pass_ as a metadata key; this final receipt uses pass. No Lean or canonical operation occurred.'}
v.pop('pass_',None);save('verification.json',v)
report=f'''# Index-two integration preflight

PREPARATION PASS. No canonical write, target compile, new mathematical proof,
or repeated peer gate was performed. The pending five-source independent
review/root acceptance and an explicit promotion authorization remain required.

The accepted baseline is exactly759 sources,2277 canonical native artifact
files, and17975 exact native name/owner pairs. Their current bytes match the
accepted index-one promotion; umbrella/config/pins are separately locked.

Nine complete previews retain all original source bodies, with exactly14
import-line rewrites. Destinations share the accepted EdwardsKirby prefix.
No canonical basename, module or target object is duplicated. Appending only
IndexTwoDeformation would reach all9. Its genuine source import closure has
{plan['actual_target_dependency_header_count']} headers; the joined current
project plus9 closure has{plan['all_project_plus_targets_dependency_header_count']}
headers. This is a source traversal and cache snapshot, not a new Lean loader
observation or library rebuild.

The first4 sources have exact independent/root receipts. The last5 have exact
author evidence only in this preflight and remain explicitly pending. Source
SHA values are cross-checked against those receipts, not merely against a
separate source manifest. The standalone prediction is457 new declarations
(17975+457=18432), while768 is the projected filesystem count. Those projected
owner counts are not accepted actual counts. Generated anonymous instances
must be reconciled against the measured canonical inventory after promotion;
the previous353→352 discrepancy is preserved in its own old evidence.

CONSUMERS_AND_SCOPE.md lists each genuine consumer and the literal original
Emb2 terminal. EXECUTION_CONTRACT.md specifies the locked future gate. No
arbitrary spatial-relative control, original Emb3, global fragmentation,
E-K Theorem5.1, Lees/S2 or original Poincare completion is asserted.
'''
(EV/'REPORT.md').write_text(report)
save('PREFLIGHT_FREEZE.json',dict(status='PREPARATION_ONLY',canonical_writes_performed=False,
 files={str(p.relative_to(EV)):sha(p) for p in sorted(EV.rglob('*')) if p.is_file() and '__pycache__' not in p.parts and p.name!='PREFLIGHT_FREEZE.json'},
 old_canonical_sources=759,old_native_artifacts=2277,old_name_owners=17975,
 proposed_sources=9,import_only_changes=14,standalone_compiled_prediction_only=457,
 pending_index_two_peer_acceptance=True,pending_root_execution_authorization=True))
print('FINAL READONLY PREFLIGHT PASS9/14; baseline759/17975; no canonical writes',flush=True)
