#!/usr/bin/env python3
"""Seal this exclusive packet; do not rebuild or modify any predecessor."""
import datetime
import hashlib
import json
import pathlib

r = pathlib.Path(__file__).resolve().parent.parent
worktree = r.parents[2]
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
v = read(r / 'FINAL_VERIFICATION.json')
b = read(r / 'OBJECT_BINDINGS.json')
a = v['accounting']
assert v['all_three_original_targets_complete']
assert v['all_three_expanded_original_value_consumers_complete']
assert v['all_owned_declarations'] == 69
assert datetime.datetime.now(datetime.timezone.utc) < datetime.datetime.fromisoformat(v['run_bounds']['deadline_utc'])

module_rows = '\n'.join(
    f'| `{m}` | [{pathlib.Path(b[m]["receipt"]).name}](build/{pathlib.Path(b[m]["receipt"]).name}) |'
    for m in b
)
failed_rows = '\n'.join(
    f'| `{q["module"]}` | [{pathlib.Path(q["receipt"]).name}](build/{pathlib.Path(q["receipt"]).name}) | {q["exit_code"]} |'
    for q in read(r / 'RECEIPTS.json') if q['exit_code'] != 0
)

report = f'''# Actual incoming-longitude range: completed three-target packet

All three unchanged targets in `Poincare4D.ActualPureMarkedCutNextSpec` are proved,
in their required order, by actual maps into the specified subspaces of the
original quotient complement. There is no unproved input for any of these three
targets. The compiled fully expanded consumers retain every original parameter,
label and quotient-value endpoint.

## Frozen contract and precise result

Task: `CX-ACTUAL-INCOMING-LONGITUDE-RANGE`, human-supplied contract
`75f0b3ab3104bd06fc1c38741edb6c8c1f427789`.
The task names sealed previous author `c0a8667f33c34f3ce263f983041fe26b76461169`
and specification supplier `5c244096ff86a95bc493c06f3bea8134ff50eb79`.
These are supplied provenance identifiers; this run used no Git command.
Exclusive new scope: `research/git_codex/actual_incoming_longitude_range/`.

`source/PureMarkedCutNextTarget.lean` is byte-identical to the named frozen
specification. Its SHA256 is `{v['target_sha256']}`. Its successful raw compilation
precedes every Core/proof compilation; `TARGET_FREEZE.json` and the numbered
receipt bind that fact. No target telescope was weakened.

| Unchanged target | Actual producer | Codomain |
| --- | --- | --- |
| `originalHoleNullityInSeamTarget` | [`originalHoleNullityInSeamTarget_holds`](source/OriginalHoleSeamNullity.lean) | Original `saSet T v` |
| `originalCorrectedParallelIncomingNullityTarget` | [`originalCorrectedParallelIncomingNullityTarget_holds`](source/CorrectedParallelIncomingNullity.lean) | Fixed `explicitIncomingFootprint T v` |
| `originalLongitudeIncomingNullityTarget` | [`originalLongitudeIncomingNullityTarget_holds`](source/LongitudeIncomingNullity.lean) | Fixed `explicitIncomingFootprint T v` |

The actual declaration namespace of all three producers is
`Poincare4D.ActualIncomingLongitudeRange`. The three fully expanded raw consumer
declarations in `source/ExactIncomingLongitudeConsumers.lean` are
`exact_raw_original_hole_in_seam`,
`exact_raw_original_corrected_parallel_incoming`, and
`exact_raw_original_longitude_incoming`. They do not add a filling, atlas, or
success hypothesis.

The hole contraction is genuinely in the smaller old `saSet`. The corrected
parallel and longitude contractions are in the explicitly larger incoming
footprint, still inside the SAME original complement. This packet does not
claim that those latter contractions have range in old `saSet`.

## Actual proof construction

1. `StrictHoleGeometry.lean` consumes the already-proved
   `InteriorHoleRadiiCore`/`InteriorHoleRadiiConsumer`. It keeps the original
   `phaseCoordinate ^ holeExp * otherField(shrunkPoint)` formula and uses the
   supplied strict radii. Their norm identities prove original `CrossR`,
   coordinate nonvanishing, actual `localInclusion_interior_iff` after the
   original `sheetAmbient`/`signedSwap`, and core avoidance. `strictHoleHomotopy`
   is a NEW continuous quotient-valued map into `saSet`, built with actual
   `toSa`. The old boundary-reaching homotopy is not retyped.

2. `StrictHoleEndpoints.lean` computes literal original quotient values. At
   time zero the value is `(holeLoop T v (j,b) theta).val`, using
   `fieldAt_one_split`, `unitAt_holePoint` and `pushOff_eq_sheet`. At time one it
   is the original `innerTorPoint`, with its real radius `7/64` and face radius.
   The false label uses marks `(1, centrePhase)` and `k = -eps`; the true label
   uses `(centrePhase ^ eps, 1)` and `k = eps`. Both plumbing signs and the
   original signed angular exponents are retained. This is the SAME signed
   child line consumed by the sealed `interiorChildLineNullity_holds`.

3. `OriginalHoleSeamNullity.lean` joins this new strict homotopy to that actual
   child-line contraction, with exact subtype endpoint equality. It proves the
   first target and `holeLoopInSeam_null`, in `saSet` throughout.

4. `IncomingFootprintGeometry.lean` proves geometric range in the fixed
   `explicitIncomingFootprint`. An original outer mark with normal norm below
   `normalRadius` is written as the SAME corrected mark using the inverse
   original `markingTwist`, preserving normal norm. For the original outer
   source piece, source norm strictly below `outerRadius` uses the actual
   `pushOffInterior_holds`; equality with `outerRadius` uses the original
   incoming corrected seam. The old `fieldN` has norm at most `meridianRadius`,
   strictly below `normalRadius`. The original explicit `boundaryHomotopy`
   formula has range on this same incoming corrected seam, so its lift is
   justified by a new range proof.

5. `IncomingPushoffDisk.lean` PRODUCES new hole-disk extensions into `saSet`
   from the proved hole nullity. Classical choice chooses from this proved
   existence, rather than assuming a successful filling. It proves their
   literal original sphere values, includes them in the fixed footprint, and
   glues them with the SAME original `jointPush`/`fieldN` outer piece on the
   SAME original `FiniteKinkCore.closedPiece` source cover. Compatibility uses
   actual outer/hole radii and disjointness. `incomingPushDisk` is a new
   `ContinuousMap.liftClosedCover` construction; no opaque old `holeFill` or
   `pushDisk` is coerced to a new subtype.

6. `CorrectedParallelIncomingNullity.lean` proves the lifted boundary
   homotopy's time-one value equals the NEW disk's original source boundary,
   using `pushOff_outerCircle`. Time zero remains the literal original
   `correctedParallelLoop`. It contracts that new disk boundary by the actual
   original `shrinkSource`, obtaining target two. It does not reuse old
   full-complement nullity as a range assertion.

7. `LongitudeIncomingNullity.lean` proves `longitudeAt` has the required range:
   time zero lies on the original incoming corrected seam, while positive SDR
   times are actual depth-zero parent INTERIOR points by `track_props` at the
   original explicit attachment. `longitudeAt_mem` supplies membership in the
   same original complement. The original `ascentTime` homotopy joins the
   literal original longitude at `s` to the corrected parallel at time zero;
   composing target two proves target three. The expanded raw consumer retains
   both original strict assumptions `0 < s` and `s < 1`.

## Compiled checkpoints and safety

The official binary reports Lean 4.35.0. Its absolute path, actual version and
SHA256, the pinned supplier environment, exact command and source/object/log
bindings are recorded in `environment/ACTUAL_VERSION.json`,
`environment/environment.json`, `OBJECT_BINDINGS.json`, and the numbered
receipts. All current files compile with `autoImplicit=false`; current
warnings are zero.

| Checkpoint | Actual reached result | All-owned declarations |
| --- | --- | --- |
| `AuditIncomingCP1` | Frozen target, strict quotient homotopy and literal endpoints, target one | 29 |
| `AuditIncomingCP2` | New incoming disk and original corrected-parallel contraction, targets one and two | 64 |
| `AuditIncomingCP3` | All three targets and three expanded raw consumers | 69 |

The final gate covers all nine proof/target/consumer modules and all three
gate modules by actual module origin, with `env.setExporting false`. It includes
all private and generated declarations, without namespace exclusions:
{v['private_declarations']} private and {v['generated_internal_declarations']}
generated/internal declarations in the 69 total. In particular, the generated
`Poincare4D.ThreeStageMeridian.CrossR.eq_1` belongs to the owned module and is
included despite its original namespace. Each gate itself introduces zero
declarations. The recursive axiom gate permits only `propext`,
`Classical.choice`, and `Quot.sound`; owned axioms, unsafe/partial declarations
and `implementedBy` are rejected.

Selected current successful bindings:

| Module | Successful receipt |
| --- | --- |
{module_rows}

## Attempts, bounded execution, preservation

The run started `{v['run_bounds']['started_at_utc']}` with the explicit chosen
1800-second deadline `{v['run_bounds']['deadline_utc']}`. Verification finished
at `{v['at']}`. There were {a['attempts']} real Lean attempts:
{a['successful']} successful and {a['failed']} failed; watchdog failures
{a['watchdog_failures']}, deterministic heartbeat failures
{a['deterministic_heartbeat_failures']}. Peak measured compiler RSS was
{a['peak_rss_bytes']} bytes. The fail-closed wrapper monitors RSS every 0.25s,
with per-process limits 240s and 5 GiB. The endpoint proof was subsequently
bounded by a local 600000-heartbeat option to avoid expensive inference.

Every failed source snapshot, complete log, environment snapshot and numbered
receipt is retained. A successful intermediate endpoint revision had two unused
tactic warnings; its history is retained, and the current revision removes
them. There are no warnings in the selected current successful receipts.

| Failed module | Preserved receipt | Exit |
| --- | --- | --- |
{failed_rows}

`SUPPLIERS.json` binds the 11 named direct suppliers to their exact source,
object, selected successful receipt and log, with local source/receipt/log
snapshots. This does not perform a broad library-bank census or rebuild.
`PRESERVATION_BASE.json` and `FINAL_VERIFICATION.json` confirm all
{v['previous_manifest_entries_preserved']} entries from four own sealed
predecessor manifests remain byte-identical. No Git, push, new model/agent,
foreign source write, or global rebuild was used. Claude's live incoming atlas
was neither read for a producer nor edited or assumed.

## Honest remaining DAG

All three leaves assigned here are closed. The next geometric proof obligation
is the ORIGINAL parent tube-meridian / torus-commutator assembly WITH RANGE in
this same explicit footprint. Reusing an old full-complement theorem does not
establish that range. The original based transport square must be retained;
free homotopy of generators alone does not justify cancellation. Existing
generic path/commutator algebra can be consumed after its actual geometric maps
are provided in this codomain.

Independently, incoming smooth charts, inverse transitions, quotient openness
and atlas assembly remain with the incoming-atlas author. Combining those
actual results with the range-controlled parent-meridian proof is still needed
for the full pure marked cut. This packet supplies no smooth-atlas claim and
does not prove the parent meridian, full pure marked cut, native immersed cap,
Casson standardness, DET, or the original Poincare theorem.

## Host handoff

`HOST_COMMIT_FILES.txt` is the precise worktree-relative inventory for the host;
`MANIFEST.json` hashes every listed non-object file except itself. Objects are
excluded from the host inventory and bound separately in `OBJECT_BINDINGS.json`.
All source, failed attempts, logs, receipts, environment and supplier snapshots
are included. The leader/host owns committing. No ordinary review wait remains.
'''
(r / 'REPORT.md').write_text(report)

handoff = f'''# Host handoff: CX-ACTUAL-INCOMING-LONGITUDE-RANGE

All three unchanged targets are proved, in order, with all three fully expanded
original-value consumers. Producer namespace:
`Poincare4D.ActualIncomingLongitudeRange`.

1. `source/OriginalHoleSeamNullity.lean`:
   `originalHoleNullityInSeamTarget_holds`, actual strict hole homotopy and
   signed original child-line contraction in old `saSet`.
2. `source/CorrectedParallelIncomingNullity.lean`:
   `originalCorrectedParallelIncomingNullityTarget_holds`, actual newly glued
   disk and original corrected parallel in the fixed larger incoming footprint.
3. `source/LongitudeIncomingNullity.lean`:
   `originalLongitudeIncomingNullityTarget_holds`, original SDR with time zero
   in the corrected seam and positive times in the actual parent interior.
4. `source/ExactIncomingLongitudeConsumers.lean`: all three fully expanded raw
   consumers, with original values and unchanged hypotheses.

Checkpoints: **29 -> 64 -> 69** all-owned declarations. Official Lean4.35.0;
recursive standard-three axioms, owned safety and private/generated coverage
pass, no exclusions. Final count includes {v['generated_internal_declarations']}
generated/internal declarations; current warnings zero. `FINAL_VERIFICATION.json`
records the actual check. `OBJECT_BINDINGS.json` records exact selected current
source/object/receipt/log bindings. `RECEIPTS.json` and `build/` preserve all
{a['attempts']} real attempts including all {a['failed']} failures. All
{v['previous_manifest_entries_preserved']} prior sealed manifest entries were
verified unchanged.

Host commit ONLY the entries in `HOST_COMMIT_FILES.txt`; review their hashes in
`MANIFEST.json`. No objects are in that inventory. Do not regenerate the frozen
target or rewrite failed receipts. This packet is ready for host commit without
an ordinary review wait. No Git/model/foreign write was performed here.

The next obligation is the original parent tube-meridian/torus-commutator proof
with genuine range in this same footprint and the original based transport
square. Incoming smooth/open atlas construction is independent and remains
external to this packet. These two strands are still required for the full
pure marked cut. No parent-meridian, full marked-cut, native immersed-cap,
Casson-standardness, DET or Poincare completion is claimed. Corrected-parallel
and longitude nullity in old smaller `saSet` is not claimed.

See `REPORT.md` for the exact geometric construction, supplier pins, checkpoint
receipts and preserved failures. All assigned three-target leaves are closed.
'''
(r / 'HANDOFF.md').write_text(handoff)

receipt = f'''# Receipt

Status: **ALL THREE UNCHANGED TARGETS AND EXPANDED RAW CONSUMERS PROVED**.

- Official Lean4.35.0; raw target frozen before Core,
  SHA256 `{v['target_sha256']}`.
- Actual successive checkpoints: 29, 64, 69 declarations; final all-owned
  std3/safety PASS, {v['generated_internal_declarations']} generated/internal,
  {v['private_declarations']} private, no exclusions, zero current warnings.
- {a['attempts']} compiler attempts: {a['successful']} passed,
  {a['failed']} failed, all snapshots/logs/receipts preserved;
  {a['deterministic_heartbeat_failures']} deterministic heartbeat failure,
  {a['watchdog_failures']} watchdog failures.
- {v['previous_manifest_entries_preserved']} own prior sealed manifest entries
  verified unchanged; 11 exact direct supplier bindings.
- Actual verification: `{v['at']}`, within the 1800-second chosen run bound.
- Machine evidence: `FINAL_VERIFICATION.json`, `OBJECT_BINDINGS.json`,
  `RECEIPTS.json`, `AuditIncomingCP1.json`, `AuditIncomingCP2.json`,
  `AuditIncomingCP3.json` and `RUN_ACCOUNTING.json`.
- Host inventory: `HOST_COMMIT_FILES.txt`; hashes: `MANIFEST.json`.

No Git/new models/agents/foreign source writes/global rebuild. Assigned leaves
are complete. Remaining: range-controlled original parent-meridian commutator
assembly with the original based transport square; independently the incoming
smooth/open atlas. Full pure cut, native cap, Casson standardness, DET and
Poincare remain unproved by this packet. See `HANDOFF.md` and `REPORT.md`.
'''
(r / 'RECEIPT.md').write_text(receipt)

def included(p):
    return p.is_file() and 'objects' not in p.relative_to(r).parts and '__pycache__' not in p.relative_to(r).parts

files = sorted(p for p in r.rglob('*') if included(p) and p.name not in ('MANIFEST.json', 'HOST_COMMIT_FILES.txt'))
inventory = sorted([str(p.relative_to(worktree)) for p in files] +
                   [str((r / 'HOST_COMMIT_FILES.txt').relative_to(worktree)),
                    str((r / 'MANIFEST.json').relative_to(worktree))])
(r / 'HOST_COMMIT_FILES.txt').write_text('\n'.join(inventory) + '\n')
files.append(r / 'HOST_COMMIT_FILES.txt')
manifest = {str(p.relative_to(r)): sha(p) for p in sorted(files)}
(r / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
assert len(inventory) == len(manifest) + 1
assert all(sha(r / name) == h for name, h in manifest.items())
print(json.dumps(dict(status='SEALED', manifest_entries=len(manifest),
                      host_files=len(inventory), manifest_sha256=sha(r / 'MANIFEST.json'),
                      all_three_targets=True, all_owned=69), indent=2))
