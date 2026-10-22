# Actual incoming-longitude range: completed three-target packet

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
specification. Its SHA256 is `5e52500ff351d826156156768acb24a04e45ac51cbc59094b4d0e081f0f1642b`. Its successful raw compilation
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
0 private and 26
generated/internal declarations in the 69 total. In particular, the generated
`Poincare4D.ThreeStageMeridian.CrossR.eq_1` belongs to the owned module and is
included despite its original namespace. Each gate itself introduces zero
declarations. The recursive axiom gate permits only `propext`,
`Classical.choice`, and `Quot.sound`; owned axioms, unsafe/partial declarations
and `implementedBy` are rejected.

Selected current successful bindings:

| Module | Successful receipt |
| --- | --- |
| `AuditIncomingCP1` | [AuditIncomingCP1-001.json](build/AuditIncomingCP1-001.json) |
| `AuditIncomingCP2` | [AuditIncomingCP2-001.json](build/AuditIncomingCP2-001.json) |
| `AuditIncomingCP3` | [AuditIncomingCP3-001.json](build/AuditIncomingCP3-001.json) |
| `CorrectedParallelIncomingNullity` | [CorrectedParallelIncomingNullity-002.json](build/CorrectedParallelIncomingNullity-002.json) |
| `ExactIncomingLongitudeConsumers` | [ExactIncomingLongitudeConsumers-001.json](build/ExactIncomingLongitudeConsumers-001.json) |
| `IncomingFootprintGeometry` | [IncomingFootprintGeometry-001.json](build/IncomingFootprintGeometry-001.json) |
| `IncomingPushoffDisk` | [IncomingPushoffDisk-001.json](build/IncomingPushoffDisk-001.json) |
| `LongitudeIncomingNullity` | [LongitudeIncomingNullity-001.json](build/LongitudeIncomingNullity-001.json) |
| `OriginalHoleSeamNullity` | [OriginalHoleSeamNullity-001.json](build/OriginalHoleSeamNullity-001.json) |
| `PureMarkedCutNextTarget` | [PureMarkedCutNextTarget-001.json](build/PureMarkedCutNextTarget-001.json) |
| `StrictHoleEndpoints` | [StrictHoleEndpoints-004.json](build/StrictHoleEndpoints-004.json) |
| `StrictHoleGeometry` | [StrictHoleGeometry-002.json](build/StrictHoleGeometry-002.json) |

## Attempts, bounded execution, preservation

The run started `2026-10-22T19:04:12+00:00` with the explicit chosen
1800-second deadline `2026-10-22T19:34:12+00:00`. Verification finished
at `2026-10-22T19:25:04.297719+00:00`. There were 17 real Lean attempts:
13 successful and 4 failed; watchdog failures
0, deterministic heartbeat failures
1. Peak measured compiler RSS was
4167680000 bytes. The fail-closed wrapper monitors RSS every 0.25s,
with per-process limits 240s and 5 GiB. The endpoint proof was subsequently
bounded by a local 600000-heartbeat option to avoid expensive inference.

Every failed source snapshot, complete log, environment snapshot and numbered
receipt is retained. A successful intermediate endpoint revision had two unused
tactic warnings; its history is retained, and the current revision removes
them. There are no warnings in the selected current successful receipts.

| Failed module | Preserved receipt | Exit |
| --- | --- | --- |
| `CorrectedParallelIncomingNullity` | [CorrectedParallelIncomingNullity-001.json](build/CorrectedParallelIncomingNullity-001.json) | 1 |
| `StrictHoleEndpoints` | [StrictHoleEndpoints-001.json](build/StrictHoleEndpoints-001.json) | 1 |
| `StrictHoleEndpoints` | [StrictHoleEndpoints-002.json](build/StrictHoleEndpoints-002.json) | 1 |
| `StrictHoleGeometry` | [StrictHoleGeometry-001.json](build/StrictHoleGeometry-001.json) | 1 |

`SUPPLIERS.json` binds the 11 named direct suppliers to their exact source,
object, selected successful receipt and log, with local source/receipt/log
snapshots. This does not perform a broad library-bank census or rebuild.
`PRESERVATION_BASE.json` and `FINAL_VERIFICATION.json` confirm all
552 entries from four own sealed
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
