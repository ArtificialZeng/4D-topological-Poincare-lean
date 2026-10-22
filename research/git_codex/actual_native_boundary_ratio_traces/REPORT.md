# SAME-G actual native boundary ratio traces

Both unchanged raw targets are proved. The assigned native trace contract is
complete, conditional only on its ORIGINAL geometric inputs and separately named
C1 RelativeCoordinateAgreement. No trace/nonzero/index success premise was added.
The full prescribed Euler assembly and original theorem are not claimed complete.

Root contract supplied by the human: b008828f90158681333afcb78ff80bb884ce7d78.
Only research/git_codex/actual_native_boundary_ratio_traces was written. No Git,
models, UI, foreign writes or push. This is a new proof packet; the predecessor
and all sealed source were preserved.

## Unchanged targets and actual exported producers

`source/NativeRatioTraceTarget.lean` is BYTE-FOR-BYTE the SPEC source from
actual_native_ratio_trace_spec, user-supplied commit
102d836f8b53876d6064464854615f347f168f81. Its namespace remains
`Poincare4D.ActualNativeRatioTraceSpec`. It actually compiled before Core, on
NativeRatioTraceTarget-001. TARGET_FREEZE.json records exact matching hashes.
Neither raw statement was edited:

* relativeGeometryPatchDiskTarget
* nativeRatioTraceTarget

The actual producer namespace is `Poincare4D.ActualNativeBoundaryRatioTraces`:

* GeometryPatchDisk.relativeGeometryPatchDiskTarget_holds produces Nonempty
  PatchDisk room tau epsilon sign B'.beta from SAME original G alone.
* NativeRatioTraceFinal.nativeRatioTraceTarget_holds produces the exact nonzero
  continuous ell and rho, both strict physical time bounds, both literal native
  ratio value formulas, endpoint1, the bottom restriction, all three side1 values
  including vertices, and BOTH original whole-circle trace equations.

All objects remain the SAME B/B'/theta/room/tau/epsilon/sign/e/G/D/D'. No favorable
coordinates, different loop, different tau or successful ratio is chosen as an
input. RelativeCoordinateAgreement remains exactly the separate C1 output in the
frozen original target. This packet does not produce G or that C1 matching.

## Source-faithful actual proof

1. GeometryPatchDisk.new_inverse_germ pulls G.new_patch back from its genuinely
   OPEN V through the smooth actual inverseSource. It proves B'.beta EventualEq
   nativePatch composed with inverseSource in the ambient source neighborhood.
   geometry_patch_derivative differentiates that equality, uses the actual source
   inverse and existing C4 native_patch_derivative, and retains the true tangent
   base cast. geometryPatchDisk supplies every field from G.fitting/source_mem/
   new_patch and this derived derivative. There is no cast of G to PatchDisk or
   derivative-success premise. nativeValue_eq_nativeReading is literal definitional
   equality with D'.diskCoordinates, including sourcePoint/sourceMap and membership
   proof irrelevance.
2. NativeFrontierRatio reuses the existing nativeBoundaryLaws_holds on the SAME
   tau and coordinates D'.diskCoordinates. The genuine perimeter homeomorphism is
   onto the ENTIRE rectangle frontier, so the resulting punctured loop proves the
   native reading nonzero at every literal frontier point. Joint native continuity
   is reused. The denominator's continuity and nonvanishing come directly from
   the SEALED old baseline producer, not a new tangent/range argument.
   nativeFrontierRatio is exactly nativeReading/baselineValue pointwise;
   nativeBottomRatio is its literal bottom restriction.
3. RectangleTraces uses the actual source homeomorphism to characterize
   relativePatchInterior exactly. On u=0/u=1/v=2, patch_germ is the actual baseline,
   and C1's coordinate agreement compares the old/new quotient readings with the
   actual base transports. This proves rho=1 on every side point and vertex,
   ell(0)=ell(1)=1, and the bottom restriction. GluingGerms additionally exports
   G.outside_germ on those SAME sides and its genuinely differentiated
   gluing_side_derivative, with the exact old-to-new tangent cast.
4. PhysicalSourceGeometry obtains strict time bounds from the genuine
   edgeMiddleOpen fitting and E.edges.F.width_pos. No source-size assumption is
   added. It proves both BoundaryComparison branch formulas at every circle
   point, handling the zero-imaginary endpoints explicitly, and derives the
   actual lower source inverse. For the opposite physical upper frontier, any
   candidate inside relativePatchInterior with positive height would be in the
   INTERIOR of the original lens by G.fitting, contradicting its frontier. Height
   zero forces an endpoint and contradicts the strictly fitted time. This proves
   outside membership including vertices.
5. WholeLoopCoordinates rewrites the actual old D.sigma_value, insertedSigma and
   BOTH loop_value formulas into the SAME prescribed theta lift and its true base
   transport. Coordinate agreement gives whole ratio1 outside. The physical upper
   frontier is outside, giving the required Im(circle)<=0 trace.
6. BottomPrescribedCoordinates and BottomLoopRatio use G.bottom_lift to prove
   BOTH actual loop readings equal theta.sign/epsilon times their corresponding
   SCALED native chart reading. The generic quotient_coordinates_smul proves only
   REAL linearity of the actual coordinate trivializations; no complex linearity
   is used. theta.sign_unit and epsilon>0 prove the common scalar nonzero.
   Literal complex division cancels its real embedding. e1 itself is never
   declared the prescribed Whitney vector; its precise real multiple follows
   from G.bottom_lift.
7. NativeRatioTraceFinal treats the lower physical time in three cases. Inside
   the insertion interval, the genuine source inverse and branch formula give
   whole_ratio_bottom. Outside, relativePatchInterior membership is impossible,
   so the whole ratio is1 and projIcc selects the corresponding endpoint with
   ell=1. Endpoints are included. This proves the exact clipped original-time
   formula for EVERY Im(circle)>=0 and completes the unchanged nativeRatioTraceTarget.

## Real consumers, with both producers supplied

RawRatioTraceConsumers exports the expanded original first target and ALL trace
clauses, not a target-as-input substitute. Its
actual_native_ratio_scalar_excision supplies nativeRatioTraceTarget_holds and
root's genuinely proved bottomRatioExcisionTarget_holds to the SPEC's compiled
compatibility helper. Neither htrace nor hscalar is an input to this final theorem.
The result constructs actual rho with the frozen literal native ratio formula and

    integerWinding(loopQuotient D'.loop D.integer.loop)
      = -integerWinding(rho.comp b)

for the SAME given radial b, retaining its boundaryPoint tau formula. The minus
source sign comes from root's already proved scalar theorem, not a new choice or
an assumed orientation equation.

LiteralRatioScalarConsumer.actual_native_ratio_scalar_literal additionally expands
BOTH numerator and denominator into their actual original coordinate-trivialization
values: sourcePoint, native chart derivative, epsilon*e1, actual old/new tangent
base casts, quotient projection and D/D' coordinates. It has no desired winding,
trace-success or scalar-producer argument. It truly compiled against the actual
producer. NativeRatioScalarConsumer is an unchanged, locally recompiled copy of
the SPEC's conditional compatibility helper; it is not counted as the trace
producer. DS213 supplies only the literal loopQuotient DEFINITION here. Its
independent winding-difference theorem was not reconstructed or assumed.

## Official compiled checkpoints and safety

| Checkpoint | Official successful gate receipt | All-owned declarations |
| --- | --- | ---: |
| Open geometric PatchDisk, native ratio, bottom and gluing-side values | build/AuditRatioCP1-001.json | 36 |
| Full unchanged actual native trace target and physical branches | build/AuditRatioCP2-001.json | 69 |
| Actual gluing derivative and unconditional expanded scalar consumers | build/AuditRatioCP3-001.json | 76 |

All 13 proof modules pass final module-origin transitive std3
and safety: 76 declarations, 0
private, 23 internal/generated. Generated equation and
congr_simp declarations in supplier namespaces are included by their OWNED MODULE
origin. All three gate modules introduce zero declarations. Allowed transitive
axioms are exactly propext/Classical.choice/Quot.sound; sorryAx, owned axioms,
unsafe, partial and implementedBy are rejected. Current source checks also reject
sorry/admit and similar declarations. No Boundaryless on ambient X/W is introduced.

Official Lean4.35.0 version, executable hash and environment are in
 environment/ACTUAL_VERSION.json. Each compile has a live 240-second/5-GiB watchdog.
All current accepted builds have ZERO warnings. There were 28 total
attempts: 18 exit0 and 10 failures; two earlier exit0
versions with linter warnings were corrected and superseded, while their original
sources/logs/receipts remain. No watchdog failures occurred. Peak sampled compiler
RSS was 4445650944 bytes. RUN_ACCOUNTING.json records task elapsed time
below 1800 seconds.

Failures were actual sourcePoint/sourceMap rewrite normalization, dependent subtype
rewrite of perimeter membership, a metric-neighborhood lemma qualification,
set-membership/cast simplification, fitted-time and branch normalization, diam
namespace qualification, real-scaling normalization/explicit section variables,
bottom subtype normalization, clipped endpoint and epsilon-inverse normalization,
and the missing IntervalArgumentCore search path in the root scalar environment.
All are preserved. The last was fixed by adding the SINGLE existing root interval
argument object directory from its real environment; no dependency was rebuilt.
No desired-success premise repaired a failure.

## Exact receipt, source and object history

FINAL_VERIFICATION.json checks every current source/object/successful receipt,
every attempt's source/log/environment hash snapshots, zero current warnings,
module-origin gate coverage, target-before-Core order and byte-for-byte frozen
raw target equality. OBJECT_BINDINGS.json pins current object hashes;
RECEIPTS.json indexes every true attempt. RECEIPT.json is the compact handoff
receipt. HANDOFF.md gives exact exported theorem/module names.

SUPPLIERS.json pins 30 DIRECT named
source/object/successful-receipt triples, with exact copied source/receipt bytes.
No recursive bank rebuild, full-library census or broad hash sweep occurred.
The old baseline producer is user-supplied sealed678be839c51e57e61c08a6f946b4753b0495ec86;
root scalar excision is user-supplieda5f39ba430ef4900fdade06541281f29ff952a17;
DS213 definition preparation is user-supplied30e7d3778a3bb9ce93b5ec90c548721ee809d5ec.
These identifiers were supplied by the task, not independently read with Git.

All 129 manifest entries of the sealed
preceding native perimeter packet are unchanged; its user-supplied host commit
is2a63d37d65c0a1806593e2e92fb35773216c9f07. Exact host inventory is
HOST_COMMIT_FILES.txt, excluding binary objects, whose hashes are recorded in
OBJECT_BINDINGS.json. MANIFEST.json hashes every host file except itself. Root
owns host-sealing after writer exit. No host-commit SHA is fabricated here.

## Honest remaining DAG

There is no remaining proof leaf INSIDE the two assigned unchanged raw targets
or the final scalar consumer. Their original assumptions remain visible.

1. C1 separately owns production of RelativeCoordinateAgreement. The trace target
   consumes that exact output; it does not silently assert arbitrary frames match.
2. C2 separately owns producing the actual new disk/G geometric packet and its
   full first-sheet/selfpair ledger. This packet starts from SAME G and does not
   reconstruct an incompatible old ProtectedGenericDisk for B'.
3. Root owns full prescribed Euler assembly: combine the actual ratio-excision
   equation above, native perimeter index, extending old-baseline reading, and
   independent loop-quotient winding-difference theorem on the SAME coordinates.
   This packet does NOT claim the final prescribed old/new integer change or a
   canonical integer0.
4. Identification of the transported section with a newly constructed general
   geometric prescribed collar/section remains separate. Full framing, Whitney
   moves, geometric cancellation, DET and the original Freedman/Poincare theorem
   are not established by these traces.
