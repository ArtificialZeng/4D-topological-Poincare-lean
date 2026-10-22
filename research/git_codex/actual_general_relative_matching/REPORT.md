# Actual general relative matching

Contract: `0c34a7cce2106613a92ee00e18ab3689c66e3977`.
Exclusive author scope: `research/git_codex/actual_general_relative_matching`.
Status: **the unchanged assigned raw target is proved**.

`GeneralRelativeMatchingTarget.lean` is byte-identical to the approved SPEC from
author `1f50e8599e6539cc6ad119c3d735fe06dd2b26d6`. Its first successful kernel
build preceded every new proof build. The frozen source hash is
`cf891a610e8fb3ea9542f1d792d94f5280621b5f00e96ea433e531cfe44b9cf0`.

## Exact result

The exported producer is
`Poincare4D.ActualGeneralRelativeMatching.generalRelativeMatchingTarget_holds`.
The independently elaborated, literal expanded statement is
`Poincare4D.ActualGeneralRelativeMatching.general_relative_matching_expanded_raw_consumer`.

For the original protected disk `B`, any actual inserted disk `B'`, the old
`WholeBoundaryIntegerData D`, and any **given genuine** boundary section `sigma`
of `B'`, the proof produces actual integer framing data on the same lens and
the same source homeomorphism. Its disk-coordinate reading agrees with the
old `D.integer.diskCoordinates` for every original ambient tangent vector on
the entire unchanged complement. The actual old coordinates are
`D.integer.coordinates`; they are not replaced by freely chosen old data.

The geometric hypotheses are exactly positive epsilon, containment of the
whole actual source-map rectangle in `complexLens`, and ambient map equality
germs on the entire unchanged complement. No Bool relative-twist geometry,
comparison, extension, invertibility, retraction, or matching-success
hypothesis is added to the raw theorem.

## Proof construction

1. Produce genuine smooth normal coordinates for `B'` using its actual
   smoothness, rank and interior facts. The source homeomorphism supplies the
   contractible compact lens required by the sealed coordinate producer.
2. Reuse the sealed equality room and native comparison matrix between
   `D.integer.coordinates` and those new coordinates. The supplied ambient
   germs put the entire unchanged complement in that open room.
3. `general_comparison_extension` consumes
   `lensComplementRetractionTarget_holds` using only epsilon positivity and
   literal whole-rectangle source containment. Composing with the produced
   retraction gives an actual continuous invertible matrix extension on the
   same lens, exactly equal to the comparison on the entire complement.
4. Apply the sealed compact relative matrix smoothing and reframe the genuine
   new smooth normal coordinates. Their exact disk-coordinate equation is
   retained.
5. Apply `integer_data_with_coordinates` to the **supplied** `sigma`. Its
   coordinate equation and the native comparison disk identity give the exact
   all-vector equality in the frozen target.

No predecessor theorem was rebuilt or edited. The accepted current source,
object, receipt and import-resolution bindings are in
`DIRECT_SUPPLIER_PINS.json`; SPEC bindings are in `SPEC_ACCEPTANCE.json`.

## Kernel and safety evidence

All builds used the official Lean 4.35.0 executable pinned in
`environment/official435.json`, through this scope's bounded build wrapper:
240 seconds and 5 GiB per invocation, with a 1,800-second run budget.

| Checkpoint | Receipt | Result |
| --- | --- | --- |
| Unchanged raw Target, before proof | `build/GeneralRelativeMatchingTarget-001.json` | exit 0 |
| Actual comparison extension | `build/GeneralComparisonExtension-001.json` | exit 0 |
| Exact Main producer | `build/GeneralRelativeMatchingMain-001.json` | exit 0 |
| Literal expanded raw consumer | `build/GeneralRelativeMatchingRawConsumer-001.json` | exit 0 |
| All-owned/private/generated std3 and safety | `build/GeneralRelativeMatchingAudit-001.json` | exit 0 |

The gate covers all **8 declarations in all 5 owned modules**, including all
3 generated target declarations; there are no private declarations in this
packet. It rejects added axioms, unsafe declarations, partial declarations,
and `implementedBy`. Every owned declaration has at most `propext`,
`Classical.choice`, and `Quot.sound` as axiom dependencies. The exact producer,
extension and raw consumer were also checked explicitly. The audit does not
repeat the predecessor bank audit.

There were 5 successful attempts, 0 failures and 0 watchdog kills. Peak
observed RSS was 4,445,470,720 bytes. The extension build has one deprecation
warning for `continuousOn_iff_continuous_restrict`; it does not affect kernel
acceptance. Source snapshots, complete logs and JSON receipts are preserved.
`FINAL_VERIFICATION.json` verifies the frozen ordering and the current source,
object, receipt, log, environment and direct supplier bindings.

## Remaining DAG and handoff

There is **no remaining proof node for this assigned general matching
contract**. `sigma` remains an explicit input exactly as in the approved raw
target. This packet does not construct the prescribed section for actual
integer-frequency insertion. That separate producer remains an open
mathematical obligation. The root all-integer prescribed Euler correction
then needs the native boundary index, a common room/tau/epsilon and that newly
produced original prescribed section. See `REMAINING_DAG.json` for the exact
boundary. No zero-winding, framing-zero, iteration, DET or Poincare theorem is
claimed.

No Git, models, UI, push, foreign writes, dependency rebuilds, network changes
or account changes were used. Compiled objects stay local. The host receives
the exact file list in `HOST_COMMIT_FILES.txt` and hashes in `MANIFEST.sha256`;
the coordinator will create any commit. This author run has no new commit SHA.
