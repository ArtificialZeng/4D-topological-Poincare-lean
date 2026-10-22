# Actual all-integer smooth prescribed boundary germ

Contract: `e5b54216c2b9a5e03c2a47cf1ca4f86202fd5e9a`.
Exclusive scope: `research/git_codex/actual_integer_smooth_prescribed_boundary_germ`.
Status: **the unchanged full original target is proved**.

## Frozen target and exact export

`IntegerSmoothGermTarget.lean` is byte-for-byte the approved original spec
`182040df5fe2d4da8e08bdefeff047cdb8523f45`. Its own Target001 compiled with
official Lean 4.35 before any new proof build or proof source was written.
`TARGET_FREEZE.json` and `SPEC_ACCEPTANCE.json` bind those bytes and the
accepted original spec's current source, object and successful Target002
receipt. The frozen target has not been edited.

The exact producer is:

```lean
Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm.integerSmoothPrescribedBoundaryGermTarget_holds
```

It proves
`Poincare4D.ActualIntegerSmoothGermNextSpec.integerSmoothPrescribedBoundaryGermTarget`.
The raw telescope retains original `B/B'/theta`, `LiteralTheta`, genuine
integer `hf/hil`, literal `B'.beta = multiReplacement ... m`, arbitrary
topological `e`, `BoundaryComparison`, and the supplied actual `D'` for the
internally produced literal integer section. It accepts no Bool
`RelativeTwistGeometry`, assumed smooth germ, smoothness of old theta,
winding-zero, successful extension or successful homotopy premise.

The output is an actual open source neighborhood containing the entire
physical Frontier, a native C-infinity lift on that neighborhood with nonzero
actual derivative-quotient class, and a jointly continuous same-fiber nonzero
homotopy from the exact transported OLD prescribed class to that lift. It is
fixed at every original `prescribedAnchor E` point.

## Actual proof construction

`geometryOfRaw` derives its minimal integer context from the literal raw
inputs. It consumes the genuine `insertionGeometry` adapter and exactly the
`producedSection` already internal to the frozen spec. The context contains
only fitting, literal-old, actual insertion and prescribed-section facts. It
contains no desired germ, coefficient extension, margin, smooth approximation
or successful homotopy. The full theorem constructs it internally.

The actual integer fitting lower-ribbon image gives horizontal separation of
the changed strip from both original retained corner segments. The literal
integer `relativeStrip` and original `relativePatchInterior` have the same
source-map definition. The genuine outside equality germs therefore produce
an open ambient old/new equality room on both branches, including both
vertices. The zero-, one- and middle-anchor equations follow from the actual
`LiteralTheta` input and the original native fields, independent of frequency.

The middle coefficient proof uses the SAME `D'.coordinates` along the genuine
smooth real `edgeSource` curve. The actual boundary-value equation identifies
the native base there. Only its scalar coefficient is extended horizontally
to an ambient source strip. No off-edge native tangent cast is declared smooth,
and the topological comparison `e` is never declared smooth.

For corners, the produced open old/new equality room and the generic
`zeroSourceField_smoothAt_of_old_germ` / one-corner theorem give genuine open
coefficient rooms. The existing separated four-window gluing lemma then
produces one scalar germ matching ALL original closed anchors in the SAME
coordinates.

The actual prescribed section's `whole_continuous` and `whole_nonzero` fields
give continuity and nonzero coefficients. Compactness of the physical
Frontier gives a positive uniform margin; real and imaginary Tietze extensions
give an actual global continuous coefficient extension. Relative smooth
approximation is applied to these produced objects and the all-anchor germ.

Finally, the SAME genuine native frame reconstructs the smooth lift. An open
subroom where its coefficient is nonzero contains the entire Frontier and
has nonzero actual derivative-quotient classes. Explicit linear interpolation
in the supplied real-linear disk coordinates gives the joint nonzero
homotopy; the margin proves it avoids zero and the actual relative
approximation equation fixes every original anchor. This is a full proof of
the frozen target, rather than a conditional approximation wrapper.

## Exact raw and original consumers

`IntegerSmoothGermRawConsumer.lean` independently elaborates the literal full
frozen telescope/output as
`integer_smooth_prescribed_boundary_germ_expanded_raw_consumer`.

`IntegerSmoothGermZeroConsumer.lean` proves both:

- `zero_prescribed_correction_smooth_germ`, applying the exact new theorem to
  the SAME actual root `ZeroPrescribedCorrection` disk, literal prescribed
  section and integer coordinates.
- `original_zero_prescribed_smooth_germ_consumer`, calling the accepted root
  `originalZeroPrescribedFramingTarget_holds` from original inputs, internally
  obtaining the actual correction, and supplying its anchored smooth germ.
  No correction, smooth-germ-success or homotopy-success input is supplied by
  the caller.

Root zero choice and Euler mathematics are reused as accepted suppliers, not
reproved. Existing Bool-germ generic helpers are reused or adapted at their
genuine frequency-independent interfaces; no Bool geometry is manufactured.

## Author checkpoints and receipts

| Checkpoint | Current-source successful receipt |
| --- | --- |
| Frozen unchanged original target | `build/IntegerSmoothGermTarget-001.json` |
| Actual raw integer corner equality room and literal anchors | `build/IntegerGermGeometry-003.json` |
| Same-coordinate coefficient continuity, nonzero margin, extension and anchors | `build/IntegerGermCoefficients-001.json` |
| Real-curve/scalar-strip and open corner coefficient rooms | `build/IntegerGermRooms-001.json` |
| Actual all-anchor coefficient germ | `build/IntegerGermAllAnchors-001.json` |
| Applied actual relative approximation | `build/IntegerGermApproximation-001.json` |
| Exact native smooth-germ and anchored homotopy producer | `build/IntegerSmoothGermMain-002.json` |
| Literal full expanded raw consumer | `build/IntegerSmoothGermRawConsumer-001.json` |
| Root correction and original-input consumers | `build/IntegerSmoothGermZeroConsumer-001.json` |
| All-owned/private/generated std3 and safety | `build/IntegerSmoothGermAudit-001.json` |

Every receipt in the table exits 0. The official Lean 4.35 executable is pinned
in `environment/official435.json`; the owned wrapper bounds each invocation
to 240 seconds and 5 GiB, within the 1,800-second author run budget.

The final gate checks **all 52 declarations across all 10 owned modules**,
including all 7 generated declarations. There are no private declarations in
this packet. It rejects added axioms, unsafe, partial and `implementedBy`.
All owned axiom dependencies are contained in `propext`, `Classical.choice`
and `Quot.sound`. The six exact checkpoint/Main/raw/original-consumer exports
are checked explicitly. The accepted supplier bank is not rebuilt or
re-audited.

There are 13 preserved Lean attempts: 11 successful and 2 failed, with no
watchdog kills. `IntegerGermGeometry-001` failed because proof-only context
parameters were not explicitly included; this was corrected before the
successful Geometry002 and the final Geometry003 checkpoint.
`IntegerSmoothGermMain-001` failed because `intro` introduced the target's
`let P` binder instead of the coordinate datum; explicitly reducing that let
before introducing `D'` corrected it in Main002. These failed logs and source
snapshots remain unchanged. Any elaborator-generated `sorryAx` diagnostic in
the failed Main log is rejected by the final current-source gate; no accepted
owned declaration depends on it.

There is one warning in the final Geometry003 receipt: `geometryOfRaw` is a
proof-only record, and the style linter suggests `theorem` instead of `def`.
The actual kernel proof and safety checks pass. Peak observed RSS across all
attempts was 4,468,146,176 bytes.

`DIRECT_SUPPLIER_PINS.json` binds 21 current-source/current-object successful
supplier receipts, including the actual root zero producer. The environment
adds only six missing paths from that root producer's accepted archived
environment, preserving all prior import resolutions. The owned verification
checks source/object/log/snapshot/environment/receipt hashes, literal raw
expansion, actual import resolution, exact owned inventory and
Target-before-proof order. `FINAL_VERIFICATION.json` records PASS.

## Honest remaining DAG and handoff

There is no remaining proof node for this assigned full smooth-germ contract.
The result deliberately gives a homotopy to a smooth germ; it does not claim
that the smooth germ equals the old literal prescribed section everywhere.
The C4 homotopy-transfer/zero-extension bridge must supply its own proof and
is not counted here. The new frame consumer, framed thickening and ledger
work are separate. `REMAINING_DAG.json` records this boundary. No full
geometric framing, embedded Whitney, DET, Casson standardness or Poincare
completion is claimed.

The sealed whole-collar predecessor
`dc3ecc11d489eb732030bd56dc0a986971e0195e` and every other predecessor remain
unchanged. No Git, new models, UI, push, foreign writes, supplier rebuilds,
network or account changes were used. The coordinator owns the next host
commit; this run has no new commit SHA. `HOST_COMMIT_FILES.txt` gives the exact
host file list and `MANIFEST.sha256` its hashes. Compiled objects stay local;
all source, failure and receipt history is included in the text handoff.
