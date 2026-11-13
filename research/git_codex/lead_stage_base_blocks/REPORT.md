# LEAD-CX-STAGE-BASE-A14 — final report

2026-11-13. Claude leads. Completed the frozen raw finite-block A4 and A1
obligations in the assigned scope. No StageBase or SeamCollar structure was
assembled, and neither `stageBaseTarget` nor `poincare_4d_topological` is claimed.

## Exact statements and principal results

`source/SBaseStatements.lean` is unchanged. Its official receipt is
`build/SBaseStatements-001.json` (exit 0); the frozen SHA256 remains
`a6f05ffef85c3c232bdfafeb5d5af70d2f0eb437b9387ca6ca87bf0dc554d0d7`.
The comments in the frozen statements identify the StageBase/SeamCollar fields
for which these raw-block lemmas are intended.

* `Poincare4D.SBase.a4_holds : A4` proves the child collar obligation.
  `SBaseChildChart` uses the importable `Poincare4D.PlumbingRadialWindow`
  supplier and `childMap_open` to construct an OpenPartialHomeomorph. Its target
  is exactly `u₀ < δ`, `|u₁ − τ| < 1/4`, `0 < u₂ < ε`, `|u₃ − θ| < π` in H4.
  Its source is exactly the image of `childPiece ∩ phaseWindow`, and its inverse
  is `childMap` at `(Complex.mk u₁ u₂, (δ − u₀) • exp(i u₃))`. The forward
  evaluation is the frozen `childChart_apply`; the closed normal sheet is included.
* `SBaseChildCompat` proves GoodChart and compatibility with every frozen
  NormalChart. `SBaseChildTransitions` additionally proves the exact actual
  transition and its locally fixed integer branch: height `(normalRadius/δ)u₀`,
  base `(outerRadius − u₂) • exp(2πi u₁)`, and relative normal angle
  `2π twist u₁ + u₃ − 2πk − γ`. The integer k is fixed on a neighborhood of each
  overlap point, including physical-boundary points. These are proved identities,
  not additional assumptions.
* `Poincare4D.SBase.a1_holds : A1` proves all five stratum targets and the full
  family target. The constructors are `normalChart`, `plumbingChart`,
  `rootOuterChart`, `rootRimChart`, and `portChart`. Each has its frozen explicit
  inverse domain, reads the literal boundarySet, and is compatible with every
  canonical blockFamily chart.
* `Poincare4D.SBase.a1_block_family : A1BlockFamily` uses `BaseIndex sign` and
  `baseChart sign`. It proves all 25 chart-pair cases, including port/plumbing
  overlaps and both corner types, and literal boundary coverage by quotient
  induction. Concave plumbing uses `(D, σ, α₁, α₂)` and the radial inverse;
  convex rim transitions use smooth face extensions and angular cancellation.

## Official evidence

All current sources have successful official receipts, with no warnings.
All 33 official receipts in this scope have exit 0; no official build failed.
Only `python3 environment/build.py <Module>` and the prepared probe runner
invoked Lean 4.35.0. No module reached its strike limit.

| Module | Current official receipt | Exit | Failed probes (all runs) |
| --- | --- | --- | --- |
| `SBaseAudit` | `SBaseAudit-015.json` | 0 | 2 |
| `SBaseBlockChartsCross` | `SBaseBlockChartsCross-001.json` | 0 | 0 |
| `SBaseBlockChartsFamily` | `SBaseBlockChartsFamily-001.json` | 0 | 1 |
| `SBaseBlockChartsNormal` | `SBaseBlockChartsNormal-001.json` | 0 | 4 |
| `SBaseBlockChartsOuter` | `SBaseBlockChartsOuter-001.json` | 0 | 1 |
| `SBaseBlockChartsPlumbing` | `SBaseBlockChartsPlumbing-001.json` | 0 | 2 |
| `SBaseBlockChartsPlumbingChart` | `SBaseBlockChartsPlumbingChart-001.json` | 0 | 8 |
| `SBaseBlockChartsPlumbingCompat` | `SBaseBlockChartsPlumbingCompat-001.json` | 0 | 1 |
| `SBaseBlockChartsPortPlumbing` | `SBaseBlockChartsPortPlumbing-001.json` | 0 | 0 |
| `SBaseBlockChartsPorts` | `SBaseBlockChartsPorts-001.json` | 0 | 4 |
| `SBaseBlockChartsRim` | `SBaseBlockChartsRim-001.json` | 0 | 4 |
| `SBaseBlockChartsRimCompat` | `SBaseBlockChartsRimCompat-001.json` | 0 | 3 |
| `SBaseBlockChartsRimFaces` | `SBaseBlockChartsRimFaces-001.json` | 0 | 1 |
| `SBaseChild` | `SBaseChild-001.json` | 0 | 3 |
| `SBaseChildChart` | `SBaseChildChart-001.json` | 0 | 3 |
| `SBaseChildCompat` | `SBaseChildCompat-001.json` | 0 | 4 |
| `SBaseChildOpen` | `SBaseChildOpen-001.json` | 0 | 2 |
| `SBaseChildTransitions` | `SBaseChildTransitions-001.json` | 0 | 2 |
| `SBaseStatements` | `SBaseStatements-001.json` | 0 | 1 |

Archived lookup probes are separate from theorem modules. In this continuation,
compact family probe 086 reached the 240 s cap; the explicit proof passed in
088 and canonical probe 090. Audit probe 089 encountered an older coverage-only
probe object; refreshing that object resolved the missing A1 declarations.
The audit correctly rejected the failed elaboration. Final audit probes 091 and
095 passed. These diagnostics did not weaken any theorem or audit condition.
Supplemental transition probe 094 passed after two failed probes.

## Throwing audit and integrity

`build/SBaseAudit-015.json` has exit 0. The audit checks exact frozen theorem
types, all owned constants, safety and compiler implementation attributes, and
an explicit recursive constant-closure walk. Missing or unknown constants,
disallowed declarations, or nonstandard axioms throw errors.

Final result: **671 owned constants, 504 theorems, closure 40,606**. The only
axioms are `Classical.choice`, `propext`, and `Quot.sound`.

`python3 dev/verify_delivery.py` passes for all 19 current modules. It checks
current source, official snapshot, object, log and environment hashes, unchanged
statement freeze, successful receipts and the forbidden-token scan. The record
is `dev/SOURCE_RECEIPT_CHECK.json`; all other nonofficial JSON remains in dev.
Official build receipts and their official artifacts remain in build.

## Integration boundary

The frozen A1/A4 obligations are complete. A5 carrier transport, tube/excision
restrictions, and assembly into the frozen StageBase/SeamCollar structures are
separate lead-owned work. Raw-block boundary coverage must be transported and
restricted in that assembly. No implication from interior compatibility alone
is used to assert childChart_base for an arbitrary StageBase.

All writes stayed inside this task scope. No Git state changes, network,
subagents, installs, environment/configuration edits, or supplier edits occurred.
The accepted earlier child geometry/topology and plumbing model modules are
preserved. REPORT.md and HANDOFF.md were updated at module checkpoints; this
final report consolidates those checkpoints.
