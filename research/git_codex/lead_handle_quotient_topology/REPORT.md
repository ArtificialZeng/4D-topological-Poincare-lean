# LEAD-CX-OB-QUOTIENT — proof report

2026-11-11. **DONE, author compiled and audited.** Independent acceptance remains the lead's decision. The original theorem remains INCOMPLETE.

## Exact proved endpoint

```lean
namespace Poincare4D.IdealHandleModel
theorem handleQuotientTopology_holds : handleQuotientTopologyTarget
```

The frozen target is unchanged, in module IdealHandleTargets. The proof supplies all its clauses: existence of a metric realization of the specified handle quotient; properness of every metric realization; the exact central type III fibre; the open saturated annular image; the open untouched collar with quotient restriction and injectivity; and the annular quotient homeomorphism commuting with the literal chart for every genuine metric Ambient quotient. No additional hypotheses or unproved leaf lemmas are introduced.

The frozen signature retains its leading idealAmbientRelationTarget premise. The proof can use the already proved idealAmbientRelation_holds directly. It does not require idealStepThreeTarget, shrinking, idealTheorem81Target, typeIIIFlatTarget, or whole-handle recognition. It proves topology of this ideal relation, not Theorem8.1, the actual Casson alpha quotient, beta recognition or Poincare.

## Construction and module order

1. **HandleKernel.** The generated handle relation is exactly equality, one transported Ambient pair, or a central-cell pair. Prove exactness on annular representatives, annular saturation, and singleton collar classes under the Ambient support condition. The classification argument is adapted from the independent review's RelationChecks scratch, with additional proved canonical-quotient and openness facts.
2. **HandleEnds.** Use the existing same_height theorem for Wh, strict disk heights (the disk tolerance is less than a gap width, and every gap has that much room to both global ends), and strict closed-hole heights. EqvGen induction proves invariance of each exterior height, in particular 0 and 1, and of the open interval (0,1). Together with actual c1 support this gives annular saturation.
3. **HandleCompactGeometry.** Retain the normal radius-4 circle in an auxiliary compact closed handle. Use the compact cylinder Real.Angle × [0,1] × closedBall(3). Its chart has positive radius and is injective. Ambient relation closedness follows from the existing compact core presentation and SupportedQuotientTopology, independently of Step3. The auxiliary handle kernel is the union of the diagonal, the central product cell squared and the continuous image of the compact Ambient kernel on that cylinder. This proves compactness/closedness including the inner seam.
4. **HandleCompactRelation.** The auxiliary kernel is an equivalence relation: height-0 invariance handles its meeting with the central cell. Height-1 invariance makes the deleted normal boundary saturated. Prove that restriction through the explicit retained-subtype homeomorphism agrees EXACTLY with the frozen HandleAlphaRel. No approximate homeomorphism is used.
5. **HandleMetricQuotient.** Apply SupportedQuotientTopology to the compact auxiliary relation: closed quotient, compact fibres, countable basis and compatible metric. Restrict this proper quotient to the saturated open retained part; factor imageRestriction through a subtype homeomorphism and a target restriction to reuse IsProperMap.restrictPreimage. This gives an actual proper metric handle quotient. QuotientComparison transports properness to every other metric realization.
6. **HandleAnnularComparison.** Corestrict the proved open injective annular chart to a homeomorphism onto annularImage. Both annular quotient restrictions are genuine quotient maps. Their kernels agree, so QuotientComparison gives the required homeomorphism and exact chart equation. Also prove the central fibre, collar saturation and injectivity.
7. **HandleQuotientTopology.** Assemble the exact frozen conjunction.
8. **AuditHandleQuotientTopology.** Check exact type/provenance and enumerate all constants of the seven proof modules, including private/generated names.

Each module was officially compiled before work on its successor; HANDOFF.md was updated after each. The compact auxiliary model avoids treating the entire noncompact open handle as compact. Removing the whole saturated normal-boundary set is justified by the proved endpoint invariant. The final quotient is a restriction of a proper compact quotient, not a presumed recognized handle.

## Official receipts

Every official command was `python3 environment/build.py <Module>` with the supplied unchanged Lean4.35.0 environment, 240s/8GiB caps. Every official attempt was the first for its module and exited0.

| Receipt | Exit | Peak RSS KiB |
|---|---:|---:|
| [AuditHandleQuotientTopology-001.json](build/AuditHandleQuotientTopology-001.json) | 0 | 4103408 |
| [HandleAnnularComparison-001.json](build/HandleAnnularComparison-001.json) | 0 | 3818480 |
| [HandleCompactGeometry-001.json](build/HandleCompactGeometry-001.json) | 0 | 3847312 |
| [HandleCompactRelation-001.json](build/HandleCompactRelation-001.json) | 0 | 3842144 |
| [HandleEnds-001.json](build/HandleEnds-001.json) | 0 | 3844832 |
| [HandleKernel-001.json](build/HandleKernel-001.json) | 0 | 3814096 |
| [HandleMetricQuotient-001.json](build/HandleMetricQuotient-001.json) | 0 | 3836608 |
| [HandleQuotientTopology-001.json](build/HandleQuotientTopology-001.json) | 0 | 3805392 |

Audit output: `OWNED_CONSTANTS 89`; `HANDLE_QUOTIENT_TOPOLOGY_EXACT_FROZEN_TYPE_OWNED_STD3_PASS`. The gate rejects an owned axiom, unsafe/partial/implementedBy declarations, and transitive axioms outside propext, Classical.choice, Quot.sound. It checks the theorem type with literal expression equality to mkConst of the frozen target, verifies IdealHandleTargets provenance, and follows owned auxiliary declarations to verify consumption of supported_metrizable, quotient_comparison and idealAmbientRelation_holds from their expected modules. The final printed theorem axioms are exactly the three standard ones.

## Probe ledger and all compile failures

Probes use the supplied `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` runner and are not official receipts. Retained logs and exact snapshots are linked below.

| Probe run | Exit |
|---|---:|
| [001-Imp](dev/probe/runs/001-Imp/log.txt) | 0 |
| [002-HandleKernel](dev/probe/runs/002-HandleKernel/log.txt) | 0 |
| [003-HandleEnds](dev/probe/runs/003-HandleEnds/log.txt) | 0 |
| [004-HandleCompactGeometry](dev/probe/runs/004-HandleCompactGeometry/log.txt) | 1 |
| [005-HandleCompactGeometry](dev/probe/runs/005-HandleCompactGeometry/log.txt) | 0 |
| [006-HandleCompactRelation](dev/probe/runs/006-HandleCompactRelation/log.txt) | 1 |
| [007-HandleCompactRelation](dev/probe/runs/007-HandleCompactRelation/log.txt) | 0 |
| [008-HandleMetricQuotient](dev/probe/runs/008-HandleMetricQuotient/log.txt) | 0 |
| [009-HandleAnnularComparison](dev/probe/runs/009-HandleAnnularComparison/log.txt) | 0 |
| [010-HandleQuotientTopology](dev/probe/runs/010-HandleQuotientTopology/log.txt) | 0 |

Only two failed Lean compiles:

- Probe004 HandleCompactGeometry, exit1: missing `Metric` namespace for closedBall, unapplied arguments to isCompact_closedBall and the implicit type argument to isCompact_diagonal. Corrected namespace and explicit arguments; probe005 passed.
- Probe006 HandleCompactRelation, exit1: Lean inferred the wrong subtype for three congrArg Subtype.val expressions. Replaced them with explicitly typed ClosedHandle-to-complex-pair coercions; probe007 passed.

No official compile failed, no job was killed, and no unchanged killed job was rerun. No strike threshold was reached. Failed probe logs contain Lean's automatic error-recovery terms; no explicit placeholder was introduced and no successful source contains one. Official logs have only harmless style/unused-simp/deprecated-spelling warnings in the geometry/metric helper modules; the endpoint and audit builds are clean.

A noncompile JS orchestration call had a quote typo and was immediately corrected. A read-only guessed CompactQuotient source path did not exist; its prepared imported tools were used instead. Neither was a Lean strike.

## Scope and validation

All writes are inside lead_handle_quotient_topology. The frozen model/targets and supplied Ambient packages were read-only. Their handle target freeze hashes were rechecked successfully. No Git operation, install, environment/config edit, dependency rebuild, subagent or external communication occurred. The source count is 605 lines for the seven proof modules, plus the audit.

No new standardness/actual-branch comparison or majorant approximation theorem is claimed. All leaves required by this assigned target are proved; there are no pending weak-prover leaves. Full artifact hashes and per-module failed-build counts are in HANDOFF.md and ARTIFACTS.sha256.
