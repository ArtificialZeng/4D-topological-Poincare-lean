# LEAD-CX-STAGE-BASE-A5 — R2 continuation

**StageBase is constructed from SBase.A1 alone. Full A5 remains conditional on three remaining field families.**

The accepted R1 partial package (`e0c2ceb1c`, as supplied by the lead) is preserved. No R1 source or freeze manifest was changed. R1's positive-sign junction target is false according to the independent review; the new assembly uses ParentCollarR2, pcollA2TargetR2, pcollA3JunctionTargetR2 and pcollParentHalfTargetR2. The unchanged corner and outside targets remain their exact frozen Props. PASS_WITH_SCOPE of R2 is not treated as a proof of those leaf Props.

## What is proved

`Poincare4D.SBA5.BaseR2.baseOfA1 T m hA1 : StageBase T m` is a concrete construction. Its only mathematical input is `hA1 : Poincare4D.SBase.A1`. The theorem `stageBaseData_of_A1R2` exposes precisely `A1 → ∀ T m, Nonempty (StageBase T m)`. No StageBase-existence hypothesis remains.

| StageBase field | Proof |
|---|---|
| chart | A1 boundary charts plus literal canonical block-interior charts (rawAtlas_of_A1), restricted to offBlock and lifted through A0 offSeamMap |
| off_seams | Every restricted point carries non-membership in the closed seam locus |
| cover | Stage block coverage plus the covering raw atlas; the point supplies a nonempty restricted domain |
| reads | Outside the seam locus, physicalBoundary equals raw block boundary; explicit subtypeRestr_source rewrite |
| compat | Same-block compatibility transports; different-block overlap would be a seam by A0 |
| canon | The canonical interior chart agrees on source with the transported raw canonical chart, followed by GoodChart compatibility |

The old failed candidate is untouched. The explicitly authorized NEW SBA5BaseR2 succeeded on its first probe (023) and first official build.

## R2 collar construction

A4 first supplies a child witness C. The exact arbitrarily-small A2R2 target supplies P with P.epsilon <= C.epsilon. The glued map uses the parent at nonpositive depth and the child otherwise. Its width is P.epsilon, so the exact R2 plug supplies parent piece charts without shrinking them or converting P to the false R1 ParentCollar.

| Collar field | Disposition |
|---|---|
| epsilon, positive, upper bound | ParentCollarR2 |
| periodic, inj | SBA5TransportR2, including adjacent-block cross-side exclusion |
| emb | Continuity and strict window injectivity proved in SBA5TopologyR2; only IsOpenMap remains |
| seam | R2 trace and A0 childMark = parentMark |
| off_seams, off_others | SBA5IncidenceR2 and SBA5AvoidanceR2 |
| child, child_interior, parent | SBA5TransportR2 |
| boundary | SBA5BoundaryR2: physicalBoundary exactly equals modelBoundary, including the closed rim |
| parentChart/source/apply | Explicit ParentCharts from pcollParentHalfTargetR2 |
| parentChart_base | Remaining compatibility family |
| childChart/source/apply | Explicit sheetTarget/sheetQ inverse construction, given emb; no chart-existence/formula residual |
| childChart_base | Remaining compatibility family |

SBA5OpenSeamsR2 proves that openSeams is exactly the union of corrected marks with open normal disks. It proves a closed seam point is in physicalBoundary exactly at its normal rim. The continuity proof includes the depth-zero outer annulus on the parent side, instead of incorrectly treating it as a closed child disk.

## Exact final hypotheses

`Poincare4D.SBA5.stageBase_of_leavesR2` has these hypotheses, in order:

1. `Poincare4D.SBase.A1`
2. `Poincare4D.SBase.A4`
3. `Poincare4D.ParentCollarLead.pcollA2TargetR2`
4. `Poincare4D.ParentCollarLead.pcollCornerSmoothTarget`
5. `Poincare4D.ParentCollarLead.pcollA3OutsideTarget`
6. `Poincare4D.ParentCollarLead.pcollA3JunctionTargetR2`
7. `Poincare4D.ParentCollarLead.pcollParentHalfTargetR2`
8. **`Poincare4D.SBA5.R2.CollarResidualTargetR2` — extra, OPEN.**

Conclusion: `Poincare4D.SmoothStageLead.stageBaseTarget`.

`smoothStage_of_leavesR2` has exactly the same eight hypotheses and concludes smoothStageTarget using the accepted rounding/reduction. The local/outside/junction A3 inputs are forwarded to the residual interface unchanged; this does not prove the remaining three properties from those inputs.

## Final frozen residual

`source/SBA5GapR2.lean` is frozen by GAP_R2_FREEZE.sha256. Its one extra Prop requests only the joint existence of:

1. phase-window `IsOpenMap` for the fixed glued map;
2. compatibility of the fixed parent charts with BaseR2.baseOfA1;
3. compatibility of the explicitly constructed child charts with that same base.

Existence of valid Halves and ParentCharts is provided as antecedent data by the proved A4/A2R2/plugR2 transports. The residual jointly selects suitable witnesses; it does not demand these properties for every arbitrary A2 profile. This avoids imposing unnecessarily strong universal profile conditions when A3 thresholds may require a suitable choice. It requests no base, boundary, seam avoidance, continuity, injectivity or chart-formula field. No inhabitant is supplied. These are the remaining construction obligations, not a proof of logical independence or impossibility.

The first R2 draft used a stronger universal quantifier on admissible witnesses. Its -001 build snapshots are retained. Final Gap and Assembly are the -002 receipts; all final hashes use that weaker existential formulation.

## Audit and boundaries

SBA5AuditR2 checks all generated and handwritten constants in the new mathematical modules and the five reused owned helper modules. Owned declarations reject axioms, unsafe, partial and implemented_by. The explicit closure walk follows types, opaque bodies, inductive constructors and recursor RHS; unknown constants throw, unsafe/partial constants throw, and every axiom outside propext/Classical.choice/Quot.sound throws. Exact-type theorems check the A1-only base and the eight-input final assembly.

A separate walk from the three new final theorems rejects ParentCollar, pcollA2Target, pcollA3JunctionTarget, pcollParentHalfTarget, the old AssemblyResidualTarget and both R1 assembly theorem constants. Shared unchanged foundational definitions are allowed. Thus the new result does not rely on the false R1 junction statement or an R1 collar inhabitant.

All Lean runs used the authorized probe/official wrappers, under 240 seconds and 8 GiB per process. No network, sub-agents, Git mutation, supplier edit, environment edit or write outside this scope was performed. R1 source freeze checks remain part of the new audit. INPUTS_R2_FREEZE.sha256 records the frozen leaf sources; INPUTS_R2.json records principal source/object hashes; SOURCE_R2_FREEZE.sha256 records the ten final mathematical sources. Official audit source is bound by its own receipt snapshot.

The original `poincare_4d_topological` remains INCOMPLETE. The frozen leaves and the three-field residual are hypotheses, not proved producers in this package.

## Final official receipts

| Module | Receipt | Exit |
|---|---|---|
| SBA5BaseR2 | build/SBA5BaseR2-001.json | 0 |
| SBA5TransportR2 | build/SBA5TransportR2-001.json | 0 |
| SBA5ChildChartsR2 | build/SBA5ChildChartsR2-001.json | 0 |
| SBA5IncidenceR2 | build/SBA5IncidenceR2-001.json | 0 |
| SBA5OpenSeamsR2 | build/SBA5OpenSeamsR2-001.json | 0 |
| SBA5AvoidanceR2 | build/SBA5AvoidanceR2-001.json | 0 |
| SBA5BoundaryR2 | build/SBA5BoundaryR2-001.json | 0 |
| SBA5TopologyR2 | build/SBA5TopologyR2-001.json | 0 |
| SBA5GapR2 | build/SBA5GapR2-002.json | 0 |
| SBA5AssemblyR2 | build/SBA5AssemblyR2-002.json | 0 |
| SBA5AuditR2 | build/SBA5AuditR2-001.json | 0 |

Audit: 234 owned constants; 145 theorem declarations; all-owned closure 82,430; new theorem-root closure 82,316; exactly propext, Quot.sound, Classical.choice. No forbidden R1 dependency in the new-root closure. Final source/snapshot/object/log hashes, all five manifests and principal frozen input source/object hashes verified. See VERIFICATION_R2.json.
