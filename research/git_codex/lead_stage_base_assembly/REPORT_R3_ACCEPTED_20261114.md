# A5 certified-base continuation 3

## Partial delivery

The certified off-seam base, full child-chart/base-chart compatibility, the parent-only residual reduction and conditional R3 assembly are officially compiled. Parent-chart/base-chart compatibility remains open. The requested residual-free `stageBase_of_leavesR3`, `smoothStage_of_leavesR3` and two-input `smoothStage_of_A2_and_junction` remain pending.

## Certified base and frozen gap

`SBA5BaseR3` selects `R2.CertifiedRawAtlas` in its strong type through `BaseR3.certifiedFamily`. `BaseR3.rawFamily_literal` retains the literal-shape/canonical certificate for every selected chart. `baseOfA1Certified` projects the raw atlas only when passing it to the accepted `BaseR2.baseOfRaw` constructor. All seven `StageBase` fields use the accepted off-seam transport proofs. `raw_transition_to_certified_base` gives the relative compatibility reduction for this selected family.

`SBA5GapR3` defines the exact authorized R2 residual with `baseOfA1Certified` substituted. Its source SHA256 is

```
0a7a9554b568e4abddf5f8e116a7967bb985c723cc0c35c79d1dbafa70319e53
```

`GAP_FREEZE_R3.sha256` verifies these bytes. `SOURCE_R3_FREEZE.sha256` covers the fifteen new official modules. The previous accepted source/gap/input manifests still verify.

## Child compatibility and collar openness

`R3.concreteHalves` in `SBA5R3Halves` uses the explicit `SBase.childMap` at exactly the chosen parent width. This witness choice is an implementation decision. It lets the Stage child chart be identified on its source with the transported raw child chart.

The child proof covers every certified chart shape.

| Certified raw chart | Proof |
|---|---|
| NormalChart | Accepted `SBase.childChart_normal_compat` |
| Plumbing Formula | Local-inclusion and retained-band source disjointness |
| Outer Formula | Equality on source with the canonical outer chart and OutsideCoordinates compatibility |
| Rim Formula | Explicit rim inverse and smooth transition, valid for all frozen `η < normalRadius` |
| Port Formula | Port/local branch separation from the child retained band |
| Canonical block chart | `childChart_good` and the canonical compatibility field |

`R3.raw_child_compat_certified` assembles the six cases using the retained certificate. `R3.child_compat_certified_base` transports the result to every certified Stage base chart, for all phases and angular parameters. `R2.collarOpenness_holds` supplies openness for the concrete halves. `R3.parentCharts_changeChild` preserves a supplied parent chart while changing its child witness.

`R3.collarResidualTargetR3_iff_parent` proves

```lean
R3.CollarResidualTargetR3 ↔ R3.ParentCompatibilityTargetR3
```

The remaining right-hand Prop asks for a parent witness `P` and parent charts over `concreteHalves s P` compatible with every chart of `baseOfA1Certified`. It retains the corner-smoothness, outside-A3 and R2 junction-A3 implications of the frozen residual. The remaining parent-chart transitions in block coordinates have yet to be constructed.

## Parent-side attempts and stopping point

`SBA5R3ParentFacts` proves junction cutoff agreement on an inner interval, zero profile derivative at the attaching radius, and local derivative bounds. `SBA5R3ParentClip` constructs a smooth clipping function with a global derivative bound and its rescaled version near the attaching radius.

The preliminary `profile_local_extension` candidate in `dev/probe/SBA5R3ParentExtension.lean` stopped after three failed probes 080, 081 and 082, each exit 1. Probe 082 leaves one type mismatch at line 79 between the real Lipschitz coefficient `L'` and the coercion of its `NNReal` packaging. The archived candidate and logs are preserved. It has no compiled probe or official object and has no official consumers. Parent-chart compatibility requires further work beyond this preliminary lemma.

## Exact compiled hypothesis lists

`stageBase_of_leavesR3_of_residual` concludes `stageBaseTarget`. `smoothStage_of_leavesR3_of_residual` concludes `smoothStageTarget`. Each has exactly these eight hypotheses, in order.

1. `SBase.A1`
2. `SBase.A4`
3. `ParentCollarLead.pcollA2TargetR2`
4. `ParentCollarLead.pcollCornerSmoothTarget`
5. `ParentCollarLead.pcollA3OutsideTarget`
6. `ParentCollarLead.pcollA3JunctionTargetR2`
7. `ParentCollarLead.pcollParentHalfTargetR2`
8. `SBA5.R3.CollarResidualTargetR3`

The smooth theorem uses the accepted `smoothStage_of_targets`, which composes `smoothStage_of_seams` with `SSRimRounding.singleSeamRoundingTarget_holds`.

`PCSSmooth`, `PCSOutside` and `PCSPlug` import successfully. Their proved suppliers and the accepted `SBase.a1_holds` / `SBase.a4_holds` are used in `smoothStage_of_A2_junction_and_parent`. Its exact three hypotheses are

1. `ParentCollarLead.pcollA2TargetR2`
2. `ParentCollarLead.pcollA3JunctionTargetR2`
3. `SBA5.R3.ParentCompatibilityTargetR3`

Its conclusion is `smoothStageTarget`. The parent compatibility premise is explicit in its type.

## Official receipts

All fifteen new official modules passed their first official build through the prepared Lean 4.35.0 wrapper.

| Module | Receipt | Exit code |
|---|---|---|
| `SBA5BaseR3` | `build/SBA5BaseR3-001.json` | 0 |
| `SBA5GapR3` | `build/SBA5GapR3-001.json` | 0 |
| `SBA5R3ChartTools` | `build/SBA5R3ChartTools-001.json` | 0 |
| `SBA5R3Halves` | `build/SBA5R3Halves-001.json` | 0 |
| `SBA5R3ChildGeometry` | `build/SBA5R3ChildGeometry-001.json` | 0 |
| `SBA5R3RimFacts` | `build/SBA5R3RimFacts-001.json` | 0 |
| `SBA5R3RimCompat` | `build/SBA5R3RimCompat-001.json` | 0 |
| `SBA5R3OuterCompat` | `build/SBA5R3OuterCompat-001.json` | 0 |
| `SBA5R3ChildRaw` | `build/SBA5R3ChildRaw-001.json` | 0 |
| `SBA5R3ChildTransport` | `build/SBA5R3ChildTransport-001.json` | 0 |
| `SBA5R3ParentFacts` | `build/SBA5R3ParentFacts-001.json` | 0 |
| `SBA5R3ParentClip` | `build/SBA5R3ParentClip-001.json` | 0 |
| `SBA5R3ParentReduction` | `build/SBA5R3ParentReduction-001.json` | 0 |
| `SBA5AssemblyR3` | `build/SBA5AssemblyR3-001.json` | 0 |
| `SBA5AuditR3` | `build/SBA5AuditR3-001.json` | 0 |

Maximum official elapsed time was 26.530 seconds. Maximum sampled official RSS was 4,815,456 KiB. `VERIFICATION_R3.json` records the exact source, snapshot, object, log and receipt hashes, and the corresponding successful probes. Every module has a passing probe with the same Lean code. The GapR3 source differs from its probe only in its revision-number comment.

## Throwing audit

`SBA5AuditR3` checks 387 owned constants, including 262 theorem declarations. The full closure has 83,527 constants and the R3 root closure has 83,243. Both use exactly `propext`, `Quot.sound`, `Classical.choice`.

The walk throws on an unknown constant. It follows declaration types, opaque bodies, inductive constructors and recursor-rule right-hand sides. It checks owned declarations for axiom, unsafe, partial and implemented-by status. It rejects unsafe/partial closure constants and every axiom outside the allowed three. Exact-type checks verify the base existence, full child compatibility, residual equivalence, eight-input assembly and three-input terminal.

The R3 root closure excludes the R1 collar/targets, the old weak selected `BaseR2.baseOfA1`, its weak choice function, the R2 residual and the old assembly theorems. The audit verifies the strong atlas has exactly `raw` and `literal` fields. It checks that the unresolved residual inhabitants and requested residual-free theorem names are absent.

Nine freeze manifests verify, including six previous accepted manifests and the new gap/source/input manifests. `INPUTS_R3.json` records fourteen current supplier source/object pairs. Source keyword checks and the kernel closure audit pass. The failed ParentExtension candidate is excluded from all official modules.

## Process deviations

The initial batched inspection and a later LEAN_PATH inspection exceeded the requested 8 KB output cap. Probe 071 was terminated by the prepared 240-second watchdog. Probe 076 ran before its dependency object was available. Audit probe 083 failed because its exact-type helper was declared as a theorem returning data. Audit probe 084 completed both closure walks, then failed to write the object because its output argument duplicated the probe object directory. Probe 085 and official AuditR3-001 both exit 0.

`REPORT_RESIDUAL_R2_ACCEPTED.md` preserves the previous accepted report. `HANDOFF_R3_CHECKPOINT_HISTORY.md` preserves this turn's per-module checkpoints. All writes stayed in the allocated scope. The original `poincare_4d_topological` remains incomplete.
