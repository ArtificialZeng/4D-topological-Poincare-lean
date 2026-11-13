# Report

## Proved targets

Both declarations are in namespace `Poincare4D.H1.Handle` and have the exact
frozen types from HA2Statements.

```lean
theorem ha_shrinkTubeTarget_holds : ha_shrinkTubeTarget U
theorem ha_adaptTubeTarget_holds : ha_adaptTubeTarget U
```

T3 takes T1 and the supplied centre chart and radial field as inputs. T4 takes
T1 and the unadapted tube as inputs.
T1, T2a and T2b remain external inputs. The original theorem
`poincare_4d_topological` remains incomplete.

## Construction details

T3 uses a = min C.r 1 / 80, s = -log a and equal positive scales a on the core
and normal coordinates. The tube is the negative-time radial flow of the
scaled centre chart. Its explicit inverse applies positive-time flow, the
centre-chart inverse and inverse scaling. Core agreement is proved by
integral-curve uniqueness at s > 0 and continuity at time 0.

T4 uses the pushed radial field and its positive rho-rate on an open tube
region. A finite compact-set bump construction gives a scalar b equal to 1
near the attaching sphere. The globally smooth field (b / rate) times the
pushed field is compactly supported in G and tangent to both ends. Its normal
coordinate and unit core direction are first integrals. The cutoff time is
smoothTransition(2 - norm z squared) times the required level difference.
Its flow time is constant along flow lines, giving an opposite-time inverse.
Uniform normal shrinking with 0 < e <= 1/80 places each attaching slice in the
unit-rate staying region. The affine level law and neatLevelTarget_holds give
the frontier adaptation field.

The finite bump cutoff and equal T3 scales are implementation choices within
the supplied flow routes. The half-space inverse-function fallback was unused.
Mixed placement is eliminated using the frozen site's placement_ne_mixed theorem.
Every HAUnadaptedTube and HTLocalTube field is constructed.

## Verification

Each proof module passed its probe before its single official build. All 18
official receipts, including HTAAudit-001, have exit code 0. The largest module has 163 lines.
All current proof sources, official snapshots, logs and objects match the
SHA-256 values in their official receipts. The source scan found no forbidden
proof token or axiom declaration. Compiler stylistic and deprecation warnings
remain in the logs.

HTAAudit passed probe 058 and official build HTAAudit-001 with exit code 0.
Both exact terminal types passed. Its closure walk checked 229 owned roots
and 49,342 constants and found exactly propext, Classical.choice and Quot.sound.
All 18 current sources, snapshots, logs and objects passed the final receipt
hash check. Every module used one successful official attempt.

## Official receipts

| Module | Exit | Receipt |
| --- | --- | --- |
| HTAAdapt | 0 | [HTAAdapt-001.json](build/HTAAdapt-001.json) |
| HTAAdaptNeighborhood | 0 | [HTAAdaptNeighborhood-001.json](build/HTAAdaptNeighborhood-001.json) |
| HTAAdaptTransport | 0 | [HTAAdaptTransport-001.json](build/HTAAdaptTransport-001.json) |
| HTAAudit | 0 | [HTAAudit-001.json](build/HTAAudit-001.json) |
| HTAField | 0 | [HTAField-001.json](build/HTAField-001.json) |
| HTAFieldCoords | 0 | [HTAFieldCoords-001.json](build/HTAFieldCoords-001.json) |
| HTAFieldCore | 0 | [HTAFieldCore-001.json](build/HTAFieldCore-001.json) |
| HTAFieldCutoff | 0 | [HTAFieldCutoff-001.json](build/HTAFieldCutoff-001.json) |
| HTAFieldGeometry | 0 | [HTAFieldGeometry-001.json](build/HTAFieldGeometry-001.json) |
| HTAFieldNormalize | 0 | [HTAFieldNormalize-001.json](build/HTAFieldNormalize-001.json) |
| HTAFieldSupply | 0 | [HTAFieldSupply-001.json](build/HTAFieldSupply-001.json) |
| HTAFieldTangency | 0 | [HTAFieldTangency-001.json](build/HTAFieldTangency-001.json) |
| HTAMap | 0 | [HTAMap-001.json](build/HTAMap-001.json) |
| HTAMapFlow | 0 | [HTAMapFlow-001.json](build/HTAMapFlow-001.json) |
| HTAShrink | 0 | [HTAShrink-001.json](build/HTAShrink-001.json) |
| HTAShrinkCore | 0 | [HTAShrinkCore-001.json](build/HTAShrinkCore-001.json) |
| HTAShrinkFlow | 0 | [HTAShrinkFlow-001.json](build/HTAShrinkFlow-001.json) |
| HTAShrinkGeometry | 0 | [HTAShrinkGeometry-001.json](build/HTAShrinkGeometry-001.json) |

All authored files are inside the assigned scope. No network, installation,
state-changing Git operation or sub-agent was used.
