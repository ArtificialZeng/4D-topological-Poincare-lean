# Original H3 endpoint orientation calibration

The proof keeps the actual pair certificate, both original corner models, the selected ascending tube and the original four-patch collar. It computes the chart gauge at each hit and relates the two upper coefficients to the recorded opposite B-system signs.

## Exact corner and R2 formulas

`original_corner_endpoint_level_transition` proves that the actual coordinate transition from the level chart to the swapped corner is the inverse of the literal branch derivative followed by the swap. This uses `CornerChart.chart_eq` on the original chart and the actual open inverse germ. Swapping the two complex coordinates makes two transpositions of the four real basis vectors, giving determinant (+1).

`original_corner_endpoint_gauge` gives the actual corner gauge as the original level chart gauge times the real sign of the branch determinant. `original_hit_corner_r2_calibration` compares the branch determinant with the R2 oriented intersection of the same two sheets at the same hit. The intermediate level chart gauge cancels. The corner gauge is the R2 pullback gauge times the two original source-change signs times the oriented intersection sign. The formula allows either sign for each actual coordinate change.

## Transport and original consumer

The R2 chart transition on an overlap is identified by an equality of germs with the actual R2 coordinate transition. Its positive derivative determinant is supplied by `OrientedCharts.positive_transition`. The ambient pullback gauge is therefore constant along the original ascending physical arc wherever those R2 charts admit native pullbacks. The source changes are likewise constant along the two exact parameter arcs in their same native punctures. The first ascending endpoint is the end of the source arc and the second ascending endpoint is its start.

`original_pasted_upper_seam_opposite_of_r2_coverage` gives one common calibration factor at the two original hit centers, consumes the exact same upper strip and shared jet and produces opposite signs for the two full upper overlaps. It consumes the recorded B-system signs through the explicit compatibility `B.signs = O.signed`. It keeps the same `Q`, `Tubes` and `H`.

## Remaining original inputs

- `OriginalAscendingR2Coverage` requires a native admitted pullback of the selected R2 ambient chart at each point of the original ascending arc. Its chart has a genuine open domain, maps into the R2 chart source and reads the literal `M.into` map there. `OpenLevelRoom` and `LocalAdmission` provide these fields locally through `levelR2Pullback`.
- `OriginalSourceR2Coverage` requires native admissions of the R2 oriented source charts along the original descending and ascending parameter arcs. `sourceR2Pullback` consumes an actual `LocalAdmission` of the specified oriented source chart.
- The theorem has the same native level orientation, original hit admissions and exact label compatibility as explicit inputs. The frozen `IntersectionAmbient` provides a continuous topological embedding and positive R2 chart changes. Those fields do not supply native smooth pullback compatibility on the original level or either native source sphere. The R2 record gives derived signs on its own B-system. The bridge to the recorded signs of the original B-system must retain its original sheet maps.
- The exact first-column winding around the entire frontier, its zero obstruction and the prescribed framing and disk embedding remain unproved in Lean.

## Modules

| Module | Result |
|---|---|
| `H3EndpointCornerGauge` | Literal corner differential, positive real swap and level-gauge product |
| `H3R2GaugeTransport` | Actual R2 chart overlap, positive determinant and connected ambient chart transport |
| `H3OriginalR2EndpointCalibration` | Literal hit gauge formula and common calibration on the original physical arc |
| `H3R2SourceSignTransport` | Actual source derivative sign comparison and connected transport |
| `H3OriginalPairedUpperOrientation` | Same-collar opposite upper signs under the stated R2 compatibility |
| `H3OriginalEndpointCalibrationAudit` | Exact terminal type and kernel proof dependency gate |

## Verification

All six official Lean 4.35.0 builds exited zero with no warnings. The final audit checked the exact terminal type, 20 declaration owners, seven direct supplier call checks, 62 owned declarations and 64,022 declarations in the kernel dependency closure. It found only `Quot.sound`, `Classical.choice` and `propext`. Source binding verified 30 committed upstream source and receipt pairs and the six local builds. The evidence is in `VERIFICATION.json` and the six `build/*-001.json` receipts. The final audit took 29.64 seconds with peak RSS of 4.99 GiB.
