# LEAD-CX-H1-TUBEPARTS — continuation 2

**T1, T2a and T2b are proved at their exact frozen types.**
Original `poincare_4d_topological`: **INCOMPLETE**.

T1 and the previous prerequisites were accepted by Claude's gate `AcceptH1TubeT1`
(commit `bb62398b2`). This continuation completes the centre chart and radial field.
No frozen statement or accepted source was edited.

## Exact suppliers

All theorem names are in `Poincare4D.H1.Handle`, with precisely the frozen P/U typeclasses.

| Target | Theorem | Import | Official exit |
|---|---|---|---|
| T1 | `ha_flowRegularityTarget_holds : ha_flowRegularityTarget U` | HTPFlow | 0 (previous run, accepted) |
| T2a | `ha_centerChartTarget_holds : ha_centerChartTarget U` | HTP2Center | 0 |
| T2b | `ha_radialFieldTarget_holds : ha_radialFieldTarget U` | HTP2Radial | 0 |

These supply the first three inputs of the existing
`ht_oneCoreTubularTarget_of_parts`. The frozen T3 shrinking and T4 adaptation suppliers are still
required by that assembly. This scope makes no claim that they or the original theorem are proved.

## T2b construction

`HTP2RadialSection` proves the smooth Euclidean representative lemma and smooth pullback of a
Euclidean field through a coordinate PartialDiffeomorph, including its exact derivative value.
`HTP2RadialInChart` constructs local radial sections: extend the chart-coordinate core smoothly
near the selected point, use the already proved Euclidean retraction/radial extension, pull it
back through the chart, and isolate the compact embedded core from its remainder.

`HTP2RadialInterior` uses actual interior coordinates, whose open source avoids both ends.
`HTP2RadialHalf` constructs a field on P using the projected immersion, then pulls its zero-normal
horizontal lift into W. It proves zero height derivative and the correct P derivative, and uses
`ha_tangent_eq_zero` and `ha_core_height_deriv_zero` for exact agreement with the core vector.
This works for both physical ends, including points on the unit sphere.

`HTP2RadialGlue` follows the accepted HLFGlue section-sum pattern and directly reuses
`hlf_scalar_normalization`. Finitely many SmoothBumpFunction patches cover the compact core.
The normalized sum is smooth, has compact support inside G, is tangent to the ends and equals
`mfderiv ... S.core x (-x)` on the WHOLE closed unit core disk. No countability assumption.
`HTP2Radial` supplies the exact frozen target, with mixed placement eliminated by the frozen lemma.

## T2a construction

`HTP2CenterInterior` uses actual interior coordinates, a smooth representative of the core in
ONE Euclidean chart, linear normal completion and the ordinary inverse function theorem.
The chart and its inverse are explicit compositions. A small haBox gives all frozen fields.

`HTP2CenterCoordinates` packages this ordinary normal-coordinate construction for reuse in P.
`HTP2CenterSplit` explicitly splits `Disk (5-k)` into physical height and `Disk (4-k)`; its first
coordinate is exactly `fc`. `HTP2EndProduct` and `HTP2EndTop` supply the actual bottom/top product
maps with smoothness, inverse and physical-stratum laws. `HTP2CenterSubtype` restricts a base
normal chart whose image lies in U to the open manifold U.

`HTP2CenterHalfTransfer` takes the ordinary base normal chart times height. Its inverse is the
base-chart inverse composed with the base projection, combined with physical height by the
linear split. The image is proved open by the equality
`chart '' haBox = A ∩ inv ⁻¹' ball 0 r`, where A is an open ambient patch. This uses explicit
left/right inverse laws and continuity, not an inverse function theorem through the boundary.
Smoothness through the boundary reuses `haIb_smooth` / `haIt_smooth`.
`HTP2CenterHalf` supplies both physical half cases and `HTP2Center` supplies the frozen target.

## Official receipts

Every module was successfully probed before its official build. All official proof-module
attempts below exited 0 on the FIRST attempt. No official failure/strike or watchdog kill.
All official executions used the immutable supplied `environment/build.py`, Lean 4.35.0,
240 seconds and 8 GiB per process. All modules are <=400 lines.

| Module | Receipt | Exit |
|---|---|---|
| HTP2Center | build/HTP2Center-001.json | 0 |
| HTP2CenterCoordinates | build/HTP2CenterCoordinates-001.json | 0 |
| HTP2CenterHalf | build/HTP2CenterHalf-001.json | 0 |
| HTP2CenterHalfTransfer | build/HTP2CenterHalfTransfer-001.json | 0 |
| HTP2CenterInterior | build/HTP2CenterInterior-001.json | 0 |
| HTP2CenterSplit | build/HTP2CenterSplit-001.json | 0 |
| HTP2CenterSubtype | build/HTP2CenterSubtype-001.json | 0 |
| HTP2EndProduct | build/HTP2EndProduct-001.json | 0 |
| HTP2EndTop | build/HTP2EndTop-001.json | 0 |
| HTP2Radial | build/HTP2Radial-001.json | 0 |
| HTP2RadialGlue | build/HTP2RadialGlue-001.json | 0 |
| HTP2RadialHalf | build/HTP2RadialHalf-001.json | 0 |
| HTP2RadialInChart | build/HTP2RadialInChart-001.json | 0 |
| HTP2RadialInterior | build/HTP2RadialInterior-001.json | 0 |
| HTP2RadialSection | build/HTP2RadialSection-001.json | 0 |

`HTPAudit2-001` through `HTPAudit2-008` all exited 0 while the cumulative owned-module list
expanded. Final receipt: `build/HTPAudit2-008.json`, official exit **0**, preceded by successful
probe `081-HTPAudit2` (exit 0). All three EXACT frozen target types passed. Every owned
declaration, including generated/private declarations, is safe, total and has no implementation
override. The full closure of **167 owned declarations / 53,041 known constants** was traversed;
the only axioms are `propext`, `Classical.choice`, `Quot.sound`. The final source matches its
receipt before/after SHA256. Peak RSS: **4,806,528 KiB**, below the 8 GiB cap.

The results are author verified and ready for Claude's acceptance gate. T1 already has the lead's
acceptance; this report records successful proof/verification of the continuation outputs.

## Reproducibility and scope

`PROVENANCE2.json` hashes the frozen inputs, the lead-updated environment, the reused HLF
sources/objects and horizontal-lift source/object. The earlier `PROVENANCE.json` is retained
as evidence of the first run (its environment hash predates the lead's authorized update).
Every official receipt records a source snapshot, before/after SHA256, object hash, log hash,
command, timestamps, peak RSS, watchdog status and exit. Final proof sources match their receipts.
All writes remain inside the assigned scope. No network, subagents, Git state changes, installs,
configuration/toolchain edits or changes to another scope were used. Existing WIP is preserved.
