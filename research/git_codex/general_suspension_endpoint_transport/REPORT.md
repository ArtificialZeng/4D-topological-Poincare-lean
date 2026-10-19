# General native suspension endpoint and literal sublevel transport

This package constructs the actual ambient endpoint homeomorphism on the unchanged `ProperCobordism.CappedCylinder U` for **any** already-proved `GeneralComparisonSuspension U H ε`. The public endpoint and literal sublevel homeomorphisms take S alone, with no externally supplied dynamics, inverse, sign-preservation certificate, single critical point, affine parameter dependence, deep-separation inequality, or whole-W boundaryless atlas.

## Actual proof

1. `GeneralSuspensionDynamics.lean` consumes the real `S.hasProductCompleteSolutionFamily`. It derives global joint continuity from the existing compact-support flow continuity theorem; initial value, flow group law, integral-curve equation, separate original-end preservation, support invariance, off-support stationarity and local joint smoothness come from actual native completeness. It also constructs time-t homeomorphisms on W×R.
2. `GeneralScalarTraces.lean` constructs the genuine scalar trace `ρ(x,s)*temporalCutoff(s)` on the real line and its complete curve. Its product with the fixed spatial point solves the original native suspension off the actual active projection. ODE uniqueness proves arbitrary-time spatial stationarity there. The actual flow group law then proves active membership is invariant; trapping is not assumed.
3. `GeneralTimeTracking.lean` derives the parameter derivative from the actual integral-curve equation. Global time velocity bounds [0,1] give confinement for forward times [0,1] from parameter zero and backward times [-1,0] from parameter one. On the active set the actual time-unit property then proves the respective parameter is t and 1+t. No globally unit parameter speed is asserted.
4. `GeneralEndpointHomeomorph.lean` defines forward x=`(flow (x,0) 1).1` and backward x=`(flow (x,1) (-1)).1`. Their inverse laws split into active unit-time tracking and off-active spatial stationarity. Global continuity supplies the actual ambient homeomorphism, preserving each original end separately.
5. `GeneralSublevelTransport.lean` proves sign preservation for arbitrary H. On active trajectories, actual joint differentiability and the suspension zero-rate strip permit the existing pure scalar band-sign lemma; no trajectory confinement to that strip is assumed. Off the active set, spatial stationarity reduces to the original x, and the cutoff-one property makes membership in the zero band impossible, so continuity/differentiability prevents a sign change.
6. The public `GeneralComparisonSuspension.endpointHomeomorph` chooses the **constructed** dynamics internally. `endpoint_sublevel_iff` proves exactly `H(endpoint x,1) ≤ 0 ↔ H(x,0) ≤ 0`. `sublevelHomeomorph` restricts this genuine ambient endpoint homeomorphism to the literal zero sublevels. Forward/inverse point formulas retain the original flow from (x,0) and (x,1). Separate original-end preservation is available in both directions.

## Reused mathematics and provenance

The proofs abstract the actual native arguments already present in the historical frozen resume-009 files `ComparisonSuspensionFlow`, `ScalarSuspensionTraces`, `SuspensionTimeTracking`, `SuspensionEndpointHomeomorph`, and `OriginalUpperTransport`. All obsolete single-chart/single-critical-point/deep assumptions and conclusions are omitted here; the generic portions are instantiated at the new arbitrary-H suspension contract. The pure scalar `scalar_sublevel_iff_of_band_derivative` is reused directly by import from `ScalarBandSign`.

The input S was actually constructed and its complete solution family proved in upstream commit `39473dcb0a9caabcc416fa978dd98cb584fa2866`. These upstream mathematical sources are not edited. This package is authored by Codex subagent `/root/native_spatial_field_peer`, following the earlier independent field review, and is **new proof work**, not merely another review.

## Exact scope

The output transports the two literal H endpoint zero sublevels on the same native capped W. It is not yet an assembly of local Morse adjunctions into the entire original upper sublevel, and proves no 2/3 cancellation, Casson standardness, DET, proper h-cobordism product, smoothing, or Poincaré theorem. It assumes S as a genuine proved suspension object, and does not independently reconstruct the original F/H/A producer. A subsequent actual-F consumer can supply S through the already-proved field/suspension chain.

## Actual verification

All five final mathematical sources and the audit compiled with official Lean 4.35.0, exit 0 and zero warnings. The all-owned gate checks **63 declarations**, including private/generated declarations, and rejects owned axioms, unsafe/partial/implementedBy or nonstandard transitive axioms. Only propext, Classical.choice and Quot.sound occur. Exact terminal types and the three principal `#print axioms` are in the audit log. Failed developmental attempts remain preserved, and are not counted as accepted builds. See `VERIFICATION.json`.
