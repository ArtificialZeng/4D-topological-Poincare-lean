# Original C3 track: moving-source formula and radial derivative

Status: AUTHOR_VERIFIED, frozen target e670652ac. Six final official Lean4.35 receipts pass with zero warnings.
All54 owned declarations (private0/generated27), transitive closure38547, std3/safety/raw-consumer gate PASS.
Independent semantic acceptance of THIS continuation is pending. Original full theorem OPEN.

## What is proved

`Poincare4D.ActualThirdCoreTrack.thirdCoreRadialTarget_holds` proves the frozen conjunction, with no successful
formula, incidence, rank or transversality input:

1. For every original LevelTree T, depth-two child w, actual SDR time t in I and 1/8<r<1/4, the literal original
   `thirdCoreTrack T w t (radialSource ... r)` equals an original parent local-plumbing point. Its original
   `closedRealization` has EXACT coordinates
   `(((1-t)/8) • alpha, ((1+t)*r-t/4) • beta)`, with alpha,beta the original signed `crossingAngles`.
2. The derivative of that radial polynomial is bijective at every (t,r) with -1<t, in particular the true crossing.

This is not just the rank of an invented radial disk. `original_coreCircle_radial` identifies the entire moving
parameter interval in the original periodic generator; `original_attach_radial` identifies the original attachment
map at normalZero; `actual_radial_track` computes the original clipped-radial SDR; `thirdCoreTrack_radial_formula`
transports it through the actual finite-block inclusion and infinite tower quotient.

`radialSource_at_crossing` proves that r=7/36 is the SAME `crossingSource` used in incidence proof724f370fc.
`trackRadii_at_crossing` proves radii(7/64,3/16) at time1/8. `trackRadii_derivative_at_crossing` proves the derivative
sends (dt,dr) to (-dt/8,-dt/18+9*dr/8). Its bijectivity is proved, not assumed.

Literature connection: Freedman1982 printed pp.385,388, original connecting cylinders and extended C3 in Lemma4.2.
This verifies the explicit local computation in our existing original model; it does not independently discharge
the whole mathematical Lemma4.2.

## Remaining native transport, with a concrete coordinate caution

Still unproved here: native `MDifferentiableAt`/`NativeSheetTransverse` on the whole compact original extended-core
source, the oriented unit intersection coefficient, the other ramified core pieces, perturbation/finiteness and
framed embedded Whitney disks. No rank computation alone is counted as those assertions.

The marked chart uses ADDITIVE radial offsets, not division by physical radii. Existing
`ThreeStageSmoothAtlas.annulusMark` has radial coordinates `(norm p1-1,norm p2-1)`; `innerOpenPoint` adds innerCentre.
Thus to represent this actual track in ieMarkedChart near the hit, the candidate source coordinates are
`((1+R1-7/64) • alpha, (1+R2-3/16) • beta)` where `(R1,R2)=trackRadii(t,r)`.
Do not use R1/(7/64), R2/(3/16). That would change the original chart marking.
The next proof must show local annulus membership and literal quotient equality using
`incoming_marked_chart_apply`, then transport the derivative via the same native chart and original source chart.

Claude-Q's independent parallel successor CL-ACTUAL-TRUNCATED-C3-INCIDENCE (integration69edef73b, actual ACK7b620ac9e)
constructs the compact disk-plus-track map in the same ieSet and its original single torus incidence. It does not
duplicate this derivative work. Its target remains unproved until its own author handoff.

Claude review39d951e87/handoff0a0d90fbe accepts earlier opposing ledger cbcec10a7 and native transport509f08e1e
with scope; it does not automatically accept this new radial continuation, cap-loop4cd24e9cf or track724f370fc.

Infinite Casson standardness/design/shrinking, full DET, unconditional actual handle cancellation/product and
smoothing remain OPEN. No new global completion percentage is inferred from these modules.
