# CX-RESUME-POSITIVE-TIME-CYLINDER-COVER

Author: Codex proof engineer, agent/codex-3. Scope: actual_positive_time_cylinder_cover.

## Result

`Poincare4D.ActualPositiveTimeCylinderCover.positiveTimeCylinderCoverTarget_holds`
proves the exact frozen `positiveTimeCylinderCoverTarget`; import `PositiveCylinderMain`.
The literal `positiveTimeCylinderCover_raw` has the byte-identical quantifier/conclusion body.
For every original T, w and epsilon > 0, it supplies finitely many global native C-infinity
maps from the complex plane and compact plane subsets covering every literal original
truncC3Map circle-cylinder value for epsilon <= t <= t1 = 1/4. Both signs and all circle
points are covered, including the two angular junction values. There is no extra
readout, successful cover, smoothness, geometric genericity or NoTerminalVertices input.
The epsilon <= t1 case has an explicit nonempty-time witness; empty intervals need no
extra assumptions.

## Actual geometry

1. Claude's full local arc formula (9ca5a5378, frozen c76b75aec) is used on the closed
   interval [0,1/2], not the old restricted radialSource window. Three closed phase
   pieces handle left/middle/right. For the positive sign the middle piece degenerates
   to longitudinal coordinate zero; this causes no gap or exceptional assumption.
2. Each phase has an explicit globally smooth physical formula. The chosen original
   left/right parent port has normal norm (1-t)/8, strictly below 1/8 for t>0. Actual
   diskPoint bounds and diskChart_diskPoint give the original quotient value. Original
   track_mem proves off-spine membership. No replacement of the source or track occurs.
3. The original outsideArcFormula_holds covers the entire CLOSED [1/2,1]. Its actual
   outside SDR coordinate is smooth for all complex parameters. Strict outer and normal
   bounds give an original block chart, allowing a port disk chart if the base lies on
   a port boundary. This is how both outside endpoints are included; no open angular
   interval is mistaken for a full closed arc.
4. Claude's proven chart clamp/compact cover (235b98763) is reused. The new finite_of_charts
   lemma allows chart selection to vary on a compact set; its pieces remain global smooth
   maps and read the SAME original values on that set. The three phase rectangles and
   outside rectangle are compact, including t=t1. A finite disjoint index union combines
   their covers. AddCircle.equivIco selects an original circle representative.

## Verification and provenance

Official Lean 4.35.0, source-bound receipts in build/; accepted attempts and hashes are
listed in VALIDATION.json. The target was compiled and committed before proof (6bd74797a).
Author all-owned/private/generated std3 and transitive safety audit is AuditPositiveCylinder.
All final accepted logs have zero warnings. Failed elaboration attempts remain preserved
and are not accepted proof receipts. Source equality checks are in SOURCE_INVARIANTS.json.
Supplier code was read and imported, not edited or rebuilt. Objects remain local ignored
build outputs; sources, environment, immutable receipt snapshots and official logs are tracked.

## Scope and remaining work

This task is closed as an author-compiled candidate. It is an image-cover result: it does
NOT assert that the original cornered cylinder map is itself globally smooth, immersed
or embedded. It excludes t=0 explicitly. The root consumer must combine it with genuine
time-zero collar and whole-child covers to obtain the full original C3 image cover.
Prescribed Whitney framing, embedded Whitney disks/DET, Casson standardness, actual handle
cancellation, smoothing and the full topological Poincare theorem are not proved here.
Independent mathematical milestone acceptance belongs to the root integration workflow.
