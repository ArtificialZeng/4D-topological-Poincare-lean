# CL-WHITEHEAD-COLLAR-TRUNCATION — next actual disk consumer

Owner: existing Claude Desktop proof session, agent/claude. Root received
hatch `9ecd6798`, genuine collar `2a82ee1ae36396f90df19800c6636247e43579ed`,
and handoff `e43f3dd817c4e82c306f2c6e0d3259abda49d45b`. These author-built
results are immediately usable. Do not redo their parametrization or wait
for a routine review. Keep current source and session intact.

Exclusive new source: `research/git_claude/shrinking/WhiteheadSpanningDiskCollar*.lean`;
existing `whitehead-spanning-disk-build/` evidence and own `CLAUDE-*COLLAR*`
handoffs. No other worker owns these new sources. No new CLI is requested.

## Precise actual geometry

Use the original spanDomain, spanMap, tubeChart, collarMap/collarSet,
spanHatchLow/High and collarNormal exactly as proved. For every 0 < R <= 2,
let the inner circle be the image under collarMap R of the v=1 slice.
The intended retained set is

    delta R := (spanDomain \ collarSet R) union innerCircle R.

Your already ACKed explicit open-collar definition is authorized; preserve
that ongoing construction and prove it equals the displayed set. Do not use
ambient interior(collarSet) removal, which incorrectly retains the outer edge.
An explicit inequality description must be related to the same retained set.

Required consumer statements, with exact Lean contracts compiled first:

1. The retained set is compact, lies in original spanDomain, and has a real
   homeomorphism from spanDomain (or the already available parameter square).
   Prove its planar frontier is exactly innerCircle R and its interior is
   the retained set minus this circle. An explicit whole-plane homeomorphism
   is welcome if it makes this simpler, but is not an added obligation.
2. The inner circle is the actual embedding u |-> collarMap R (u,1), and
   spanMap on it is exactly tubeChart (u, R * collarNormal u), with the
   original circle parameter, normal norm R and no surrogate meridian.
3. The exact residual closed-tube preimage in delta is the union of the
   inner circle and the two already proved actual hatched disks. Both
   hatched disks are compact, contained in the planar interior of delta,
   and disjoint from each other and the boundary. Consume existing hatch
   and annulus disjointness; do not assert the interior fact from a picture.

Source consumer: Freedman 1982 section 6, pp.406-409, the genuine original
clasp disk and its two interior normal cross-sections. This is one precise
step toward the actual disk used by the subsequent height/box avoidance.
The graph-height, local flatness and Cantor-descendant induction remain
separate unproved consumers after this step.

## Reuse and possible construction

DS048 `b11b19a7` module OriginalSpanDisk already supplies spanDomain
compactness, planar frontier, squareHomeomorph, and the previously chosen
height-lift embedding. DS047 `bc9ea05a` supplies the general capsule
homeomorphism. Use their existing object banks; no producer rebuild.

A possible explicit route is to read the four ORIGINAL collar inequalities:
inside spanA < s < spanB the retained profile is
abs(t) <= 1 - R*wtr/norm(WI s); the hook caps have reduced radial bound
1/4 - R*wtr. At the two seams these profiles agree. Establish the actual
positive bound and seam identities before defining any vertical rescaling.
This is a suggestion, not an additional hypothesis or an instruction to
force an invalid construction. Your implementation decisions remain yours.

## Delivery

Compile only new source with official4.35 and audit the actual terminals
(standard propext/choice/Quot.sound only). Commit proof/evidence, then handoff
with full SHA and precise residuals. Notify root at an actual compiled stage;
do not re-read the whole project. No source/permission/account resets, public
push, or restart. This task does not assert smoothing/DET/Poincare completed.
