# Actual reflected-cap loop nullity and the same opposing sphere

## Scope

The original-data frozen target `twoLiftWhitneyLoopTarget` (445fa7f57) is proved by
`Poincare4D.ActualPhaseLiftCompression.twoLiftWhitneyLoopTarget_holds`.
The same-witness strengthening `twoLiftOpposingWhitneyTarget` (a87fedb13) is proved
by `twoLiftOpposingWhitneyTarget_holds`. The latter keeps the original compact
opposing map, entire non-cap incidence equivalence, original distinguished point,
true native transversality and signed cap data, and additionally proves
`CapPairPathsNull` for THAT SAME sphere.

This is AUTHOR verification; independent semantic acceptance is still pending.
The full Freedman/Poincare theorem remains OPEN.

## Exact mathematical content

For every lower closed deep-cap point q, and every path gamma on the literal
source sphere from q to capReflect q, the actual image path is a null loop in
the SAME `ieSet T v`. Its endpoint cast comes from a proved equality of actual
image points. There is no supplied loop-nullity, successful Whitney disk or
replacement ambient space in the original-data target.

1. `lowerHalfPath` is the normalized straight segment from q to the actual
   equator point (1,0,0). The negative third coordinate proves non-vanishing,
   including the south pole. It stays in the lower hemisphere.
2. The lower real-angle lift starts at (delta,z); the reflected upper lift
   starts at (-delta,z). They end at (theta(0),1) and (theta(0)-2pi,1).
3. The initial real-angle bridge maps constantly to the original cap filling
   d(z), including the CLOSED deep-cap boundary.
4. The equatorial bridge is pointwise the original torus longitude with
   winding -1. `ieWLoop_null` (and the unchanged coordinate loop API) proves
   nullity in the same ambient space. We do not infer this from opposite signs.
5. Simple connectivity of R x C compares the two lifted paths with their
   endpoint bridges. This proves the explicit lower-plus-reflected-upper
   image loop null.
6. The existing source two-sphere simple connectivity transfers the result to
   EVERY source path q -> capReflect q. This is applied to paths in the source,
   not used to infer that the immersed image is simply connected.
7. The original native producer is invoked ONCE. For the opposing-map
   strengthening it is invoked AFTER the opposing map and the collar is
   chosen by the existing avoidance proof. The same d/epsilon/profiles/sphere
   simultaneously carry all output properties. Existential spheres from two
   separately proved targets are never identified.

## Source provenance and actual reuse

New files: TwoLiftPathBridge, TwoLiftHalfPath, TwoLiftAngularBridge,
TwoLiftHalfParameters, TwoLiftWhitneyLoopCore, TwoLiftWhitneyLoopMain,
TwoLiftOpposingWhitneyTarget, TwoLiftOpposingWhitneyMain, AuditTwoLiftWhitneyLoop.
TwoLiftWhitneyLoopTarget was frozen separately in445fa7f57.

The stronger opposing producer repeats only the established assembly of
TwoLiftOpposingTransverseMain and adds actual_cap_pair_paths_null using retained
profile facts. The transversality, avoidance, signed-frame and central-incidence
helper proofs are imported unchanged, not counted as new geometry. The old
accepted producer source has not been edited while under independent review.

Original source alignment: Freedman1982 printed p388, Lemma4.2 (local source text
lines1313-1321): the compression and paired-intersection/loop argument. This is
one explicit portion of that lemma, not the complete lemma or its finite
geometric dual construction. The already-proved original torus meridian and
longitude nullity come from IncomingMarkedCut.

## Honest remaining gaps

- The caps still coincide as maps. General position, finite transverse residual
  intersections and perturbation of this null-loop description have not been
  proved by this result.
- No immersed or embedded Whitney disk, prescribed normal framing or Whitney
  move is constructed here.
- Original C3 single-hit/native-transverse inputs and oriented unit coefficient
  still require actual instantiation. The strengthened opposing target keeps
  those original inputs explicit, rather than treating them as proved.
- This does not prove the desired general algebraic-dual class or Casson
  standardness, DET, unconditional actual handle cancellation/product, or
  smoothing.

## Verification

See WHITNEY_LOOP_VERIFICATION.json for the exact successful official Lean4.35
receipts, current source/object/log checks and combined raw/std3/safety gate.
Failed probes and intermediate compilations remain preserved locally and are
not passed off as acceptance evidence. No broad rebuild or new provider was used.
