# Native bottom/top/modification milestone: independent final-assembly semantic review

**PASS for the unchanged frozen LEAD005 raw contract.** No concrete mathematical
assembly defect was found in the current final source. This is a scoped review
of final wiring, suppliers, quantifiers and mathematical meaning. It is not a
claim that the full original Poincare theorem or all downstream relative handle
requirements have been formalized.

Final source SHA-256: `00530d5faae9368a240a2bb2bc3dfdaa3eeb1b962cb0d127d9a909bbadc247a5`.
Frozen target SHA-256: `f991c03e5975f9d13625c61dd2afeaa7b0d7811f8ae742f5c1326b99473c0c71`.
The target is byte-identical to the passing LEAD005 freeze snapshot
`native_cancel_modification/build/NativeCancelModificationTarget-002.source.lean.txt`;
its baseline commit reference is `a18321ca73dbcbaf1e8a16b0c3d43785a73907a9`.
No Git command or compilation was run by this reviewer. Every source inspected
is pinned by full path and SHA-256 in REVIEW.json.

## Evidence and compilation boundary

Author Main004, `native_bottom_assembly/build/NativeBottomFinal-004.json`, is actual
exit0. Current bytes match that successful receipt, its log has zero warnings,
and its three `#print axioms` outputs contain only propext, Classical.choice and
Quot.sound, with no sorryAx. The earlier Main002 missing-import and Main003
implicit-forall elaboration failures remain failed evidence, not accepted proof.
The actual fixes import an existing module and eta-expand p/q; no raw contract
change was made. This review does not replace the parent's separate ALL-owned
private/generated safety/axiom gate, and does not report a new clean rebuild.

## Exact accepted local conclusion

In `native_bottom_assembly/source/NativeBottomFinal.lean`:

- `NativeBottomFinal.nativeReachBottomTarget_holds` provides a first nonnegative
  lower hit, exact height a, with all earlier heights strictly above a.
- `NativeBottomFinal.nativeReachTopTarget_holds` provides the corresponding
  backward upper hit, including its strictly positive-time variant below b.
- `NativeBottomFinal.nativeCancelModificationTarget_holds` yields an actual
  function g′ on the SAME original `CappedCylinder (U:Set P)`, ModifiedWithin
  g a b g′, the ordinary fiveModel MorseStrip, and no critical point with new
  height in Ioo a b.

No new named high-tube/hit/antitone/bottom/return/exit/collar/smooth-flow premise
occurs in these final theorem signatures. Original raw D, F, hg, hp/hq, epsilon,
chart/gap bounds, C, K, G and supplied Phi/ODE remain exactly as frozen.

## The noncircular dependency order

The actual final proof and selected proof bodies give this order:

1. Actual DS203 recovery supplies closed-middle-high ⊆ literal q-positive region.
2. LEAD006 gives the true crossing hit and segment Lyapunov antitonicity from
   that pointwise input. Its finite-exit proof uses a compact invariant-level
   minimum and actual field rates; it does not invoke PB/crossing-bottom.
3. `NativeBottomAxialMiddle.nativeAxialMiddleBottom_of_crossing` handles the
   SPECIAL axial/middle/lo₂ start. It uses crossing hit+antitone, excludes the
   inner p-sphere face by the axial-defect bound and positive radial derivative,
   and uses real q-nonpositive descent for the remaining face. Neither generic
   PB-bottom nor generic crossing-bottom is an input here.
4. `PBallEndpoint.nativePClosedBallAxialMiddle_holds` supplies a genuine original
   axial/middle endpoint for every PB point. It composes the two existing
   original-flow entry producers and preserves their radius and endpoint.
5. `NativeReachBottomAssembly.pClosedBallBottom_of_axial_entry` composes 3+4.
6. Generic crossing-bottom NOW uses its real first face and PB-bottom from 5,
   or the independently proved q-positive/nonpositive descent.
7. Q-bottom uses actual q first face, signed bottom, the small-product real
   middle lemma, and large-product return. The large-return theorem depends
   only on carrier first hit and carrier cover, which are independent of
   PB-bottom/generic crossing-bottom/Q-bottom. No return-to-Q descent cycle occurs.
8. Actual carrier cover plus PB/crossing/Q descent gives carrier descent.
9. Independent carrier-or-bottom first hit plus carrier descent gives the exact
   original lower-hit result. Continuity supplies equality a at first hit.
10. Upper reach follows via compact alpha-limit invariance and strict forward
    lower crossing. The native modification Core then supplies all generic
    SourceData/Transit fields internally and invokes actual interpolation calculus.

The feared `PB-bottom -> crossing-bottom -> PB-bottom` cycle is absent because
step3 is a SPECIAL start/face-exclusion argument, not an application of step6.
The LEAD006 `leaves_all` and named exceptional-set escapes are corollaries of
its independent compact finite exit; their names do not create a bottom cycle.

## Radius consistency

The PB endpoint first selects ONE rho with the original pure controls, and
retains that same rho through initial angular entry and annular-to-middle entry.
The axial-bottom producer quantifies over ANY rho with those controls, so step5
uses precisely the endpoint's rho.

Generic crossing-bottom also quantifies over ANY controlled rho. Its inner
sphere radius is below rhoB and hence lies in the original PB; subsequent PB
bottom need not use that same numerical rho because it has no radius-dependent
output. Q assembly and carrier assembly may internally select their own valid
rho and use it consistently in each crossing call. No unsupported global equality
of independently chosen radii is asserted or needed.

## Same W, g, field and supplied Phi

All interfaces use the original capped W and fiveModel. `parameters C K ...`
is the existing canonical field abbreviation; no replacement manifold or model
success object is constructed. Each dynamical call receives the SAME Phi and
`forall z, IsMIntegralCurve (fun t => Phi t z) k.field`. Time additions are
ordinary Phi.map_add compositions.

Support first-hit uses the OLD relative gradient F only before reaching the
actual perturbation carrier. An explicit uniqueness/agreement-on-Icc theorem
identifies that segment with the given Phi, including the endpoint; it is not
a global identification of old/new fields. Smoothness of the GIVEN flow is
obtained by uniqueness against the existing canonical complete smooth flow.
`SourceData` and `Transit` are internal records in the native modification Core,
with compactness, collars, regular endpoints and smooth-time maps actually filled.
There is no residual SourceData/Transit or desired trajectory supplied by caller.

An actual canonical-field Flow also exists from the existing
`NativeCancelFlowLaws.exists_canonical_field_flow`, so the arbitrary-given-flow
form is not merely relying on a vacuous absence of all such flows.

## Important retained raw assumption: original NativeGood

“Unconditional” here means unconditional PROOF OF THE FROZEN RAW PROP, not
removal of that Prop's original hypotheses. NativeGood G explicitly contains
its reference `harm` field: a restricted OLD-flow other-arm escape/avoidance
condition with an internally selected arm radius/time. This field was ALREADY
in the frozen raw input, and the corresponding reference CancelGood.lean76–96
contains the same condition. It is not a new hidden successful-whole-bottom
certificate introduced by this assembly. The existing actual
`GoodCancelConsts.nativeGoodCancelConstsTarget_holds` producer was also inspected;
it fills harm from OtherArmSupportEscape and final-width shrinking on the same
C/K data. That separate producer still starts from its explicit original
nativeGoodPairAt hypothesis. The present final theorem does not itself choose
C/K/G or discharge every original pair-selection hypothesis.

Thus an unqualified claim “no geometric or trajectory assumptions of any kind
remain” would be inaccurate. The precise valid claim is “no added named leaf
hypotheses remain beyond the unchanged original raw contract.”

## Comparison with the reference and downstream limits

Reference CancelFlowExit1003–1203 has the same q-negative/special axial/PB/
generic crossing/Q/carrier/first-bottom logic. The local native special axial
argument preserves its sphere contradiction; it does not replace it by a
circular application of generic crossing-bottom. Reference CancelFunction226–744
constructs hitting times, the same collar interpolation, smoothness and
noncriticality, and ends at731 with exactly ModifiedWithin + MorseStrip + no
critical point in the open new height strip. NativeCancelTimeCalculus and its
native Core preserve those definitions and conclusion on capped W without
assuming Boundaryless.

ModifiedWithin.eqOn only asserts equality OFF the original open HEIGHT strip;
ModifiedWithin.mapsTo keeps that strip in itself. It does NOT assert g′=g on
physical bottom/top points whose g-value is INSIDE that strip. Physical-end
invariance of Phi does not supply that missing equality. This review accepts
NO proper global/relative handle removal, locally finite iteration, 2/3 geometric
cancellation, Whitney/DET, proper product structure, or original Poincare theorem.
Those consumers retain their own exact relative requirements.

## Independence and scope

The reviewer authored the separate small-product/cover/Q-assembly adapters.
Their declared proven types are checked as dependencies in this review; their
proof bodies are not being independently self-accepted here. The reviewed
new object is the parent's final master assembly, its radius/flow wiring,
noncircularity and exact frozen output meaning. Full transitive body auditing
and human expert confirmation of the original problem are not claimed.

No mathematical source was edited, no build or Git command was run, no agent
was started, and only this review REPORT.md and REVIEW.json were written.
