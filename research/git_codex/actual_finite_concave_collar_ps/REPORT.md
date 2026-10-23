# Actual finite concave collar regularity

Task CX-ACTUAL-FINITE-CONCAVE-COLLAR-PS; author Codex root, agent/codex-desk.
Frozen Target/Raw86861131a unchanged. Exact theorem:
`Poincare4D.ActualFiniteConcaveCollarPS.finiteConcaveCollarTarget_holds`.
Status AUTHOR_VERIFIED, not independently accepted whole-chain theorem.

## Proved, on the original objects
For every finite original sign family, actual kink, phase center and original parameters, the SAME
LocalPlumbingInwardCollar.localCollar composes to an OPEN embedding into FiniteKinkPlumbing.Space.
The domain keeps every original time0≤t<1, every -r<s<r, and both full phase windows. Original
closedRealization is literally ((1-t)r+(1+t)max(s,0)) exp(iθ),
((1-t)r+(1+t)max(-s,0)) exp(iφ), with r=normalRadius, not a modified model.
The image lies in physical boundary iff t=0. The exact original localHomotopy from its original
initialSource agrees pointwise. Every original concave torus point (both norms=r) is covered as a
chart center. The two closed sign pieces cover the source, and each actual physical branch extends
to a globally smooth map R4→C2 with injective derivative at EVERY original point, including the
crease s=0 and boundary t=0. No successful chart, rank, collar or homotopy premise is assumed.

## Proof construction
1. Rearrange the original parameter subtype by a genuine homeomorphism; interval inclusion and
existing phaseWindow give an open embedding into the canonical collar source.
2. The canonical collar is open; its actual radii are strictly below portRadius exactly because
-r<s<r. Thus it misses original attaching ports. The actual adjunction off-trace embedding gives
openness in the SAME finite quotient, not just in an abstract local copy.
3. Boundary iff uses the canonical minimum-radius formula min=(1-t)r. Phase-center coverage uses
existing radiusWindow centers and injectivity of original closedRealization.
4. On each side the radial coordinate map has local inverse t=1-low/r and s=(a-b)/(1+t).
Its denominator is nonzero at the original source (t≥0). The inverse is only claimed differentiable
there, not globally; eventual equality to identity proves derivative injectivity. Compose with the
existing polar derivative recovery from12e327baf, using positivity of BOTH original radii.

## Validation
Official Lean4.35.0: eight final modules, exit0, zero warnings. Exact expanded Raw consumer, all73
owned declarations (private0/generated26), transitive closure31583, standard3-only axioms and safety
checks pass. Final source bytes, archived bytes and objects match the receipts in VERIFICATION.json.
Failed development attempts remain archived. Canonical dependencies reused, no full-library rebuild.
Target/Raw were frozen before any proof body and are byte-identical to86861131a.

## Scope and remaining work
This supplies the concave-corner component of original finite/Stage PS compatibility B1/B2 and
keeps the actual MC homotopy (Freedman1982 p379; general-position consumer p389). Claude concurrently
owns actual CLOSED-port coordinate compatibility in a disjoint scope. It is NOT yet a complete
Stage PS atlas, a general-position construction, a prescribed Kirby/Whitney framing, Casson moves,
controlled six-stage/infinite Casson/shrinking, embedded Whitney disks/DET, unconditional actual
2/3 cancellation or the SAME-W proper product. Original topological Poincare remains OPEN.
