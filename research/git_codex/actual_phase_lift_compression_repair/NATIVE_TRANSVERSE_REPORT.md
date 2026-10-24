# Actual native normal-disk transversality on the SAME corrected sphere

Task CX-ACTUAL-PHASE-LIFT-COMPRESSION-REPAIR; owner Codex desktop.
Target freeze fba2900dc, before proof. Source consumer: Freedman1982 Lemma4.2,
printed p388, retained transverse intersection after torus compression.

## Exact mathematical content

`Poincare4D.ActualPhaseLiftCompression.twoLiftNormalTransverseTarget_holds`
produces ONE native smooth immersed corrected compression sphere from the
original tree, incoming marked chart, generator, profiles and requested collar
bound. It retains the same signed nonempty closed deep caps. For every original
unit u it gives the SAME selected non-cap p, the literal original radial disk
`N(s,t)=chart((1+s)u,-(1+t)beta)`, and:

1. `S(p)=N(0,0)`.
2. The sum of the actual manifold derivatives of S and N, transported only by
   this equality of ambient points, is a continuous linear equivalence from
   the product of their two tangent planes to the ambient four-dimensional
   tangent space.
3. Every non-cap incidence with N in the original normal window occurs exactly
   at that p and s=t=0, with the converse as well.

NativeNormalTransverse explicitly includes the same-point equality and the
actual mfderiv formula. It does not obtain transversality from uniqueness.
No successful transverse-input premise is assumed in the original-data target.

## Proof mechanism

In the original chart use the radius-squared readout R=(|z1|²,|z2|²).
On a genuine neighborhood of p in the central cylinder, R after S is constant
(1,1); on a genuine neighborhood of 0 in N, R after N equals
((1+s)²,(1+t)²). Consequently DR DS=0 and DR DN=2 id.
Already-proved native sphere immersion makes DS injective. Applying DR to an
equality of the paired derivatives identifies the normal component, then
injectivity of DS identifies the sphere component. Equal dimensions give the
continuous linear equivalence. The complete original-data theorem uses ONE
producer and ONE central-point witness throughout.

## Validation and limits

See NATIVE_TRANSVERSE_VERIFICATION.json for exact final official Lean4.35
receipts and all-owned transitive standard-three-axiom/safety/raw gate.
Prior compiled suppliers are reused, not rebuilt or counted as new mathematics.
Independent semantic acceptance of this new continuation is pending; review
82d23e23b covers earlier native/image construction only.

Still OPEN: oriented coefficient with the required original orientations;
straightening/identification of the ACTUAL opposing surface, rather than
assuming it is this literal radial disk; relative perturbation and finite,
group-labelled intersections; Whitney-loop nullity and prescribed framing;
embedded Whitney disks/DET, infinite Casson standardness/shrinking, actual
handle cancellation/product and smoothing. Neither a full algebraic/geometric
dual nor the original Poincare theorem is claimed. No global percentage increase
is inferred from this local milestone.
