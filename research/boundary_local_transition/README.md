# Actual full transverse port-to-local boundary transition

`formal435/Poincare4D/BoundaryLocalTransition.lean` constructs the actual coordinate transition on the entire strict local side of either port flowbox. It changes no earlier proof source or aggregate.

The source `LowSource b` is the actual open subset of `BoundaryPortFlowbox.CoordinateSource b` on which the canonical Cartesian base value `z=baseMap b p.base` has norm strictly less than `portRadius`. The existing source annulus also proves its norm strictly greater than `normalRadius`, and hence positive. No restriction to the central curve is made, and both transverse parameters are retained.

`phaseTwist negative` is an actual unit-phase-circle homeomorphism induced by the original real continuous linear equivalence `KinkyPlumbing.planeTwist`: complex conjugation in the negative case, identity in the positive case. Its continuous inverse and involution identity are proved. The construction uses no assumed phase identification.

Write `r=normalRadius`, `rho=norm z`, `alpha=z/rho` for the actual normalized base phase, and `beta=phaseWindow (pi/2) p.normalAngle`. The transition into the actual `LocalPlumbingBoundary.Source r R` is explicitly

```text
left:   (sigma=rho-r, alpha, beta),
right:  (sigma=r-rho, twist(beta), twist(alpha)).
```

The annulus and strict low-side bounds prove the required open sigma interval. The actual norm reciprocal and scalar multiplication prove continuity of the base phase, and the existing angle window proves continuity of the normal phase. Together with the actual phase twist, these prove `continuous_transition`.

`transition_radii` identifies the two radii of the actual lateral homeomorphism: `(rho,r)` on the left and `(r,rho)` on the right. Multiplying the normalized base phase by `rho` reconstructs `z`. Real linearity of the signed phase twists then proves `transition_physical`: the entire actual lateral physical point is `(z,r beta)` on the left and the original `signedSwap negative (z,r beta)` on the right. Thus the negative-case conjugations and coordinate exchange are both retained, not merely their norm effects.

The inverse of the proved closed-plumbing realization compares this physical point with the actual low tube of the existing port map. The resulting theorem

```lean
boundaryChart_transition negative b p :
  LocalPlumbingBoundary.boundaryChart negative (transition negative b p) =
    BoundaryPortFlowbox.flowboxMap negative b p.val
```

holds for **every** actual low-source point, including all of its transverse coordinates. It is an actual equality in the existing whole-boundary subspace.

The two actual boundary chart open embeddings and this proved composition identity show that `transition` itself is an actual open embedding. `range_transition` proves its precise geometric image: it is the local-chart preimage of the actual port-map image of the strict low source. `transitionHomeomorph` is the resulting actual homeomorphism to this proved image. No inverse, range, transition, or bundle-triviality conclusion is assumed as an input.

The explicit inverse readings are also proved. `canonicalBase` multiplies the appropriate unit phase by `r+sigma` on the left or `r-sigma` on the right, undoing the actual twist on the right. `canonicalNormal` similarly reads the actual normal phase, using the involution of the twist. `canonicalBase_transition` and `canonicalNormal_transition` prove exact recovery of `z` and `beta`. `inverseCoordinates` then applies the actual Cartesian base homeomorphism's inverse and the centered argument of the proved normal-angle window. `inverseCoordinates_transition` recovers the original two real base coordinates and original real angular input. `transitionHomeomorph_symm_coordinates` identifies these explicit readings with the actual range-homeomorphism inverse.

The argument formula is only used to describe the inverse on the **actual transition range**, where its window condition is proved by the original source. The module makes no global continuity claim for principal argument, no extension to the port equality face `rho=R`, and no statement about periodic disk-coordinate closing, transverse return maps, normal frames, solid-torus recognition, or zero framing.

Lean 4.35.0-rc3 built the final frozen module with 3429 jobs, no warnings and no errors. All 32 public declarations were queried for axioms and use only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or additional axiom occurs. Source SHA256: `d100f096e01296cff861f65864b73ea3d17b3c71d7d5a7919d1377dada042c03`.

`build.json`, `build.log`, `AxiomAudit.lean`, `axioms.json`, and `axioms.log` record exact commands, all queried declarations, and unchanged before/after hashes of this source and the five relevant frozen geometric dependencies. The proof source is frozen; independent peer semantic/kernel review is being recorded separately.
