# Bounded independent assembly review of actual junction geometry

Reviewer: root Codex, not author of the reviewed Codex2 geometry. Proof snapshot01c10ea2d, exact inverse-target freeze957e7cdf6. Decision **PASS_WITH_EXPLICIT_LOCAL_INVERSE_INPUT**. This does not independently certify all inherited native atlas definitions, nor does it discharge the actual original inverse leaf.

Inspected actual sources: JunctionBlowupIFT, JunctionSmoothGraph, JunctionAngularSectors, JunctionLocalPlane, JunctionPolarReadout, JunctionGeometricCover, JunctionLocalInverseTarget, JunctionTrackAssembly. Existing author Stage2 gate is the compilation evidence (91 owned, 31 generated, std3 and safe transitive closure); no unchanged full rebuild or library census was run.

- The transverse derivative at the entire radius-zero angular axis is diag(jSide/2,1), with actual inverse diag(2*jSide,1). The common slice identity is used for both signs and all angular weights. This is a proved derivative, not an IFT-success hypothesis.
- The graph used for covering is smooth on one OPEN set. JunctionSmoothGraph proves this using the open invertible-derivative neighborhood and injective IFT inverse. It does not incorrectly infer common-neighborhood infinite smoothness from only a pointwise infinite derivative predicate.
- Local/middle/outside angular sectors cover the CLOSED [0,pi], including both axes; at radius zero both collar formulas agree on the actual slice. The middle formula only divides by sin on (0,pi).
- The native plane is an actual chart map of the graph composed with a smooth clamp whose entire range lies in the known chart source. It agrees on the compact closed ball. Neither native global smoothness nor image coverage is assumed.
- polarReadout uses arg only pointwise: no arg continuity at zero is used. Reconstruction is exact even at radius zero; the distance-to-angular-axis estimate is uniform.
- Compactness of the entire angular axis produces a finite subcover, then a positive thickening of that SAME axis. The output epsilon=d/3 works for every original inverse q satisfying the explicit three geometric conditions. No angle-dependent epsilon is chosen after q.
- Final two-sided assembly takes delta=min(delta_local,delta_outside); Fin(n+m) retains both covers. The nonnegative local-side test includes the equality seam; the strict opposite case is passed to the actual outside-half producer. The original t<=delta and absolute angular-neighborhood inequalities and closed endpoints remain unchanged.

The only unproved input of the final assembly is literally `junctionLocalInverseTarget`. Its q is the inverse of the actual original truncC3Map value in the original native junction chart; source membership, exact original equality, q.im<=0, fixed phase and arbitrary epsilon-control are OUTPUTS. There is no surrogate map, successful inverse hypothesis or reduction to an endpoint-only statement. Claude-Q is the separate author of this remaining input.

This review checks the stated finite image-cover assembly. It does not claim the original parameterization is a global immersion, that a smooth cover piece is the unique entire opposing image germ, or that Whitney/DET/Casson/Poincare is proved.
