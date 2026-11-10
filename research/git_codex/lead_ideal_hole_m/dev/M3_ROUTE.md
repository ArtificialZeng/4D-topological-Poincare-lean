# M3 route in progress — design, not a theorem

Official/probed ingredients: standard round-disk complement cone coordinates;
open tube lift; profiles; profile/angle-lift agreement; planar collar kappa.
The latest official receipts, not this note, determine evidence status.

The direct route avoids an ambient disk homeomorphism whose boundary would need
an Alexander extension. Use the planar collar and the disk itself:

- kappa : Angle × (-3,3) -> R^2 is an open embedding, kappa(u,2) is the disk edge.
- Prove kappa(u,r) outside truncDisk 2 iff r<2, inside iff r>=2. Use the exact
  frontier, connectedness of the two collar halves and one explicit sample in
  each half. This avoids new cap estimates at R>2.
- On the disk anchor the planar point itself; outside use kappa(u,2), outward
  coordinate a=2-r. Over the interior take straight strip-normal rays.
- Under radial flow, outside r becomes 2-t*(2-r); inside the planar point stays
  fixed. The strip normal offset scales by t. Physical height is affine towards
  gapCentre outside, and towards H(planar point) inside. H is gapCentre at the edge.
- WI norm is constant along a fixed outer collar ray: on the arcs its angle is
  fixed; on the hooks it is 1/4. Thus n'= -norm(WI(s))/wtr * n_strip scales linearly.
- Gauge N=max(abs(height-anchorHeight)/j, sqrt(a^2+n'^2)/4), with a=0 over the
  interior. It is continuous and homogeneous along these rays. The given hole is
  radially closed; N<=1 there and N=1 on both faces. On face cone rays N=lam exactly.
- Work below a uniform outer radial bound c<5/4 (then a<5 and r>-3). A compact
  small level N=rho0 gives the base; normalize cone radius as N, not N/rho0.
- M2 supplies an injective strip neighbourhood of hole and disk inside coreU.
  Choose continuous star radii above q and below that neighbourhood, with radius
  <lam1 at face directions, using the compact/open star argument in the brief.
- M4 then quotients the compact base by face-element projections, coneMap_holds,
  and the compact closed-star injection followed by its open star.

Unproved parts must not be assumed as hypotheses when asserting the frozen target.

## Further compiled model work (follow receipts)

HolePlanarFlow is a continuous total auxiliary planar flow with displacement
min(t*a,9/2); HolePlanarFlowLaws proves anchor invariance, outward scaling with
that min, and the exact semigroup law whenever both cutoffs are inactive.
HoleBundleGauge uses max(a/4, abs(psi*n)/4, abs(h-H(anchor))/j), psi=normWI(anchor.s)/wtr.
HoleBundleFlow proves exact homogeneity below radius 9/8. HoleBundleCone gives
an actual homeomorphism off the disk graph at radii (0,9/8) to its level-one
base times (0,9/8). HoleBundleCompact proves compactness of radius<=1, hence of
the base, and that all sufficiently small radii lie in any neighbourhood of
the zero-radius disk graph. These remain ingredients until exact face-ray
compatibility and ambient transport are supplied.

Physical coordinates Bundle = PlaneRegion × (height,strip-normal), rather than
the relative-height strip coordinates, simplify the flow. HoleBundleChart
(probe in progress) relates them by heightShift H and preserves the M2 chart.

M4 optimization: take the quotient base Z as the compact metric image under the
given qm of a small positive-radius level (contract level-one model base to
rho0 so it lies in the ambient chart and coreU). Then g into Z is already a
continuous surjection; no independent construction of a base quotient is needed.
Its kernel still must be proved to be exactly the radial projections of the
face classes. coneMap_holds and the compact-star openness argument remain needed.
