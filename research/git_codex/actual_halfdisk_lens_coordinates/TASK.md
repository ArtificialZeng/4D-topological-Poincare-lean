# Exact smooth half-disk/lens coordinates

Owner Codex root; exclusive codex-desk/research/git_codex/actual_halfdisk_lens_coordinates/.
Status IN_PROGRESS; original Target001 compiled at official Lean4.35, target frozen before core.
Exact statement: Poincare4D.ActualHalfDiskLensCoordinates.halfDiskLensCoordinatesTarget.
Construct PartialDiffeomorph from complex upper half-plane im>-1 onto real plane y<1/2:
toLens(z)=((1+z.re/(1+z.im))/2,z.im/(2*(1+z.im))).
fromLens(x,y)=((2*x-1)/(1-2*y),2*y/(1-2*y)).
Show actual closed upper unit half-disk maps onto original WholeWhitneyCollar.lens;
real(t) maps diam((t+1)/2), UpperArc.circle(t) maps upper((t+1)/2), all real t.
Consumer: compose with actual_lens_edge_exchange to match stationary upper/moving lower in historical BoundaryData with original stationary lower/moving upper, preserving exact affine source clocks and original source sets. No claimed embedded disk, adapted normal chart or DET.
Source: explicit algebraic coordinate change between the two already used local models, not a new external theorem. Direct dependencies original WholeCollarTarget lens/diam/upper and UpperArcCoordinates circle; current native-stationary environment.
Compile raw exact consumer and all owned/std3/safety; preserve all attempts, no unproved axiom/sorry/foreign edit/push; exact scope commit then SHA handoff. Original full goal remains incomplete.
