# Handoff

T3 and T4 are proved. PLAN.md records every output field and its intended
supplier. The original theorem remains incomplete.

HTAShrinkFlow passed its probe and official build HTAShrinkFlow-001 with exit 0.
It establishes fixed-time flow homeomorphisms, their smoothness, preservation
of the interior stratum and preservation of sets containing the support.
These results take T1 as a hypothesis through HTAFlow.

HTAShrinkCore passed its probe and official build HTAShrinkCore-001 with exit 0.
It proves the contracting core path is an integral curve on (0,b) and
`F(core(exp(-s)*x),-s) = core x` for norm x <= 1 and s > 0.
Uniqueness is anchored at s, then extended to 0 by continuity.

HTAShrinkGeometry passed its probe and official HTAShrinkGeometry-001, exit 0. It proves
positive scaling preserves model domains/faces and gives open images of
smaller centre-chart boxes.

HTAShrink passed probe 017 and official HTAShrink-001, exit 0. It proves
`Poincare4D.H1.Handle.ha_shrinkTubeTarget_holds : ha_shrinkTubeTarget U`
with the exact frozen type. `s = -log(min C.r 1 / 80)` and both coordinate
scales are exp(-s). Every HAUnadaptedTube field is supplied.

HTAFieldCore passed probe 021 and official HTAFieldCore-001, exit 0. It proves that
the central-plane tube height is smooth near the unit disk, agrees in its
derivative with rho o core even on the unit sphere, and therefore has positive
radial derivative on the attaching sphere. These are T4 prerequisites.

HTAFieldGeometry passed probe 024 and official HTAFieldGeometry-001, exit 0. It proves
unique differentiability on the closed model region, including the half-space
face. HTAField passed probe 029 and official HTAField-001, exit 0. It proves
smoothness of the pushed radial field and its defining-function rate on the
open tube image, the coordinate derivative formula, and positivity of the
ambient rate at all attaching points.

HTAFieldCutoff passed probe 031 and official HTAFieldCutoff-001, exit 0. It constructs
a smooth compactly supported scalar equal to 1 near a specified compact set,
with support in a specified open neighbourhood, using finitely many bumps.
No sigma-compactness hypothesis is added.

HTAFieldTangency passed probe 036 and official HTAFieldTangency-001, exit 0. It proves
the radial slice chain rule, height horizontality along model faces and
height horizontality at all physical end points in the open tube image.

HTAFieldNormalize passed probe 039 and official HTAFieldNormalize-001, exit 0. It proves
global smooth cutoff/normalisation, compact support and the rate identity.
HTAFieldCoords passed probe 041 and official HTAFieldCoords-001, exit 0. It proves that
the derivative of the tube inverse sends the pushed radial field back to
the coordinate vector (x,0).

HTAFieldSupply passed probe 042 and official HTAFieldSupply-001, exit 0. It constructs
finite-cutoff data and proves that the resulting global normalised radial
field is smooth, compactly supported in G, tangent to the physical ends and
has unit rho-rate on an open neighbourhood of the attaching sphere.
HTAMapFlow passed probe 046 and official HTAMapFlow-001, exit 0. It proves coordinate
dynamics, the normal-coordinate first integral, nonvanishing of the core
coordinate along flow from nonzero initial coordinate, and the unit-direction
first integral.

HTAMap passed probe 049 and official HTAMap-001, exit 0. It defines the cutoff
time shift, proves its smoothness where the field can move points, proves
time invariance, constructs the global smooth homeomorphism with opposite-time
inverse, and proves that it fixes the core.

HTAAdaptNeighborhood passed probe 051 and official HTAAdaptNeighborhood-001,
exit 0. It proves uniform shrinking of all normal slices into any open
neighbourhood of the compact attaching sphere.

HTAAdaptTransport passed probe 053 and official HTAAdaptTransport-001, exit 0. It supplies
all local-tube record fields under a smooth ambient correction and positive
normal rescaling.

HTAAdapt passed probe 057 and official HTAAdapt-001, exit 0. It proves
`Poincare4D.H1.Handle.ha_adaptTubeTarget_holds : ha_adaptTubeTarget U`
with the exact frozen type, using the T1 hypothesis, the normalised radial
field, its first integrals, the smooth opposite-time inverse, uniform normal
shrinking and the affine level law.

HTAAudit passed probe 058 in 81 seconds. Both exact target types passed.
The closure walk checked 229 owned roots and 49,342 constants, finding exactly
Quot.sound, Classical.choice and propext. Official HTAAudit-001 passed with exit 0. All 18 official builds passed on
their first attempt. Final source/snapshot/log/object hashes match every
receipt. REPORT.md records the construction choices and all official receipts.

## Final integration handoff

The assigned T3/T4 work is complete. Import HTAAdapt to obtain both exact
terminal declarations. Import HTAAudit to run the throwing audit. Every
module is below 400 lines, with maximum 163. Compiler stylistic and deprecation
warnings remain. Forbidden-token and axiom-declaration scans passed.

T1, T2a and T2b remain external inputs for HA4Tube assembly.
The original poincare_4d_topological remains incomplete.
