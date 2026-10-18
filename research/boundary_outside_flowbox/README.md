# Actual outside-boundary flowbox

Frozen source: `formal435/Poincare4D/BoundaryOutsideFlowbox.lean`, SHA-256
`015ece063b5ae0f3c616bd2cf2b28b23a870ad0d5b38c2d854724e476cf83622`.

The actual planar base source has norm strictly below three and distance
strictly greater than the port radius from both deleted-hole centers.
Consequently its actual outside-piece window misses all ports and has open
image in the whole original compact quotient. For an actual boundary point
in this window, failure of the intrinsic interior condition forces its
normal norm to equal the actual normal radius. This proves the entire range
of the actual base-times-normal-sphere boundary chart, and hence its
openness in the whole inherited boundary topology.

The Cartesian homeomorphism sends `(t,u)` to
`(1-2t)+I*(R+u)` with the actual radius `R=1/4`; its inverse is
`((1-Re z)/2, Im z-R)`. Together with the actual normal-angle window centered
at pi/2 this gives `flowbox`, an actual open embedding from an explicitly
open subset of real three-space. The full transverse coordinate formula is
proved, not only its central value. Its zero transverse section is exactly
the old actual outside boundary path for `0<t<1`.

`exists_uniform_strip` uses the actual open source and the generalized tube
lemma to prove a positive uniform two-dimensional transverse rectangle over
every closed subinterval strictly inside `(0,1)`. This is not asserted at the
ports, where an unrestricted strip can enter a deleted hole. Port fold
coordinates must handle those endpoints.

Lean 4.35.0-rc3 build: exit zero, 3426 jobs, no warnings. `AxiomAudit.lean`,
`axioms.log`, and `verification.json` record the full public declaration
queries. Independent review: `../boundary-outside-flowbox-semantic-audit.md`.
No periodic product tube, return-map trivialization or zero framing is claimed.
