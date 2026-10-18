# Actual local inverses along the periodic local arc

Frozen source: `formal435/Poincare4D/BoundaryPeriodicLocalInverse.lean`.
SHA-256: `134c12169b37b116c10cd0a4fb128c0a3056f3eb89042eb038269148e45303af`.

Official Lean 4.35.0-rc3 build passed (3442 jobs, zero warnings). All 21 public
declarations are included in the recorded axiom audit, with only `propext`,
`Classical.choice`, and `Quot.sound`. Seven recorded source hashes were stable
through the build and audit. No frozen prior source or aggregate was edited.

`affineCoordinates negative` is the actual global R^3 homeomorphism
(t,u,v) -> (s_left+(s_right-s_left)*t,u,v), including its actual continuous
inverse. The concrete open `localDomain` is the inverse image of the existing
physical chart domain with both phase-window centers pi. `localMap` is an
actual open embedding of this domain into the actual `BoundarySpace`, and
`localRangeHomeomorph` is its genuine homeomorphism onto its open image.

`core_mem_localDomain` proves every 0<t<1 zero-section point belongs to the
concrete domain. The proof uses the three actual branches of the negative
graph to show strict radial bounds; both core phases lie in [pi/2,3pi/2],
strictly inside the phase windows centered at pi. `localMap_physical` gives
the full physical polar-coordinate formula. `localMap_eq_closedArcPoint`
and `localMap_eq_localFamily` identify the chart with the actual previously
constructed family for all transverse values for which its parameter lies
in the concrete chart, rather than only at the core.

This supplies actual three-dimensional local inverses along the interior
local arc. It does not cover the port endpoints, assert global injectivity
of the whole periodic family, extract a uniform tube, or compare framings.
