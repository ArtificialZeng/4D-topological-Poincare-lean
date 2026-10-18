# Actual periodic source seam charts

Frozen source `formal435/Poincare4D/BoundaryPeriodicSeamSource.lean` SHA-256:
`ac7b1dbc56e9628505d34b086fc291b0de60f3bd1caa2eaefb4f7d54e5cd8119`.
Official Lean 4.35.0-rc3 build passes (3441 jobs, zero warnings). All 40 public
declarations are audited and use only propext, Classical.choice, and Quot.sound.
The five tracked source hashes stayed fixed through final build and audit.

The positive real slope 3R/(2*(s_right-s_left)) is proved positive. The
explicit bend homeomorphism uses this slope on tau<=0 and slope 1/2 on
tau>=0, with a genuine continuous explicit inverse. `seamLift` adds 1/2
at the right port and reverses sign at the left port. Its low and high
formulas are proved, including the actual modulo-one formula at the left
seam and the exact normalization of local-family time.

`sourceDomain` is the concrete open set of Spatial=((tau,u),v) on which the
real lift lies in the actual AddCircle chart centered at the port, and u
lies in the actual periodic-family width strip. v is unrestricted.
`sourceMap` is an actual open embedding of this open source into
loopCircle x actualFamily.Transverse; `sourceRangeHomeomorph` provides its
actual continuous inverse on its open image. `sourceMap_center` sends the
actual source origin to (circle(centerTime side),zeroTransverse).
`sourceMap_family` retains the full pair of transverse values.

This is the actual source chart only. No target local inverse, periodic
family injectivity, global tube, or framing comparison is asserted here.
No prior frozen source or aggregate was modified.
