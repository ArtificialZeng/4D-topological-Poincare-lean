# Actual periodic core circle embedding

`formal435/Poincare4D/BoundaryPeriodicCore.lean` is frozen at SHA-256
`fa54d13029df68b8f5094be01d65f24357ff83432074b8aad37be4f9aaacc927`.

Official Lean 4.35.0-rc3 `lake build Poincare4D.BoundaryPeriodicCore` passed
(3441 jobs, zero warnings). The full-public audit covers all 14 declarations;
only `propext`, `Classical.choice`, and `Quot.sound` occur. All seven recorded
source hashes stayed fixed during the recorded build and audit.

The main endpoints are `injective_coreCircle` and
`isClosedEmbedding_coreCircle`, for the actual previously constructed
`BoundaryPeriodicFamily.coreCircle negative` into the actual plumbing
`BoundarySpace negative`.

The local proof recovers sigma as the difference of the two physical norms,
then the first angle from its actual interval [pi/2,3pi/2], on which Circle.exp
is injective. The actual base homeomorphism and strictly increasing affine
longitudinal parameter recover the interval point. The outside proof uses
the already proved cubic base-curve injection. Any outside core point meeting
any port has imaginary coordinate at most R, while the actual curve has
imaginary coordinate R+3R*t*(1-t); hence only t=0 or t=1 can meet a port.
The actual adjunction equality criterion consequently shows that the local
and outside arcs intersect only at their two common endpoints. The actual
interval-to-circle quotient then gives full circle injectivity, and compact
source/Hausdorff target upgrades this to a closed embedding.

This proves the zero-section embedding. It does not assert that any entire
transverse family is injective, a solid-torus neighborhood exists already,
or the framing is zero. No prior frozen source or aggregate was modified.
