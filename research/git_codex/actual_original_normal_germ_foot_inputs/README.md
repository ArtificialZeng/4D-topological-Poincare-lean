# Actual original normal germ and whole-foot input supplier

Task: CX-ORIGINAL-NORMAL-GERM-FOOT-INPUTS-20261101.
Raw target frozen by root at `06058a5fd8a0912c9eb082bb551aa15691df7108`.

This packet supplies the two native analytic/topological inputs needed to
construct a protected whole-disk field. It keeps SAME `cap/P/G/Dov/D`, the
original marked frame, the existing annulus and the original radius `G.delta`.

The literal germ is `normalBlock Dov.coordinates z 1`: the real derivative
of the actual nonlinear coordinates at `(z,0)`, applied to derivative vector
`(0,1)` and projected to the normal coordinate. It is infinity smooth and
nonzero on the WHOLE original open annulus, and at every `theta : Circle`
is exactly `(D.reading theta).val`. Vector `1` is never treated as a point
inside the old normal map-domain ball.

The literal foot set is the union, over ALL original finite
`P.representatives`, of BOTH translated CLOSED source disks of radius
`G.delta`. It is compact, inside the interior of the unit closed disk, and
disjoint from the unit circle. This includes an empty representative family.
No smaller replacement foot, unrelated cap/frame or successful field is an
input.

`source/NormalGermFootTarget.lean` contains the frozen primitive raw;
`NormalGermFootCore.lean` contains the six actual proofs;
`NormalGermFootMain.lean` supplies that unchanged raw;
`NormalGermFootConsumer.lean` expands the literal function and union;
`AuditNormalGermFoot.lean` checks all owned declarations, exact target and
actual dependency closure. Read `VERIFICATION.json` for final gate status.

Original gluing to a protected whole-disk smooth field is a separate
consumer. This packet does not prove relative Euler/linking zero, prescribed
Whitney identity, DET, Casson standardness or the original 4D theorem.
Author compilation is distinct from independent mathematical acceptance.
