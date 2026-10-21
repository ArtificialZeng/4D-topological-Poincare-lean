# First actual raw/corrected checkpoint — compiled, core problem OPEN

Official435 `RawCorrectedOneKinkCalculation-001` passed with empty log; `AuditCP0-001` ALL6/std3/safety PASS.

The first real calculations are fixed:

- For original n=1, `correction(false)=-2`, `correction(true)=+2`.
- `one_marking_normal` gives the full closed normal-disk formula, including rim, as multiplication by `phase(theta)^(±2)`.
- `one_corrected_center` fixes the same original zero-normal center circle pointwise.
- `one_normal_winding` computes the actual positive-radius normal-coordinate winding as ±2.
- General `child_leg` solves the entire second trace equation by `Ck=id`, `ak=markingTwist(tk).symm`, with no extra input.

No parent P or full RawCorrectedFullTraceQuestion has been constructed or refuted. Coordinate winding is not being treated as an invariant of arbitrary P, which need not preserve the original core disk or normal projection.

A possible intrinsic obstruction is being investigated: if the original attaching core is nullhomologous in the true raw boundary Y, its knot exterior has infinite-order meridian mu and longitude lambda=r mu. The forced torus action mu→mu, lambda→lambda+c mu is then impossible for c=±2. This does not assume preservation of the core disk. It is still a CONDITIONAL obstruction until the exact original boundary/peripheral homology is supplied; no no-go is certified at this checkpoint.

Direct source progress sharpens the remaining bridge. `FiniteKinkBoundaryAtlas.manifoldBoundary_eq` ALREADY identifies the physical raw boundary with the boundary of its actual compatible C0 atlas; this is not absent. `FiniteKinkHomotopyType.homotopyEquivPinchedInterval` gives the entire raw graph homotopy type. Arbitrary topological homeomorphism boundary invariance and the actual boundary-inclusion/peripheral homology calculation still need formal instantiation. A possible route is the original orientation-preserving physical gluing plus Poincare–Lefschetz duality; it is not assumed as a new fact.

The old raw generator tube is `BoundaryPeriodicTube.tube`, selected from an existential specification retaining embedding, center and open interior. The explicit tube is a literal periodicFamily restriction. Common center circles alone do not identify whole tubes or fix their framing. Existing reparamHomeomorph still only reaches inverse-twisted explicit attachment.

Dependency: fixed geometric contract `7b4d3638133ca42ca301b78f452d9531fb267288`. Root owns Git. This is a first checkpoint; core parent geometry continues in this exclusive scope. No global progress percentage is raised, and no Freedman/Mitosis claim is made.
