# Actual embedded boundary circle generates the plumbing homotopy type

Frozen source: `formal435/Poincare4D/GlobalPlumbingBoundaryGenerator.lean`,
SHA-256 `e272001dc11a433b8e45fa4942a43be72943f834f65021e4c015cb6bfc6650d9`.

`boundaryCircle` is literally the actual closed embedded circle constructed
in `GlobalPlumbingBoundaryLoop`, composed with the actual boundary inclusion
into the whole compact plumbing quotient. The explicit coordinate from
`GlobalPlumbingCircleCoordinate` sends its local path to zero, and sends its
outside path to one clamped traversal. The loop uses the outside path in
reverse. Consequently the actual composition is proved equal to a constant
path followed by the reversed clamped traversal, and then proved homotopic
to the circle's negation homeomorphism.

The explicit coordinate is already proved a homotopy equivalence. Composing
homotopy equivalences and replacing forward maps along proved homotopies
therefore constructs `boundaryCircleHomotopyEquiv`, whose forward map is
exactly the actual `boundaryCircle`. It follows that a map of the entire
actual compact space is nullhomotopic if its composition with that actual
boundary circle is nullhomotopic. Generation is a derived result, with no
generator field or extra generation hypothesis.

`build.log` records Lean 4.35.0-rc3 build exit zero, 3424 jobs and zero
warnings. `AxiomAudit.lean`, `axioms.log`, and `verification.json` record all
10 public queries, only `propext`, `Classical.choice`, `Quot.sound`.
The independent semantic/direct-kernel report is
`../global-plumbing-boundary-generator-semantic-audit.md`.

No assertion is made that the whole boundary has circle homotopy type.
An embedded circle is not yet a constructed attached solid torus, nor does
its homotopy equivalence specify the required zero framing. These geometric
obligations and the original four-dimensional Poincare theorem remain open
in this project.
