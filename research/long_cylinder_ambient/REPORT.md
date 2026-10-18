# Author verification: long-cylinder ambient extension and marked gnomonic chart

Author FINAL PASS2/25, official Lean4.35.0. Both freshly compiled complete sources have zero diagnostic bytes; all25 public declarations use only standard three axioms. All5516 actual recursive import-header sources and5553 tracked source/configuration/freeze/read/checker hashes remain unchanged. Forbidden/unresolved0. Final exec84911 completed exit0; independent review is being performed separately in `research/long_cylinder_ambient_peer_review`.

- LongCylinderAmbient.lean,6 public declarations, SHA256 6d13b5a811f1e5b78ec2e3d05342870a73f1a840413705feffbdd5d115cbda71.
- GnomonicFaceChart.lean,19 public declarations, SHA256 7164d65276715301b010274fced7f44367a39e6ff0e2b4aff8a9ac2c490ef6f1.

The first source extends the existing chosen `longCylinderBall` to a real whole-space homeomorphism R×C≃E3: affine height2u−3, positive normal scaling normalRadius/r, ordered real coordinates and the existing actual cylinder ambient homeomorphism. Its complete closed-cylinder agreement, inverse agreement and every closed-ball parameter are proved. It does not pick an unrelated ball coordinate.

The second source radially projects the full hyperplane `(c,x)` onto S3 for c>0. The constant nonzero first coordinate proves normalization is continuous and injective; invariance of domain applied on every open source subset proves a genuine open embedding. The norm and injectivity proofs use every real coordinate. This is a chart on the entire E3.

The long-cylinder ambient inverse is composed with horizontal centering at u=3/2. The final marked chart has vector `(1/3,u−3/2,re w,im w)` before unit normalization, for every p in [0,3]×closedDisk r. This is the face displacement from the genuine triangle×disk interior center `(−1/3,3/2,0,0)`. The canonical whole-chart straightening theorem constructs one actual S3 homeomorphism taking every such marked cylinder parameter to the already fixed lower hemisphere via `longCylinderBall`.

The actual triangle×disk body, centered gauge map and equality of its face formula with this chart are separate consumers under construction. They are not premises hidden here or already claimed. No Kirby framing, Whitehead pair, Casson recognition, or original arbitrary four-manifold endpoint is proved by this batch.
