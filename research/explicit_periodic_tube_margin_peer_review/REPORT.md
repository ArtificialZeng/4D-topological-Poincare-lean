# Independent review: retained open extension for the explicit periodic tube

FINAL PASS for the complete proposed replacement `ProposedExplicitPeriodicTube.lean`, frozen SHA256 `e52f2f06b90beffa22f640fbd35b870d50c58f9ea3f364001ffe8cc4020b3fd3`. The full old module, full proposed module, complete diff, and the underlying `CompactCoreTube.exists_uniform_openEmbedding` proof were read. No correction is requested. Canonical replacement and regression of downstream consumers remain separate gates.

## Mathematical change

The stronger existence theorem retains the actual open transverse neighborhood already constructed by the compact-core proof. The chosen positive radius is smaller than both the coordinate width and the radius of an open metric ball contained in the planar image of that neighborhood. The whole closed normal disk therefore maps into that same open neighborhood. The retained open embedding is the restriction of the original periodic family, not a hypothesized extension.

The public `radius` now chooses from this stronger existence proposition. Its value is not asserted equal to the historical weaker choice. All tube, normal-disk, attaching, and marking constructions must consistently use this single revised public definition and be recompiled. The former public existence proposition is retained as a proved corollary, and the previous map formulas and 25 public declaration names/types remain available. The four chosen-property proofs refer to the stronger witness. Merely replacing a proof of the old weaker existential would not have justified properties of its chosen radius; the proposal correctly changes the selection predicate itself.

The normal neighborhood is the actual planar coordinate image of the retained transverse open set. Its coordinate homeomorphism is induced by the proved open embedding. The new `ambientTube` composes its inverse with the same periodic family, hence is openly embedded. Injectivity of the actual planar coordinates proves its restriction equals `tube` at every circle time and every point of the entire closed normal disk, including its boundary. All original real and imaginary coordinates are preserved. There is no new desired geometric hypothesis, local inverse assumption, framing assumption, or identification with the historical radius.

These results discharge the missing open-extension contract for the revised explicit tube construction. They do not yet transport the extension across the cut to the S3 ball boundary, prove the complete joined boundary locally flat, construct a global bicollar, or resolve the original four-dimensional theorem.

## Independent fresh compilation

`evidence/verification.json` records official Lean 4.35.0 recompiling the entire proposed source into an independent fresh object, then querying all 41 public declarations against that object. Both stages exit zero; the source has empty diagnostics and no warnings. Only `propext`, `Classical.choice`, and `Quot.sound` occur. The actual recursive source-header closure has 4986 sources, and all 5023 tracked source/configuration/provenance hashes are unchanged. The frozen source matches; forbidden tokens and unresolved imports are absent.

The proposed source imports only canonical `Poincare4D.BoundaryPeriodicTube` and its upstream dependencies. It does not import the old canonical `ExplicitPeriodicTube`, and no replacement overlay or author object is used. This gate certifies the complete proposed module. A separate full affected-consumer rebuild and unified main-project validation are required before claiming a canonical migration.
