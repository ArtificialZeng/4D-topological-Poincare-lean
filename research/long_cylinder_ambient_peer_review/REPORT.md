# Independent review: chosen long-cylinder ambient extension and full gnomonic chart

**FINAL PASS — 2 frozen sources / all 25 public declarations (6 + 19).** Both full proof bodies were read, together with the actual `CocoreCylinderCoordinates` construction, the relevant chosen `CocoreBall.ambientHomeomorph` / ball restriction, and the exact manifold invariance-of-domain interface used here. New independent own objects were built from complete source in order; no author objects or raw research dependency overlay were used. No proof, canonical source, reference source, or configuration was edited, and there is no repair request.

`evidence/verification.json` records official Lean 4.35.0, zero diagnostic bytes for both full sources, all 25 public `#print axioms` queries using only `propext`, `Classical.choice`, and `Quot.sound`, and zero forbidden/unresolved counts. All 5,516 actual recursive import-header source files and 5,556 tracked source/configuration/checker/provenance hashes remain unchanged. The exact SHA values match the author freeze:

- `LongCylinderAmbient.lean`: `6d13b5a811f1e5b78ec2e3d05342870a73f1a840413705feffbdd5d115cbda71`.
- `GnomonicFaceChart.lean`: `7164d65276715301b010274fced7f44367a39e6ff0e2b4aff8a9ac2c490ef6f1`.

## Same existing ball coordinates on the complete long cylinder

`LongCylinderAmbient.ambient hr` is a genuine homeomorphism on all `ℝ×ℂ`. It uses the affine height conversion `u↦2u−3`, the nonzero positive real normal scaling `normalRadius/r`, the existing ordered real coordinates, and **the same already chosen** `CocoreBall.ambientHomeomorph`. The proof does not substitute an unrelated homeomorphism merely because both regions are balls.

The complete agreement theorem is checked against the actual definition of `longCylinderBall`: the old interval rescaling sends `[0,3]` to I; the co-core inverse sends time to `6t−3` and normal coordinate to `normalRadius/r` times the original complex parameter. Substitution gives exactly `2u−3` and the same scaling for every original cylinder point. Thus `ambient_longCylinder` and its inverse retain both complete end disks and the entire closed normal-disk edge. `ambient_symm_ball` also covers every closed-ball parameter by the proved surjectivity of that same long-cylinder homeomorphism.

## Genuine full hyperplane chart and complete marked-face formula

For `c>0`, `lift c x` has its first E4 coordinate exactly c, so it never vanishes. The normalization map `lift/‖lift‖` is continuous and lands in the literal Euclidean unit S3. Its injectivity is derived first from the nonzero common first coordinate, which recovers the inverse norm factor, and then from all remaining coordinates. No local-inverse or open-image conclusion is a hypothesis.

Invariance of domain is applied to **each** open E3 source subset, with the genuine restricted continuity and injectivity. The proof identifies that restricted range with the actual image of the open subset, yielding a true open map and hence a whole-source open embedding. The entire chart is on E3, not only on the marked closed ball or zero section.

`faceParameters hr` is itself a global homeomorphism: it uses the actual ambient inverse just verified, centers the recovered long coordinate at `u−3/2`, and keeps the recovered complex normal parameter w. On every point of the original long cylinder the formula is proved exactly.

Consequently the marked chart has, before unit normalization, the literal E4 vector

`(1/3, u−3/2, re w, im w)`

for every `p : [0,3]×closedDisk r`. Here `1/3` is the positive fixed affine-hyperplane coordinate, rather than a rescaling or rotation of w. All original normal parameters, including the closed disk edge, survive the formula.

The canonical whole-chart Brown theorem is then used on the proved actual marked-chart open embedding. Its resulting S3 homeomorphism retains every original closed-ball parameter. `straightening_longCylinder` uses the **same selected** homeomorphism and the **same** original `longCylinderBall` to give its full-p point formula, not merely an equal-image statement or a center formula.

## Exact limits

This batch constructs the independent whole ambient cylinder coordinates, a full marked gnomonic chart, and the parameter-preserving sphere straightening of that chart. It does not yet identify the face of an actual four-dimensional cut body or triangle product with this chart; that equality is a later geometric consumer. No orientation of the earlier chosen convex normalization, prescribed Kirby marked-pair comparison, parent zero framing, preferred longitude, or complete original four-manifold result is asserted. Existing canonical dependencies, including the previously reviewed whole-chart Brown theorem, are controlled prerequisites; this review's new-source scope is exactly the root's 25 declarations.
