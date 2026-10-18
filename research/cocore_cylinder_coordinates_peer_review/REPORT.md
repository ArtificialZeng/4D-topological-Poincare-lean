# Independent review: actual co-core cylinder coordinates

**FINAL PASS.** All 14 public declarations of `research/cocore_cylinder_coordinates/CocoreCylinderCoordinates.lean`, SHA256 `6ab8e0f24e53e75e0895033275d4b8b153b557f897c39d7dd39c2bad8cf555a2`, were read in full and freshly checked by `geometry_replacement`. No author, canonical, reference, or configuration source was edited.

`heightCoordinates` is the actual interval homeomorphism from [-3,3] to I, with explicit forward height `(y+3)/6` and inverse `6t-3`. `normalCoordinates` is the whole-disk scaling `δ/normalRadius`, with inverse `normalRadius/δ`. The only variable hypothesis is the natural radius positivity `0<δ`; the fixed plumbing normal radius is proved positive. Closed-disk membership, both exact inverse identities and continuity are proved, with the original complex phase and every normal parameter retained. No extra inequality δ≤normalRadius, embedding, collar, or desired geometric conclusion is supplied as a premise.

Their product is the true whole `Cocore ≃ₜ I × closedBall 0 δ` homeomorphism. The explicit coordinate formulas include the entire upper face: inverse height 3 at `(1,w)` and inverse normal `(normalRadius/δ) • w`, including the disk edge. `cylinderBall` composes this proved homeomorphism with the existing actual co-core-to-Euclidean-ball homeomorphism. `longCylinderBall` first rescales the entire interval [0,3] to I. Thus both complete cylinders are genuinely Euclidean D³ models. Neither definition assumes nor asserts a homeomorphism from a separate gluing quotient to those cylinders.

No mathematical defect or repair request was found.

Official Lean 4.35.0 freshly compiled the whole source into the review's own object with exit 0 and an empty diagnostic log, then queried all 14 public declarations. Only `propext`, `Classical.choice`, and `Quot.sound` were observed. All 4991 actual import-header sources and all 5029 tracked hashes remained unchanged. The freeze matched exactly; forbidden proof tokens and unresolved imports were absent. Source search excludes hidden package directories; no author-built object was used for these fresh checks.

See `evidence/verification.json` and `evidence/AxiomAudit.lean`, together with the exact commands, environment, empty source log, full axiom log, source hashes before/after and fresh object hashes. Final semantic-read hashes are retained separately.

Scope: explicit actual product coordinates and genuine cylinder ball models, with whole upper-face parameters. No joined-space ball recognition, local flatness, standard ambient placement, preferred longitude or Kirby zero framing is claimed.
