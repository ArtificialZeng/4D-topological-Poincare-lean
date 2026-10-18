# Uniform compact-core extraction

`CompactCoreTube.lean` proves that an actual continuous family on a compact core times a transverse space admits a single open transverse neighborhood of injectivity, provided the actual core is injective and each core point has a proved neighborhood of injectivity. If actual local open inverses exist at all core points, the resulting whole product restriction is an open embedding. The proof uses Hausdorff separation, actual compact-core injectivity expansion, the generalized tube lemma and the actual open inverse locus.

Frozen SHA-256: `82663239fe28a16fe3c49d87002957b1265516165b5bf3fe180ef587ceb42f26`. Actual Lean 4.35.0-rc3 build: 1269 jobs, zero warnings; 11/11 public axiom queries use only the standard three axioms. Fresh independent review: `research/compact-core-tube-semantic-audit.md`.

The metric closed-embedding consumer explicitly requires a proper transverse metric. The actual open strip has no such proper-space instance; an actual complex closed disk inside its coordinate image must be used instead. This generic module does not by itself supply the concrete periodic family's local inverses.
