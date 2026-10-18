# Independent review: polynomial normal derivatives and graph/core frames

Root read both complete frozen sources authored by cell_stretching and rebuilt them into independent objects. No author source was changed or author batch object used. Result: **PASS**; evidence is `evidence/verification.json`.

The multiplication determinant is derived from the actual real 2-by-2 matrix in `Complex.basisOneI`, not stipulated. The polynomial derivative is obtained from the product rule and the derivative of complex multiplication. Composition with the actual conjugation map gives determinant `norm(w)^2/9` for the negative plumbing and its negative for the positive plumbing at both specified zeros. For every nonzero complex parameter, the magnitude is strictly positive; no positive-real parameter restriction was silently introduced.

The ordered graph/core frame is literally the coproduct of two Frechet derivatives. Its block matrix is factored into an upper triangular map and the exchange of two real two-dimensional summands. The latter has positive determinant. Consequently the frame determinant equals the normal derivative determinant; the nonzero determinant also proves bijectivity. Both source zeros are checked to lie on the horizontal core by actual polynomial evaluation.

Scope: these are the polynomial germ maps and their derivatives. Their identification with the global cutoff section in actual quotient charts is a separate consumer obligation. Neither a global relative intersection invariant nor preferred framing is proved here.

Official Lean 4.35.0: both complete sources compile with empty diagnostics; all 31 public declarations queried; only `propext`, `Classical.choice`, `Quot.sound`. All 4062 actual import-header sources and 4101 tracked source/configuration/provenance hashes remained stable. No forbidden proof token or unresolved import. Source identities match the author freeze and the independent semantic-read record.
