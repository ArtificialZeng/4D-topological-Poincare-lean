# Actual signed intersection count under boundary comparison

The two frozen sources contain 18 public declarations, with author and
independent fresh-source gates passing under official Lean 4.35.0. Both
checks rebuild the six new raw dependencies, then the complete two sources,
then query every public declaration. The queries use only the standard
three axioms; there are no source diagnostics, forbidden tokens, unresolved
imports, or hash changes. Evidence is in `evidence/verification.json` and
`../regular_push_off_count_peer_review/REPORT.md`.

`RegularPushOffCount.lean` parametrizes every actual geometric intersection
exactly once, proves equality of that point range with the literal image
intersection, and sums signs on that image subtype. The two genuine
crossing contributions are separated from the finite sum of normal zero
indices. The local graph/core frames agree with the derivatives of the
actual open-chart expressions supplied by `GeneralZeroGerms`; regular
zeros give invertible frames. The finite-zero premise prevents the
infinite-sum default value from being used as a geometric count.

`RegularPushOffInvariance.lean` identifies this count with the normal index
plus the two crossing signs. It then proves equality for fields with equal
nonzero boundary, or an actual nonvanishing boundary homotopy. An arbitrary
admissible regular field with the explicitly corrected field's boundary
has signed count zero. This is deduced from the calculated reference index
and invariance, not imposed as a definition or hypothesis.

The geometric setting is the single-kink `GlobalSelfPlumbing` model. The
endpoint fields are continuous and bounded on the source disk, equal to
the same nonzero normal parameter on both full hole neighborhoods, and
have finite regular zero sets and nonzero boundary. Only the endpoint
zero sets must be regular and finite; the boundary homotopy only needs to
be continuous and avoid zero.

This establishes invariance in the stated normal-graph class. It does not
identify a preferred peripheral longitude, compare the parent Kirby
framing, cover arbitrary ambient perturbations, or prove the complete
four-dimensional topological Poincare theorem. Several-kink models require
a separate finite-family geometric argument.
