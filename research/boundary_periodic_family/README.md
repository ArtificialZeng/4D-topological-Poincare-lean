# Actual periodic boundary family

`BoundaryPeriodicFamily.lean` narrows to a single proved positive transverse width, constructs the actual local and outside families in the actual plumbing boundary, proves both complete endpoint-face equalities for all allowed transverse coordinates, and descends them to a jointly continuous map on circle times the open strip. The outside curve has the proved uniform geometric membership, and the normal phase uses the actual cubic weight. Its zero section is defined from this same map.

Frozen SHA-256: `a463ff2b626313fea9ff740afe5171b7b902d23ebd17f76456746b3e6500b426`. Actual build: 3440 jobs, zero warnings; 30/30 public axiom queries use only `Classical.choice`, `Quot.sound`, and `propext`. Fresh independent review: `research/boundary-periodic-family-semantic-audit.md`.

The unrestricted phase coordinate is periodic, so the whole open-strip map is not claimed injective. Uniform shrinking must consume actual local inverse proofs and actual core injectivity.
