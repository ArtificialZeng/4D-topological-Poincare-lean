# Simultaneous control at the three actual ends

`Poincare4D.ProperEndExhaustion.exists_actual_controlled_ends` takes only the original homotopy-four-sphere
data and a puncture point. It obtains the same actual cap U and capped W from
the independently checked `exists_actual_W_package`, retains actual proper
inverse maps and all four complete proper inverse homotopies, and constructs
one compact exhaustion of W with five simultaneous consecutive-stage controls:

1. Each of the two W-side inverse homotopies carries points outside stage n+1
   outside stage n, uniformly for the entire closed time interval.
2. Loops in W outside stage n+1 contract outside stage n.
3. Loops on either end whose included images avoid stage n+1 contract on that
   same end with their included images avoiding stage n.

The generic theorem first collects the compact bad sets: projected preimages
under both whole homotopies and the images of the two end SCI barriers. A
compact neighborhood contains their finite union. Recursive choice yields
interior nesting and dominates an arbitrary initial compact exhaustion, so
cofinality and compactness are conclusions rather than assumed certificates.

The application uses the actual top-end inverse homotopy T on U to transport
SCI from W to U. It does not replace W, U, or the end maps.

This is the compact-exhaustion form of the simultaneous tail controls in
Freedman 1982, printed p.440, local `research/sources/freedman1982.txt`
lines 3446-3463. Regular Morse frontiers, strong deformation retractions
fixed on the end, and all subsequent handle exchanges remain unconstructed.
No proper h-cobordism product, Casson standardness, or original theorem is
claimed.

Author verification passed on official Lean 4.35.0: two fresh complete source
files with zero diagnostics; all three public declarations use only the
standard three axioms. The one private geometric-step proof is included in
the complete source compile. Twenty-one previously independently reviewed
research objects are reused read-only, with source/cache provenance recorded.
Other imported library objects are also reused, not rebuilt. See
`evidence/verification.json` and `source-freeze.json`.

Independent review passed in `proper_end_exhaustion_peer_review/`: two fresh
complete sources, all three public declarations, zero diagnostics, no author
object fallback, and 11,922 tracked hashes unchanged. Its report separately
checks the same-object application and the limits relative to printed p.440.
