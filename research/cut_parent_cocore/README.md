# Actual cut co-core sphere coordinates — candidate stage

Final author gate: **PASS**, official Lean 4.35.0, canonical baseline 441.
Fresh complete-source compilation has zero diagnostics; all 23 public
axiom queries use only `propext`, `Classical.choice`, `Quot.sound`.
5,040 actual recursive header sources and 5,077 tracked source/config/checker
hashes are unchanged, with no unresolved imports or forbidden proof tokens.
Independent peer review is pending; the author gate does not replace it.
The final source imports only canonical `Poincare4D.CutParentBall` and
`Poincare4D.ClosedCrossBoundary`. The canonical import migration preserved
the entire mathematical body byte for byte (excluding import lines).

Run `python3 research/cut_parent_cocore/verify.py` from the workspace root.
The checker uses new own objects before the canonical baseline, resolves
actual recursive imports while excluding hidden package candidates, and
locks proof/freeze/checker/config hashes before and after. The frozen SHA
is recorded in `source-freeze.json`; full evidence is in
`evidence/verification.json`.

The concrete roof endpoint lemma uses the actual half-plane face: the
original co-core base has real part zero; both its original radial point
and its roof endpoint satisfy the relevant signed half-plane inequality.
Since the normalized ray has nonzero signed real component, the original
radial scale must equal the roof scale, and the collar time is exactly one.

`halfInverse_cocore` recovers the complete original normal disk, the actual
radius-1/4 direction `(portRadius/‖I*y-center b‖) • (I*y-center b)`, and time
one. `crossCocore` and `cutCrossHomeomorph_cocore` give both complete
extended-cross positions, using the original signed swap on the right.

The sphere formulas use the same actual `CutParentBall.ballCocore` and its
same whole-space homeomorphism, rather than constructing a second ball
identification. Their common normalization denominator is
`sqrt (1+‖w‖²)`. The complete images lie in the unit three-sphere; their
sphere-valued restrictions are closed embeddings with disjoint images.
All statements include the co-core endpoints and the full closed normal
disk boundary, for both plumbing signs.

This is literal placement information. It does not identify a standard
pair of feet, prove a preferred normal gauge, establish Kirby zero
framing, or give an ambient isotopy or Casson-handle standardness theorem.
