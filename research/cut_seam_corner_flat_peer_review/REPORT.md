# Independent review: cut-seam corner parameter flattening

Reviewer: `supported_avoidance`. Author: `root`. Independent new-source scope is the whole frozen `CutSeamCornerFlat.lean` and its 20 public declarations. Canonical corner/polar/phase proofs are checked dependencies, not counted as independently audited new declarations here. No proof source, canonical/reference file or configuration was edited.

Frozen SHA256: `3f7d9f1971077858ff4d8c5de91c133fede5923a254422d8b06a1c9bedc1d2ad`.

## Full-source semantic review

The complete new source, actual `BoundaryPortFlowbox.cornerHomeomorph`, `PlumbingRadialWindow` and phase-coordinate inputs were read. No mathematical defect or required repair was found.

1. `flatten` is a genuine whole-plane homeomorphism: the inverse of the already proved corner homeomorphism is followed by the nonzero negative scaling `-1/2` of its second coordinate. The source proves its exact actual formula `(tau+kappa,max(-tau,kappa))` by both signs of `tau+kappa`. Thus the map is invertible and continuous globally, rather than a desired flattening supplied as data.
2. `flatten_nonneg_iff` has the correct weak direction and includes both boundary rays: the flat height is nonnegative exactly when `tau<=0` **or** `kappa>=0`. This is the concave union needed for the parameter model, not a quadrant mistakenly replaced by its intersection.
3. The new deficit-radius homeomorphism is `kappa<delta` to the **positive** radius `delta-kappa`, with explicit inverse and both continuous round trips. Its domain is open and allows negative deficits, so this is an ambient neighborhood of the disk circle, not only the disk's inward side.
4. `radialMap` composes that actual positive-radius coordinate with the actual short phase window and the standard punctured-complex polar homeomorphism. It is a genuine open embedding, and its proved norm is `delta-kappa`. No polar injectivity for an unrestricted periodic real angle is assumed.
5. The affine longitudinal homeomorphism is exactly `s=1/2-2*tau`, with explicit inverse. `splitComplex` keeps both real and imaginary parts. Product reassociation gives the actual three-dimensional `parameterMap`; the independent `flatMap` is also a proved three-dimensional open embedding, from the same source. Neither conclusion is a field or an input hypothesis.
6. The complete predicate `flatMap_nonneg_iff` reconstructs the whole complex transverse parameter, uses its actual norm, and proves
   `flat height>=0 iff s>=1/2 or norm(u+i*v)<=delta`.
   Both equalities and the parameter-circle edge are included. The polar angle remains an arbitrary member of the full short angle interval.
7. For every positive `delta`, the zero-deficit center belongs to the open source. Its parameter image is the literal point `(s=1/2,w=delta*exp(i*c))`. The canonical radius-window/complex exponential surjectivity then shows that **every** point of the original radius-delta circle is the center of some such map. It is not inferred merely from a chosen central phase.

The source establishes two actual open parameter maps and their exact half-space/round-disk-union predicate. It does **not** identify that parameter union with the entire embedded `sphereBall`/dumbbell union, exclude the other foot or distant tube pieces, or prove ambient local flatness/global collar/standardness/framing. Those are separate actual-geometric consumers.

## Independent verification

The author FINAL PASS JSON and frozen SHA were checked before starting this gate. A new peer object is compiled from the whole source under official Lean 4.35.0, then all 20 public declarations are queried from that object. The peer object directory precedes all other object paths; no author object directory is used. Actual recursive import-header sources and package/configuration/freeze/checker hashes are compared before/after, hidden package directories are excluded, and whole-source comment-free forbidden-token/unresolved-import/warning checks are enforced.

The machine result, commands/environment, complete compiler log, all-public queries, fresh-object hashes and source-hash snapshots are under `evidence/verification.json` and adjacent evidence files.

Final independent result: **PASS**. Whole-source fresh compilation has zero diagnostic bytes and no warnings. All 20 public queries use only `propext`, `Classical.choice`, and `Quot.sound`. All 4,955 actual import-header source hashes and all 4,993 tracked hashes remain unchanged; the frozen SHA matches. Forbidden proof escapes and unresolved imports are zero. No source/configuration edits or repair suggestions.
