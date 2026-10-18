# Independent review: actual dumbbell frontier coverage

**PASS.** Reviewer: `geometry_replacement`, independent of the author. The complete frozen source and the relevant canonical range, ambient-foot chart, interior, and frontier proofs were read. No defect or required repair was found; no author, canonical, reference, or configuration file was edited.

The reviewed source is `research/dumbbell_boundary_cover/DumbbellBoundaryCover.lean`, SHA256 `f7dc06bd58eb66a9121bce44d4b6308e2599f644e036e3c7a686e58e52bfeeb5`.

## Mathematical contract

`frontier_cases` covers every point of the ambient S3 frontier of the same actual `CutDumbbell.sphereBall` range by one of:

1. An original foot point whose original co-core parameter satisfies the actual boundary predicate and lies outside the entire closed attaching-disk range.
2. Either original attaching circle, with its whole original transverse boundary-circle parameter.
3. An original tube point at strictly interior time, with its whole original transverse boundary-circle parameter.

The proof obtains range membership from the actual closed embedding, then uses the full quotient range decomposition; coverage is not an input. A foot point on the whole union frontier cannot be interior to that foot, because interior monotonicity would put it in the union interior, disjoint from the union frontier. The genuine ambient whole-foot chart identifies its frontier preimage with the Euclidean sphere and hence derives the literal co-core `boundaryPredicate`.

For every tube parameter, the established full frontier criterion gives exact normal norm equal to the actual tube radius. The zero and one time cases are the original corresponding attaching circles by the exact endpoint formulas. All remaining unit-interval times are strictly interior. If a foot point lies in the closed attaching disk, the same actual endpoint formula lets the tube frontier criterion force that disk parameter onto the boundary circle. Thus no attaching-disk-interior case is omitted, and neither sign nor either foot is excluded.

The imported full frontier criterion was checked against its canonical proof: it comes from the actual marked intrinsic-ball parameterization and ambient invariance-of-domain interior comparison, not from a newly assumed collar or local flatness. The complete ambient-foot frontier preimage was likewise checked in the canonical source.

## Independent verification

A fresh official Lean 4.35.0 invocation rebuilt the whole source into this review directory's independent `objects/`; no author object or research overlay was used. The source log is empty. All four public declarations (including the `S3` abbreviation) were independently enumerated and queried; their combined axiom set is exactly the permitted `propext`, `Classical.choice`, and `Quot.sound`.

The recursive actual import headers resolve 5,732 source files. All 5,769 tracked source/configuration/freeze/checker hashes match before and after, and the final source hash matches the author freeze. There are no forbidden tokens or unresolved imports. The terminal machine-readable record is `evidence/verification.json`; the exact queries are in `evidence/AxiomAudit.lean`.

This is an exhaustive actual-frontier case split. It does not itself assemble a global collar, prove ambient standard position, identify a Kirby framing, or complete the original theorem.

Reproduce from the workspace root with `python3 research/dumbbell_boundary_cover_peer_review/verify.py`.
