# Independent review: the actual global inward collar

**PASS.** Reviewer: `geometry_replacement`. The complete frozen source, the actual canonical dumbbell boundary parameterization and interior/frontier identification, and the referenced annulus homeomorphism were read. No mathematical defect or required repair was found; no author, canonical, reference or configuration file was edited.

Reviewed source: `research/dumbbell_inner_collar/DumbbellInnerCollar.lean`, SHA256 `9ac7bd5bd0bd40a74ffcc464b4937d296e5dfd46faa9ad61c8a72763bffeebe6`.

## Actual map and contract

The map is the same original sphere-ball parameterization applied to `(1-t) • b`, with `b` on the Euclidean unit S2 and `0 <= t <= 1/2`. The time-to-radius homeomorphism is explicitly `t -> 1-t`, with inverse `r -> 1-r`. The imported genuine annulus homeomorphism supplies complete injectivity and both inverse identities; its radius is bounded below by one half, so radial recovery never divides by zero. Continuity and compact-source injectivity produce the actual closed embedding.

At time zero the map is exactly the original `sphereBoundary`, not a newly selected sphere marking. Its image is in the actual complete `sphereBall` range. The existing actual ambient interior/frontier recognition gives boundary membership iff `t=0` and ambient interior membership iff `t>0` for every parameter.

The initial-strip proof is stronger than openness in its own image: in the entire original closed-ball parameter space its image is exactly the norm band `norm x > 1/2`, which is relatively open and contains every marked boundary point. The same actual ball-range homeomorphism transports this open set into the full actual dumbbell ball. No exterior collar or global bicollar premise is introduced.

## Independent verification

The whole source was freshly compiled with official Lean 4.35.0 into this review directory's independent `objects/`, with exit zero and an empty diagnostic log. All 26 public declarations, including abbreviations and definitions, were independently enumerated and queried. The combined axiom set is only `propext`, `Classical.choice`, and `Quot.sound`.

All 5,729 actual recursive import-header source hashes and the additional configuration/freeze/checker records (5,766 total) remain unchanged before and after. The author source hash matches its final freeze, and forbidden-token and unresolved-import checks are empty. See `evidence/verification.json` and `evidence/AxiomAudit.lean`.

This is a genuine global inward collar of the actual marked ball. It supplies no exterior half-collar, no ambient standardness or Kirby framing comparison, and does not complete the original theorem.

Reproduce from the workspace root with `python3 research/dumbbell_inner_collar_peer_review/verify.py`.
