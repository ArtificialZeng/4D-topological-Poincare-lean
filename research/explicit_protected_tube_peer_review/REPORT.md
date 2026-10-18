# Independent review: protected literal-coordinate tube

Verdict: **PASS**, no defect found. Reviewer `geometry_replacement`, independent of author `supported_avoidance`. The final complete source was read; no author source/object, canonical source, previous evidence, or delivered archive was edited.

The frozen source is `research/explicit_protected_tube/ExplicitProtectedTube.lean`, SHA-256 `2784b32c992c8dcb3017772096e767fa6f8788f21dc9c73542e4db6ab652fc73`, with **29** public declarations. The final author gate and manifest were checked before this independent run. The previously reviewed literal periodic tube and the actual geometric core-circle/outer-collar separation proof were also inspected; their identities are recorded in `semantic-read-hashes.json`.

## Semantic findings

The separation theorem is genuinely uniform on the whole closed normal disk. The complete retained collar has closed range by its actual closed embedding. Its complement pulls back to an open set under the literal explicit tube map. The entire central circle lies in this open set by the actual geometric separation theorem: local representatives miss the collar's branch, and outside representatives satisfy the proved base-norm bound. This use of the old `BoundaryProtectedTube` module depends only on the actual central-circle separation result, not on the unspecified whole-map coordinates of its older chosen tube.

Compactness of the circle and singleton normal zero, followed by the actual product tube lemma, gives one normal neighborhood valid for every circle point. A smaller positive radius is chosen inside this neighborhood and below half the explicit tube radius. The metric argument uses norm less than or equal to the new radius and a strict margin to the neighborhood radius, so it includes every point of the closed normal boundary. It is not merely a center or open-disk avoidance claim.

The new tube map is the literal restriction along `Set.inclusion` of the already explicit map. Only the smaller radius is chosen; no map is chosen from an existential embedding specification. The complete `periodicFamily(Re w, Im w)` equation is retained on every closed-disk point, and the center stays pointwise equal to the same actual central circle. There is no rotation or new parameterization hidden in the radius restriction.

The closed-tube embedding follows from the old explicit tube's injectivity and compactness. Its map into the whole plumbing is a genuine closed embedding through the proved closed boundary inclusion. For the open normal-disk interior, the smaller-to-larger ball inclusion is a true open embedding in the ball subspace topologies, and composition gives an open embedding into the boundary space. This does not assert that the three-dimensional solid-torus image is open in the four-dimensional whole plumbing.

Every point of the new closed tube misses the entire retained compact collar. All fixed-normal push-offs inherit this avoidance. For a nonzero normal value, avoidance of the entire central periodic circle follows from the tube's injectivity and exact zero-center equation. The statements retain both sign choices and the original complete circle/normal parameters.

## Scope

The batch proves a protected explicit product tube with closed/open embeddings, literal full normal coordinates, whole closed-tube separation from the retained collar, and the displayed constant-normal push-offs. It does not identify this tube with an older chosen tube up to isotopy or framing, calculate a preferred self-linking/rotation correction, prove zero framing, or update old attachments to use it. Avoidance of its central periodic circle is not an assertion about avoiding every immersed plumbing core.

## Fresh independent gate

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The full frozen source was independently recompiled into this peer directory's own fresh object. No author object was used. The complete-source log is empty: zero diagnostics and zero warnings.

All **29** public declarations were independently enumerated with leading whitespace accepted, matched against the author's list, and queried against the fresh object. Only `propext`, `Classical.choice`, and `Quot.sound` occur. No forbidden proof token or unresolved import occurred.

Actual recursive import-header traversal resolved **4989** Lean source files. With package/configuration/provenance records, **5028** hashes remained identical before and after. The final source SHA matches its freeze. The independent object hash is recorded separately.

Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, `evidence/declarations.json`, `evidence/environment.json`, `evidence/ExplicitProtectedTube.log`, `evidence/all-public-axioms.log`, `evidence/fresh-object-hashes.json`, and before/after source hashes. Replay from the workspace root: `python3 research/explicit_protected_tube_peer_review/verify.py`.
