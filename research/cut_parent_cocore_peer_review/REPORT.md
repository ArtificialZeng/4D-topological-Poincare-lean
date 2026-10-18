# Independent review: complete cut co-core sphere coordinates

**PASS.** Reviewer: `cell_stretching`; author: `supported_avoidance`. The complete final source and all 23 public declarations were independently reviewed and checked with official Lean 4.35.0. No author, canonical, reference, or configuration source was edited.

The reviewed source is `research/cut_parent_cocore/CutCocoreCoordinates.lean`, SHA-256 `ab48147e5a412446df3ef615e3e99fd250c367665bc0ed92628db49e11d2b523`. It imports only canonical modules, including `Poincare4D.CutParentBall`. The pre-read research-import candidate and the final canonical-import source have the same complete mathematical body, SHA-256 `654deea53e05055b4ebfe15d4d6200ea13c6e7daf40ae96205c126649074b98e`. This equality is checked by the peer verifier, not merely accepted from the author's manifest.

## Mathematical findings

The co-core domain is the actual complete product `Icc (-3) 3 × closedBall (0:ℂ) (1/8)`. Its two copies are those already constructed in `CutParent.CutSpace`; the source does not select smaller interior pieces or assume standard feet.

`radialTime_one_of_cut` proves the needed roof-endpoint statement from the real geometry. For the half based at `+1`, reaching the imaginary cut line forces the ray's real component to be negative; the roof endpoint's half-plane condition then forces the same radial scale. The half based at `-1` has the reversed real inequalities and the same conclusion. Since the actual roof is strictly beyond the inner port, equality of scales implies time exactly one. There is no unproved assumption that every outer boundary ray lies on this particular cut face: only the implication for points with actual real part zero is used.

`halfInverse_cocore` recovers the whole normal coordinate unchanged, time one, and the actual direction

```text
(portRadius / ‖I*y - center b‖) • (I*y - center b).
```

This direction is independent of the normal parameter. Its denominator is nonzero because the imaginary cut line stays at distance at least one from either port center. The full parameter includes both height endpoints and every point of the closed normal disk.

`cutCocore_cross_coordinates` and `crossCocore` track these same copies through the existing whole-space crossing homeomorphism. The first long coordinate has norm one; the second copy uses exactly the original signed swap. The cross gauge is consequently one, including the normal-disk edge, so every point lies in the actual ambient frontier of the extended closed crossing. The signed swap preserves the sum of squared physical norms, giving the literal Euclidean norm

```text
‖coordinates (crossCocore negative b (y,w))‖ = sqrt (1 + ‖w‖²).
```

`ballCocore_formula` and `ballCocore_formula_sqrt` apply the previously proved boundary formula for **the same** `CutParentBall.homeomorph` and **the same** `ballCocore`; they do not choose a second ball identification to force agreement. Thus the denominator is positive for every parameter, and `ballCocore_mem_sphere` places the entire product in the unit sphere in genuine Euclidean four-space. `sphereCocore` is the continuous restriction of that map, and its closed embedding and the disjointness of the two complete images follow from the existing actual ball co-core embeddings. The proof has both plumbing signs and both Boolean copy labels as unrestricted arguments.

No mathematical blocker or source repair was found. The result provides exact placement data and disjoint closed embeddings in the same three-sphere. It does **not** identify these products with an independently specified standard pair of feet, straighten the full cut generator relative to the boundary, compare a preferred normal gauge, prove Kirby zero framing, construct an ambient isotopy, or establish Casson-handle standardness.

## Fresh official verification

The final peer gate was started only after both prerequisites were actually recorded: canonical **441 / 7,441** unified verification PASS and the author's frozen **1 / 23** gate PASS. Reproduce from the workspace root:

```text
python3 research/cut_parent_cocore_peer_review/verify.py
```

The checker compiles the complete author source to this review's own `objects/CutCocoreCoordinates.olean` and then checks all 23 public declarations through that fresh object. It does not import the author's object. The source compilation has empty diagnostics; all queries succeed without warnings and report only `propext`, `Classical.choice`, and `Quot.sound`. The independent declaration scan matches the frozen author's full list. No forbidden tokens or unresolved imports were found.

The actual recursively resolved import-header closure has **5,040 source files**, with hidden package directories excluded. The before/after record covers **5,082** source/configuration/manifest/checker hashes; all are unchanged and the final source freeze matches. The official compiler is Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

`evidence/verification.json` records the commands and final PASS. `evidence/AxiomAudit.lean`, the complete logs, environment, declaration list, before/after hashes, and fresh object hash make the result reproducible. `semantic-read-hashes.json`, `pre-read-source-hashes.json`, and `pre-read-proof-body.sha256` record the complete-source semantic reading and the import-only comparison.
