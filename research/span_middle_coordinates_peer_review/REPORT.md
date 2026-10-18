# Independent review: actual Span middle coordinates

Verdict: **PASS**, no defect found. Reviewer `geometry_replacement`, independent of author `root`. The final frozen proof source was read completely. The separately reviewed base sources were reread as dependencies and freshly recompiled again for this gate. No frozen author/canonical source, author object, or earlier evidence was edited.

## Frozen source and scope

`research/span_middle_coordinates/SpanMiddleCoordinates.lean` has SHA-256 `80b10a478e5b1e661c504ae1600b3e0d503c20d5b584f6945ed28aaa041b2727`, with **24** public declarations. The two raw dependency sources are the final frozen `AdjunctionAway.lean` and `SpanHeightCover.lean`; their existing 53-declaration review is separate and is not counted as 24 new declarations.

The result proves an actual open embedding of `A × MiddleTime` into the literal double mapping cylinder, with image exactly the intersection of the two height regions, and the resulting actual homeomorphism of that entire overlap. It assumes continuity of the two attaching maps and the displayed topological-space structures. Neither map is assumed injective. It does not supply a desired overlap homeomorphism, atlas, generation assertion, or connectivity field as input.

## Semantic review

`MiddleTime` is the actual open subspace of the unit interval defined by `1/3 < t < 2/3`. Its path connectivity is derived from the nonempty convex real interval and the actual subtype-coordinate pullback; its containment in the unit interval follows from these exact inequalities. There is no replacement of a weak topology or an unproved parameter identification.

The inner mapping cylinder attaches the bottom zero section. Its image is proved equal to the second-coordinate-zero set and hence closed. Every middle-cylinder point misses that image by its strictly positive time. The already independently proved `Away.isOpenEmbedding_cellAwayMap` therefore gives a genuine open embedding of the full middle parameter space into the inner quotient, without any injectivity premise on its other attaching map.

The middle map then lies in the low mapping-cylinder region because `t < 2/3`. Composition with the previously proved low-region open embedding gives an actual open embedding into the outer Span quotient. Both seam exclusions are thus justified separately: the lower bottom seam by positive time, and the outer parent seam by time less than `2/3 < 1`.

`range_middleMap` proves the complete image equality by induction through both actual quotient presentations. The child-original representatives have height zero and cannot satisfy the parent-region inequality; the parent representatives have height one and cannot satisfy the child-region inequality. Every remaining representative is an actual cylinder point with exactly the two strict middle-time bounds. Consequently no overlap component or quotient fiber is omitted.

The homeomorphism is obtained from the genuine bijective open embedding onto this whole subspace. Its forward value is the actual cylinder representative, as recorded by `middleHomeomorph_apply`. If `A` is path connected, the actual product with `MiddleTime` is path connected and this proved homeomorphism transfers that property to the actual overlap. No connectedness of a disjoint Sigma of attaching components is asserted; indexed components still require the separate star decomposition.

## Fresh independent gate

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The two raw base dependency files and the final middle source were recompiled in order to this peer directory's own fresh objects, with no author object reused. All three complete-source logs are empty: zero diagnostics and zero warnings.

All 24 public declarations, including the named `middleTimePathConnected` instance, were independently extracted with leading whitespace accepted, matched against the author's declaration list, and queried against the fresh objects. Only `propext`, `Classical.choice`, and `Quot.sound` occur. There are no forbidden proof tokens or unresolved imports.

Actual import-header traversal resolved **4101** Lean source files. With package/configuration/provenance records, **4142** hashes were unchanged before and after. The final proof SHA matches the freeze. The verifier dynamically counts three fresh source runs plus the audit; it does not copy the author's earlier stale run-count metadata. The final successful author gate was required before this review began. The earlier author metadata-only failed run remains separate historical evidence.

Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, `evidence/declarations.json`, `evidence/environment.json`, all complete-source logs, `evidence/all-public-axioms.log`, `evidence/fresh-object-hashes.json`, and before/after hash manifests. Replay from the workspace root: `python3 research/span_middle_coordinates_peer_review/verify.py`.
