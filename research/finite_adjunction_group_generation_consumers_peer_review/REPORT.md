# Independent review: actual finite-adjunction loop-map generation

Verdict: **PASS**, no defect found. Reviewer `geometry_replacement`, independent of author `cell_stretching`. The three final proof sources were read completely, including the last Type-0/explicit-continuous-map elaboration correction. All final identities match the author's frozen manifest. No author source/object, canonical source, earlier evidence, or delivered archive was edited.

## Source identities

| Source | SHA-256 | Public declarations |
| --- | --- | ---: |
| `SpanLoopTriviality.lean` | `d41e487079a05ec250cccb400deca4c1b8bcc54b39c89a3b173d2bca916916c1` | 5 |
| `IndexedSpanLoopTriviality.lean` | `f54bd61d81e8531490347cace5a5fc70fdee557fb66731d083e8accb7362a88a` | 2 |
| `FiniteAdjunctionGroupGeneration.lean` | `189e8e8facd797bec8f74f0bd166ae2315d4a621bd4fdf986961b40aeecc8a5a` | 6 |

The eight frozen raw prerequisites were also inspected at their relevant full-map/cover interfaces and recompiled freshly in this review. The actual child-family mapping-cylinder absorption and ordinary-attachment comparison implementations were read. The reviewed identities, including the actual indexed stars and middle overlaps, are in `semantic-read-hashes.json`.

## Semantic findings

**The actual homotopies transfer loop-map triviality in the correct direction.** `killsPi1_parentRegion` and `killsPi1_childRegion` postcompose the actual ambient height-region homotopies with the displayed target map. The endpoint maps are the actual parent/child inclusions followed by the proved retractions. Precomposition of piecewise loop triviality and free-homotopy invariance then prove triviality of the actual region restrictions. No stationary basepoint or nonexistent joint choice of paths is assumed. The auxiliary path-connectivity transfer uses a genuine homotopy equivalence's inverse homotopy to join points.

The binary Span result uses the real open height regions and their actual full cover. Its displayed overlap hypothesis is eliminated in `killsPi1_span` by the proved whole middle-cylinder homeomorphism and path connectivity of the actual parameter space. It is not accepted as a field of the Span. The homeomorphism-precomposition helper legitimately removes the homeomorphism by composing with its actual inverse and checking equality of the composite target maps.

**Finite indexed generation uses actual disjoint stars.** A star's entire source is continuously included into the whole low region, using the proved subset relation. Therefore the low-region loop-map result restricts to that star, without inventing a new retract. Whole-child triviality is obtained from the individual component maps by the proved fact that a loop in a Sigma factors through one component; it does not require the Sigma connected. The parent region and every individual star are path connected through their actual proved homotopy equivalences, and each parent/star intersection is path connected through the actual component middle-cylinder homeomorphism. The exact open-cover, disjointness, and full-coverage theorems supply every geometric input to the finite-star Van Kampen result. None is a new desired-generation hypothesis.

**The ordinary finite-family theorem uses the actual collared quotient.** Each actual `OuterTorus n` is path connected by its real coordinate homeomorphism to a circle times a closed disk; the disk's path connectivity is proved from convexity. Counts may be zero. The literal parent marking on the whole trace is a continuous map with the original values. The canonical finite-child absorption supplies a genuine homeomorphism from the actual whole-child mapping cylinder to the disjoint union of children, fixed on the actual free-end marking. The canonical comparison therefore gives a genuine homeomorphism from the associated Span to the literal ordinary family adjunction.

The comparison is the identity on the parent branch, exactly as needed. On the original child branch it is the child inclusion composed with `absorptionOriginal`, which is correctly retained rather than falsely replaced by identity. Since triviality of the whole-child map is preserved by precomposition, this exact formula suffices. After proving triviality on the Span by the actual indexed theorem, precomposition with the genuine comparison homeomorphism is removed. No injectivity, disjointness, or Hausdorff hypothesis on the parent attaching maps is silently used or needed in this collared-child construction.

The final ordinary theorem is deliberately stated for Type-0 spaces, matching the actual finite branching stages. The binary/indexed Span statements retain their displayed same-universe generality. The proof includes an empty finite child index: the actual parent star then covers the whole Span and the ordinary zero-family comparison remains valid. It never assumes the empty or disconnected child Sigma path connected.

## Scope

This batch genuinely proves that a map from an actual collared finite-child ordinary adjunction induces the zero pi1 map when its actual parent and individual-child restrictions do. The geometric cover and comparison are derived from the actual maps and collars, rather than supplied as generation, atlas, freeness, or connected-frontier fields. It does not itself assert simple connectivity of a particular branching tower; the actual stage induction must instantiate the piece restrictions using its previously proved node fillings and preceding-stage statement. It does not prove whole-map nullity, higher compact-map nullity, framing, Casson standardness, or the final Poincare theorem.

## Fresh independent gate

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. All eight raw prerequisite sources and all three final consumer sources were recompiled in dependency order to this review directory's own fresh objects. No author or previous peer object was reused. Every one of the eleven complete-source logs is empty: zero diagnostics and zero warnings.

All **13** public declarations (5 + 2 + 6), including the named `outerTorusPathConnected` instance and indented declarations, were independently enumerated, matched with the author's complete manifest, and queried against the fresh objects. Only `propext`, `Classical.choice`, and `Quot.sound` occur. There are no forbidden proof tokens or unresolved imports.

Actual recursive import-header traversal resolved **5169** Lean source files. Together with package/configuration/provenance records, **5214** hashes stayed identical before and after. All three frozen source SHAs and all eight frozen raw prerequisite SHAs match. The author final gate was required before this independent run. Independent object hashes are recorded separately.

Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, `evidence/declarations.json`, `evidence/environment.json`, all eleven complete-source logs, `evidence/all-public-axioms.log`, `evidence/fresh-object-hashes.json`, and before/after hash manifests. Replay from the workspace root: `python3 research/finite_adjunction_group_generation_consumers_peer_review/verify.py`.
