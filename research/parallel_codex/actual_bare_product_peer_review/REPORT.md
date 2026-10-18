# Independent review: unmarked product to actual end matching

**FINAL PASS — two fresh complete sources / all four public declarations.** The whole two files, both private helpers, author HANDOFF/PROGRESS and final evidence were read. No mathematical or interface defect was found in the frozen batch.

## Frozen scope

| Source | SHA-256 | Public / private |
|---|---|---:|
| `proper_recognition/round5/BoundaryEndAdapter.lean` | `95e7dfd586153cffbb0b0b3457d17e06b764e811a883faee6d02f22f95e86c67` | 3 / 2 |
| `proper_recognition/round5/ActualBareProductConsumer.lean` | `fb81b242d5f5e1a62d884d11f283b3883583d7a7c8254b10036f9d0ed4f23e75` | 1 / 0 |

The four public results, in namespace `Poincare4D.ActualProductConsumer`, are `capped_homeomorph_boundary`, `capped_homeomorph_end_permutation`, `endRespectingProduct_of_unmarked`, and `poincare_of_actual_smoothing_and_bare_proper_product`.

## Boundary and end-matching proof

The private `boundary_iff_homeomorph` (`BoundaryEndAdapter.lean:15`) compares a target chart c with the actual composite `e.toOpenPartialHomeomorph.trans c`. The source point and its image lie in the respective chart sources. The native any-chart boundary characterization identifies both boundary predicates with the same model-boundary condition at the same chart value. This is valid for the arbitrary topological homeomorphism e; no differentiability of e is assumed. The required local `HasInvarianceOfDomain` instance is derived from the already proved finite-dimensional real normed-space invariance-of-domain theorem. The reference implementation used for that input was also read. In particular the product norm does not silently acquire an inner-product-space assumption.

`capped_homeomorph_boundary` (`:53`) proves both inclusions of the actual boundary-image equality, using the inverse e for the reverse inclusion. It then computes the source boundary through the reviewed inherited capped atlas and the target boundary through the native product/interval boundary lemmas. The result is exactly the union of the two full product faces. This is an ambient topological boundary argument, not a setwise end correspondence assumed as input.

The private preconnectedness helper (`:35`) correctly forces a preconnected subset of the union of two disjoint closed sets to lie entirely in one. `capped_homeomorph_end_permutation` (`:81`) applies it to the continuous images of the actual P and U ends. Connectedness alone is used **only** to put each image into one face. Surjectivity onto an **entire** face is then separately proved from the complete boundary-image equality. Nonemptiness of the two product faces excludes placing both images in the same face. The two remaining cases give the displayed full range equalities in one order or the other. Neither a connectedness-to-surjectivity shortcut nor an unproved connected-component classification occurs.

`endRespectingProduct_of_unmarked` (`:146`) retains e in the correctly ordered case and otherwise composes it with the actual product homeomorphism `id × unitInterval.symmHomeomorph`. The two image calculations explicitly exchange heights zero and one. Thus an arbitrary unmarked product homeomorphism genuinely supplies the previous batch's **setwise** end-respecting product under the stated connectedness assumptions. No pointwise boundary parametrization or orientation constraint is added or concluded.

## Actual conditional endpoint

`ActualBareProductConsumer.lean:22` obtains U and the **same actual W** from `exists_actual_W_package h p`. The remaining product input returns only `Nonempty (W ≃ₜ P × I)`; it has no end-matching hypothesis or output clause. All its structural premises are supplied as before: actual proper end equivalences with whole-cylinder inverse homotopies, W's SC/SCI and second countability, native exact boundary/disjointness/empty-side/model dimension, and the induced smooth structures under the explicitly chosen compatible puncture atlas.

The new adapter's connectedness premises are derived, not assumed geometrically: P is connected by canonical puncture contractibility, and U by its already constructed Euclidean homeomorphism. The proof applies the new adapter, restricts at the actual top end using the accepted `capToBaseOfProduct`, obtains `P ≃ U ≃ Euclidean4`, and invokes the existing compactification endpoint.

This **closes the previous unmarked-to-setwise-end-matching adapter gap** for this actual construction. The two openly unproved inputs are still compatible smoothing of the puncture on its existing topology and the bare proper five-dimensional product theorem. The batch proves neither of those inputs, nor Casson standardness, DET, or the unconditional original Poincare theorem. No inference from an unmarked product remains hidden in the conditional consumer.

## Independent kernel and provenance

`verify.py` completed in execution session **29231**, exit **0**. The final machine result is `evidence/verification.json`.

- Both new files were rebuilt in dependency order from an initially empty `evidence/objects/` with official Lean 4.35.0. Both complete source logs have zero diagnostic bytes and zero warnings.
- All four public declarations were individually queried, each using exactly `propext`, `Classical.choice`, and `Quot.sound`. The two private helpers were read in full and are checked by the complete source compilation.
- All author research prefixes were removed. In particular **both author round-four objects were replaced** by the accepted independent outputs in `actual_product_consumer_peer_review/evidence/objects/`. No fallback for either new round-five module exists in the permitted path.
- Exactly **22** selected research prerequisite objects come from this reviewer's successful independent checks: the previous twenty plus the two round-four modules. Their exact frozen source hashes, successful output commands, current object hashes and evidence paths are recorded in `freeze-input.json`. No old source was rebuilt or counted as new review scope.
- Actual recursive import resolution includes **6023 source headers** and **6021 reused objects**, all individually recorded. No missing objects, unresolved imports, forbidden proof tokens or new-source object fallbacks were found.
- **12112** source/object/configuration/toolchain/control hashes match before and after, and all twenty-two predecessor source hashes and both new frozen hashes remain exact. See `inventory.json`, `resolved-header-sources.json`, `cache-reuse.json`, `environment.json`, the paired hash files, all logs and `axioms-by-declaration.json`.

All writes were confined to this peer-review directory. No author source/evidence, old frozen proof, canonical or reference source, package configuration, or other branch was edited. No agent was spawned.
