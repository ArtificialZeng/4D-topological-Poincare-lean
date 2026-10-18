# Independent review: actual W package and conditional product consumer

**FINAL PASS — two fresh complete sources / all six public declarations.** No mathematical or interface defect was found in this frozen batch. This is an independent review of the two round-four sources, with the twenty previously independently reviewed research prerequisites reused as prerequisites rather than reviewed or rebuilt again.

## Frozen scope

| Source | SHA-256 | Public declarations |
|---|---|---:|
| `proper_recognition/round4/ActualWPackage.lean` | `ab0dbd969f24d9d7f3a96b7ab41d0b7fc18772cccc7c0844fb77dfb4814ac59c` | 3 |
| `proper_recognition/round4/ActualProductConsumer.lean` | `75b80dbb55445b212942e877a64735a18c584ce9ba0e0d8390739f24ea48a160` | 3 |

The entire source of both files, the author `HANDOFF.md`, `PROGRESS.json`, freeze, and author final verification were read. There are no private helpers in these two files. The six declarations are `CappedEndEquivalences`, `capHomeomorph`, `exists_actual_W_package`, `EndRespectingProduct`, `capToBaseOfProduct`, and `poincare_of_actual_smoothing_and_proper_product`, all in namespace `Poincare4D.ActualProductConsumer`.

## Mathematical checks

`ActualWPackage.lean:41` calls the actual round-three capped-cobordism theorem once and retains its very same open cap U, literal `W = CappedCylinder U`, closed embedded D4 and whole-interior image equality. Repackaging U as an `Opens` does not change its subset or topology. The only geometric inputs are the original topological/T2/charted M, `h : M ≃ₕ Sphere4`, and specified p. No Euclidean cap or W property is added as a hypothesis.

The cap homeomorphism (`:33`) genuinely composes the supplied actual partial chart's source/target identifications with the native open-unit-ball homeomorphism. The bottom inverse r and bottom inclusion define `W ≃ₕ P`, using the W-side R as its left inverse and P-side L as its right inverse (`:57`). Contractibility transfers from the canonical puncture result, and native simple connectivity follows. The SCI transport (`:65`) has the correct direction: X=W, Y=P, f=r, g=bottom and H=R, so `g ∘ f ~ id W`. Properness of both maps and the **whole** W-side cylinder is supplied to the already reviewed domination theorem. It is not deduced from slice-wise properness. Both end inverse packages, with all four whole-cylinder proper homotopies, are retained unchanged. `CappedEndEquivalences` abbreviates that actual output; it supplies no new geometric premise to the package theorem.

`ActualProductConsumer.lean:25` explicitly defines a product homeomorphism taking the two actual end images **setwise** to the two product faces. It imposes no pointwise end parametrization. `capToBaseOfProduct` (`:33`) uses the explicit top-end equality, the actual top inclusion's embedding, homeomorphism on its image, and the explicit height-one slice to obtain `U ≃ₜ P`. It does not restrict an arbitrary unmarked total-space homeomorphism to an end. Only the top equality is needed in this restriction; including both equalities in `EndRespectingProduct` is a stronger and transparent input contract, not an erroneous inference.

The final theorem (`:60`) has two openly stated remaining inputs: a chosen compatible smooth puncture atlas on the **same existing topology**, and an end-respecting proper-product function. It installs that atlas, the induced open-subspace atlas on U, and the already reviewed inherited capped atlas on the same W. Smoothness of U/W, second countability of W, SC/SCI, proper end equivalences, the native two-end boundary equality, disjointness, empty side boundary, and real model dimension five are genuinely supplied from proved results. An arbitrary original topological atlas is not asserted smooth. The final `P ≃ U ≃ Euclidean4` composition and existing puncture compactification endpoint have the correct directions.

No smoothing existence or proper product is proved in this batch. No implication from an **unmarked** product to the displayed end-respecting specification is asserted. No deep proper h-cobordism theorem, Casson standardness, DET, or unconditional original Poincare endpoint is obtained here. The statement is a valid conditional actual consumer with the missing inputs exposed. This review did not inspect the separate live round-five adapter.

## Independent kernel, axioms and provenance

`python3 research/parallel_codex/actual_product_consumer_peer_review/verify.py` completed in execution session **27719**, exit **0**. See `evidence/verification.json`, `inventory.json`, `AxiomAudit.lean`, all three logs, and `axioms-by-declaration.json`.

- The two new sources were rebuilt in dependency order from an initially empty `evidence/objects/`, using official Lean 4.35.0. Both whole-source logs have zero bytes and zero warnings.
- All six public declarations were individually queried. Every result uses exactly `propext`, `Classical.choice`, and `Quot.sound`.
- All author research prefixes, including the author round-four object directory, were removed. No object fallback for either new module exists in the permitted prefix. All research objects selected by the recursive closure are precisely the twenty objects from this reviewer's successful earlier reviews: core 2, core-relative 3, proper-equivalence 6, capped-boundary 4, actual proper-cobordism 4, and proper-end-transport 1.
- Their successful build commands and current source hashes were checked against the corresponding independent records. `evidence/freeze-input.json` records the exact twenty sources, objects, object hashes and evidence paths. `cache-reuse.json` records every selected reused object, not merely path prefixes.
- The actual recursive closure resolves **5927 source headers** and selects **5925 reused objects**. These reused objects were not rebuilt. No unresolved imports, missing objects, forbidden proof tokens or new-module fallbacks were found.
- **11917** tracked source/object/configuration/toolchain/control hashes match before and after. The two frozen new hashes and the twenty independently reviewed predecessor source hashes also match throughout. Exact paths are in `resolved-header-sources.json`, `cache-reuse.json`, `environment.json`, and the paired hash records.

All writes were confined to this peer-review directory. No author proof, author evidence, canonical or reference source, package configuration, or live round-five source was modified. No agent was spawned.
