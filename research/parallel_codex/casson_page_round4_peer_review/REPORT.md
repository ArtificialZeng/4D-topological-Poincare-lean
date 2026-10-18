# Independent review: actual global page quotient, Casson round four

**FINAL PASS — six fresh complete sources / all 31 public declarations.** All six sources, all 47 private definitions/proofs, and the author HANDOFF, PROGRESS, FREEZE and final verification were read. No mathematical defect or hidden page-existence premise was found in the frozen statements. The scope is the **single-kink `Fin 1` parent**, for either sign, not arbitrary finite kink count.

## Frozen inventory

| Source | Public | Private | SHA-256 |
|---|---:|---:|---|
| `ActualBoundaryShrink.lean` | 1 | 5 | `748bc3f90442ac30d576a51eaf98eea279df7b433e2f5d32e6ff21a8511f4feb` |
| `ActualPageStrip.lean` | 1 | 2 | `e6cbf3a652526e20b87fefcf5ea0ce8e82ef92756d4ad16155f315b41c42eab2` |
| `ActualOutsideCorrection.lean` | 3 | 20 | `afad124e893a3bfe371f8a56248b9b13785059749fb73f3b38b20ba1de1d259c` |
| `ActualOutsidePage.lean` | 7 | 7 | `2aa216f2daa1421fc0c7028e1b555641b263d84c09d06eebad080f7b07373cff` |
| `ActualLocalPage.lean` | 17 | 12 | `42e8e10e921ca8a84ca85f3fd5e9ee338b8a8357201531d1c8dc47f4deaf19de` |
| `ActualParentPage.lean` | 2 | 1 | `7df67a9baecd072fff30eb3d82a7678e4e642c2689d03082cce9ae65b90cda80` |

All are in the frozen author `casson_relative/round4/` directory. `evidence/inventory.json` lists every qualified declaration, including public abbreviations and definitions, with its location. The independently parsed list agrees exactly with the author's 31-query inventory.

## Supported boundary shrink and actual planar strip

`ActualBoundaryShrink.lean:119` constructs a homeomorphism of the **same physical parent boundary**. Its plane homeomorphism scales every point of the closed radius-r transverse disk by d/r, not just the core or a smaller open disk. It is exactly identity at and beyond the protected radius R. The proof of closed-ball invariance uses the actual plane homeomorphism's injectivity and inverse, so restriction is a genuine homeomorphism of the whole protected disk.

Extension by identity is justified at the full frontier of the actual protected tube image. If a frontier point had normal norm strictly below R, the already proved open interior-tube embedding would put it in the image's interior, a contradiction. Consequently the transverse map fixes every such frontier point. The returned whole-tube formula quantifies every longitude and every closed disk point, including the normal edge. The returned fixing condition also covers the entire existing retained outer collar. No extension across a filled parent or new smaller-radius Filled quotient is assumed.

`ActualPageStrip.lean:40` derives the narrow closed planar strip from the literal Bezier gamma, its actual planar inverse charts at all core times, and compact-core uniform injectivity. Both endpoint faces are included. A tube-lemma argument supplies upper-half-plane membership, and the existing gamma estimates give the actual holed-base membership and strict avoidance of both ports at interior times. No planar embedding is inferred just from a projected three-dimensional tube embedding, and no desired closed-strip embedding is supplied as an input to the final consumer.

## Global outside phase field

The real correction in `ActualOutsideCorrection.lean:301` is genuinely constructed on the **whole actual outside base**. The compact data source is the disjoint union of both entire port circles and the entire closed strip. Before applying Tietze, the proof establishes continuity on all three pieces and complete compatibility on every fiber of the actual base map.

In particular the two port circles are disjoint; the strip can meet each only at its corresponding full endpoint face; and the strip itself is injective. The negative-hole correction is `epsilon * (pi + arg(1-z))`. Its argument lies in the right half-plane on that entire hole, so no principal-argument jump is ignored. Along the upper strip, the corresponding argument identities at both endpoints are proved using the actual positive imaginary part and the strict width bound. The factors-through proof explicitly covers both orders of every circle/strip cross case.

The compact data map is a genuine quotient onto its closed image. The compatible real function descends to that image and Tietze extends it to the whole base. The subsequent circle-valued field (`ActualOutsidePage.lean:42`) is an exponential correction times the product of the two actual nonzero hole phases, with the correct sign-dependent inverse. It is continuous and nonvanishing by construction. `field_inner` proves both entire port-circle equations; `field_strip` proves the whole closed real strip equation. `exists_actual_outside_page` consumes the previously constructed strip and real extension to discharge these hypotheses. Its graph is an actual closed embedding into the physical quotient boundary, by the original outside inclusion's injectivity and the fixed normal norm.

No nonzero-field, page-existence, or desired phase-extension conclusion is a hypothesis of that endpoint. The helper statements parametrized by a field and matching equations are honest intermediate interfaces; the final construction supplies their data.

## Whole local annulus and complete quotient fibers

The local piece is the full compact annulus `Icc (-gap) gap × Circle`, mapped by the actual physical radius functions and `normalPhase`. Its injectivity (`ActualLocalPage.lean:77`) recovers the radial parameter from the difference of the two physical norms, then recovers the whole circle parameter from the nonzero first radius. `local_real_strip` checks the full actual physical relation `beta + epsilon * alpha = phaseConstant`, rather than a core-only equality.

Both seam lemmas (`:190`, `:213`) are equations on complete circles. The second explicitly uses the true signed swap, including conjugation for a negative kink. The auxiliary `rightPhase` involution gives exactly the correct page-port parametrization in each sign; the entire port circle is covered by `basePoint_surjective`.

The decisive cross-fiber result (`:279`) starts with equality of a local-page point and an outside-graph point in the **original plumbing quotient**. The actual adjunction's local/outside fiber theorem recovers an original port parameter. Projection recovers the outside base, while the proved whole seam formula plus injectivity of the local page recovers the entire annulus parameter. Thus all such equalities, including both full port circles and all edge cases, are exactly the declared page seams. Conversely each declared seam has the proved physical equality. No cross-fiber classification is assumed as a field.

`PageDomain` (`:265`) is the explicit adjunction of this local annulus and the actual outside base. `pageHomeomorph` (`:311`) applies the adjunction-of-fibers theorem only after proving both same-piece injectivities and the full cross-fiber equivalence. The compact sum surjects continuously onto its image, providing the required quotient map. `pageEmbedding_isClosedEmbedding` and `range_pageEmbedding` then prove an actual closed embedding and the exact union of the two **whole page pieces**. This exact piece-union equality is distinct from the still-unproved page/tube intersection equality.

## Consumption of the original finite real annulus

`ActualParentPage.lean:18` uses the actual periodic circle pasting and its complete local/outside ranges to cover every longitude of the narrow real strip. `exists_actual_parent_page` (`:62`) constructs `E = H.symm ∘ pageEmbedding`. For each original u in the **closed** interval [-r,r], it chooses `(d/r)u` in [-d,d] and invokes the supported homeomorphism's exact formula on that original closed transverse disk point. Injectivity of H then proves containment of the **original** radius-r tube point in range E, including u=±r.

The final `exists_finite_parent_page` (`:115`) transports this closed embedding through the existing whole-parent homeomorphism to `FiniteKinkPlumbing.Space sign`. It proves that every page point lands in the physical single-parent boundary under that same comparison. The final tube membership proof explicitly consumes `CoreFramedTubeBridge.SingleKink.homeomorph_tube` on the same complete original parameter. Its conclusion is about `ExplicitFiniteGeneratorTubes.tube sign 0`, not an older chosen tube, an arbitrarily reparametrized longitude, or a silently replaced Filled model. This final theorem has only `sign : Fin 1 → Bool` as input; no page, disk, annulus-intersection, or full-pair existence is hidden among its premises.

## Exact limits

The author scope is honest. This checkpoint gives an embedded **explicit quotient** in the actual parent and containment of the whole original real-diameter tube annulus. It does not prove that all page/tube intersection points are real. It also does not yet prove a manifold/local-flatness or two-sided-neighborhood certificate for that quotient.

The outside graph's outer boundary remains at the nonzero normal radius. An outer radial annulus to the original attaching core has not been attached or authenticated in this batch. The real strip has not been removed and the original-radius child caps have not been glued into an embedded disk. No local-flat compressed disk, ambient sphere/ball pair homeomorphism, whole retained-solid-torus standardization, pointwise marking extension, zero framing, arbitrary Casson standardness, or original Poincare theorem is proved. The current terminal is in the parent `FiniteKinkPlumbing.Space`, not itself a completed compressed disk in the Filled quotient. The rejected adjoined-roof homology and unrelated invariant obstruction are not used.

## Independent compilation, axioms and provenance

The final gate completed in execution session **12459**, exit **0**. See `evidence/verification.json` and `verify.py`.

- All six files were freshly compiled in dependency order from an empty `evidence/objects/`, using official Lean 4.35.0. All six whole-source logs are empty and have zero warnings. All 31 public statements were individually queried; every query uses exactly `propext`, `Classical.choice`, and `Quot.sound`. All 47 private helpers were read and are checked by the complete compilation.
- All six author round-four objects are excluded from the permitted path, and no new-module fallback exists. The author's two round-two objects and round-three object were also removed and replaced by this reviewer's successful independent outputs. Those three sources match their accepted independent freezes and the recorded successful build commands.
- Thirteen other pre-existing research objects are reused read-only. Their exact paths/hashes agree with both the author's selected frozen old caches and this reviewer's prior round-three hash records; all their source hashes agree with that earlier independent recursive record. This gate does not claim these thirteen are six new independent source reviews. The sixteen selected research dependencies, source/object hashes and three independent replacements are explicit in `freeze-input.json`, `environment.json`, and `old-cache-reuse.json`.
- Recursive resolution includes Lean's **automatic Init import**, as well as explicit headers: **6239 source headers / 6233 reused objects**. The selected module set equals the author's recorded old-import set, with the three deliberate object replacements. There are no unresolved imports, missing objects, forbidden proof tokens or author-new-object fallbacks.
- **12527** source/object/configuration/toolchain/control hashes match before and after. All author `FREEZE.json` artifacts, including both final source and report snapshots, were also checked unchanged at both ends. No reused dependency was rebuilt or overwritten.
- A first successful source/axiom pass that tracked explicit headers is preserved separately in `evidence-explicit-headers/` with `verify-explicit-headers.py`. The final empty-prefix repeat added the automatically loaded Init closure, so the final provenance covers that implicit dependency as well. The final PASS is the complete record under `evidence/`.

Only this assigned peer-review directory was written. No author, canonical, reference or package file was edited, and no live outer-annulus or round-five source was inspected. No additional agent was spawned.
