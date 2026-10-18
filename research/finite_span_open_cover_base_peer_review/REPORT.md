# Independent review: actual adjunction-away and Span height stars

Verdict: **PASS**, no defect found. Reviewer `geometry_replacement` is independent of author `supported_avoidance`. Only the two frozen base sources are in this review; the separate indexed-star continuation is not included. No author source/object, canonical source, previous evidence, or historical ZIP was modified.

## Source identities

| Source | SHA-256 | Public declarations |
| --- | --- | ---: |
| `AdjunctionAway.lean` | `6497e1f0ba8b2f5688d61db232a0f381a200cf78072729ec764c5e2de7facf93` | 4 |
| `SpanHeightCover.lean` | `9931555b05b8d99dd7b6d02571bb587cbade5cde2aa1142114bdcd74fc3804bb` | 49 |

Both final source bodies were read completely and matched the final base freeze and completed author gate. Relevant actual quotient, mapping-cylinder contraction and cylinder-flip definitions were also inspected; `semantic-read-hashes.json` records those source identities.

## Semantic findings

**Untouched child points have genuine singleton quotient fibers.** `AdjunctionAway` constructs a quotient-invariant predicate detecting an arbitrary subset of the child complement of the attaching image. Neither attaching leg is assumed injective. The relation-coherence proof works because no attaching-image point belongs to that complement. It yields the complete sum preimage of the quotient image, not merely one inclusion. Applying it to a singleton proves the restricted child map injective. If the child attaching image is closed, the complement has the actual open-subtype topology; its complete quotient preimage is open in the sum, proving an actual open embedding. No ambient or target separation property is smuggled in.

**The Span height is defined on the literal double mapping cylinder.** On a cylinder point it is the actual interval parameter; on the child it is zero and on the parent it is one. The outer quotient relation only identifies height-one points, so descent and continuity are genuine. The proof that the free end of the inner mapping cylinder is exactly its height-one fiber uses all representatives and does not assume the attaching map injective. That fiber is closed by continuity of the actual height.

**The low star is an actual open mapping-cylinder region.** The set of height less than `2/3` misses the free end. The proved unrestricted-away theorem therefore makes its map into the Span an open embedding. Quotient induction proves its range exactly equals the whole `childRegion`, excluding the parent by its height one. The resulting `lowHomeomorph` is a genuine continuous/open bijection, with neither injectivity hypothesis on the original legs.

The explicit original mapping-cylinder contraction multiplies cylinder height by `1-u`. It therefore preserves the low region at all times. Its inherited retraction, original inclusion, joint-continuous intrinsic homotopy, and homotopy equivalence have the displayed endpoints. Transport through the actual low-region homeomorphism gives the whole child-region retraction and intrinsic/ambient homotopies. These are actual maps and homotopies, not desired fields in a presentation.

**The high parent star is obtained by a real cylinder reversal.** The established quotient flip changes height to `1-height` and has the actual inverse flip. Its strict inequalities give a true homeomorphism from the parent region to the reversed child region. The parent retraction, strict original-point recovery and homotopies are transported through this map. In particular, the ambient endpoint is the actual `lower` parent inclusion; the statement is not confined to a model with unspecified comparison. The two strict regions cover every actual point because `1/3 < 2/3`.

## Exact scope

The base batch gives the actual two height regions, their true open images, quotient homeomorphism, and actual child/parent deformation data. The child region can be homotopy equivalent to a disconnected Sigma of children: this batch does not assert that Sigma or region is connected. It does not yet split the child region into indexed stars or identify each middle overlap. Those are the separate continuation needed before applying the proved finite-star Van Kampen elimination to an actual finite family. No whole-stage loop killing, infinite simple connectivity, framing, standardness, or Poincare endpoint is asserted here.

## Fresh independent verification

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Both whole source files were recompiled in order to this review directory's fresh objects, with no author object reused. Both source logs are empty: zero diagnostics and zero warnings.

All **53** public declarations (4 + 49) were independently enumerated with leading indentation accepted, matched against the author's full per-file declaration lists, and queried against those fresh objects. Only `propext`, `Classical.choice`, and `Quot.sound` occur. There are no forbidden proof tokens or unresolved imports.

Recursive traversal of the actual import headers resolved **4100** Lean source files. With package/configuration/provenance records, **4139** hashes were identical before and after the run. Both final source SHAs match. Independent object hashes are recorded separately.

Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, `evidence/declarations.json`, `evidence/environment.json`, both complete-source logs, `evidence/all-public-axioms.log`, `evidence/fresh-object-hashes.json`, and before/after source hashes. Replay from the workspace root: `python3 research/finite_span_open_cover_base_peer_review/verify.py`.
