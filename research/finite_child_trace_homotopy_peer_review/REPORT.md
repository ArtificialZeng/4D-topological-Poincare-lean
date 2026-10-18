# Independent review: full child trace homotopy and child-leg comparison

Verdict: **PASS**, no defect found. Reviewer: supported_avoidance, independent of both proof sources' author. No author proof, canonical source, or delivered ZIP was edited.

## Frozen sources

| Source | SHA256 | Public declarations |
| --- | --- | ---: |
| `FiniteChildTraceHomotopy.lean` | `890aaac1149a7e416fa776ed8f8d7c5624339a09fdfcb688c41bb3db4c76536e` | 22 |
| `HomotopicChildAttachment.lean` | `9f9fe3f54a0e77b71954a29746f550b2da463bf2b705aa449d855c4d7bf29ec0` | 10 |

The complete source bodies were read at these frozen hashes. `semantic-read-hashes.json` records those identities.

## Semantic review

**Full solid torus, including its edge.** `normalAt` is the genuine linear contraction `(1-t) • w` on the closed normal disk; its bounds use both unit-interval bounds and the actual closed-ball norm bound. `normalHomotopy` keeps the base circle coordinate and applies the actual outer marking. It starts at the entire solid-torus mark and ends at its normal-zero core circle, not merely at a homotopy of selected central points.

**Actual core disk fills the outer circle.** `sourceRadial` contracts the complete radius-`outerRadius n` source circle through the actual source disk. Composing it with the genuine `FiniteOuterCoordinates.sourceCell` inverse and `coreDisk` gives `diskHomotopy`. Its initial-face proof cancels the actual source-cell homeomorphism and uses the precise `FiniteKinkCore.core_outerCircle` boundary equality. Its final face is the displayed actual child point `basepoint sign`. No nullhomotopy, contractibility, or manifold condition is assumed to construct this filling. The outer radius is positive also at zero kink count, so the zero-kink child case is included.

**Joint Sigma family, not a contraction of the whole disjoint union.** `componentConstants` has value `(k, basepoint(sign k))`. The actual product/Sigma homeomorphism and `continuous_sigma` assemble the component homotopies continuously in time and all solid-torus coordinates. The index is retained exactly throughout time, as the two pointwise theorems compute. The construction needs no topology, finiteness, or nonemptiness assumption on the index type, and never assumes that the disjoint union of children is path connected. When the index family is empty the trace map and homotopy are the corresponding empty functions; a child with count zero is the genuine zero-kink block, not an empty block.

**Correct child-leg comparison.** `HomotopicChildAttachment.spanEquiv` first flips the actual double mapping cylinder, applies the already proved parent-leg homotopy theorem to the supplied genuine child-leg homotopy, then flips back. The flips are actual homeomorphisms of the literal quotient spaces. Thus no attaching map is assumed injective, a homotopy equivalence, or a cofibration. Both maps' formulas on every original child and every parent point are exact. The mapping-cylinder interior may move; the theorem does not assert its pointwise preservation.

`traceSpanEquiv` instantiates this comparison with the actual full family homotopy above, allowing an arbitrary unchanged parent leg. It does not assume the desired Span equivalence or an extension-property field, and does not replace an arbitrary ordinary pushout by a homotopy pushout without the separate collar comparison.

The exact scope is a full child-leg homotopy and its double-cylinder comparison. No preferred zero framing, target simple connectivity/contractibility, infinite Casson standardness, or final Poincare conclusion is supplied or inferred.

## Independent fresh verification

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Both complete sources were compiled in dependency order to this peer directory's own fresh objects, with zero diagnostics and zero warnings. No author object was used. `LEAN_PATH` contains only these peer objects followed by the stable canonical Lake environment.

All **32** public declarations (22 + 10) were independently extracted with leading whitespace allowed; their names match the author's explicit declaration manifest. Every query uses the fresh peer objects and reports only `propext`, `Classical.choice`, and `Quot.sound`. No forbidden token, unresolved import, or warning was found.

Actual recursive import-header traversal resolved **4975** source files. These, the full package/configuration set, and provenance scripts/manifests gave **5012** tracked hashes, all identical before and after. Both frozen proof SHAs match. Fresh object identities are separately recorded in `evidence/fresh-object-hashes.json`.

Evidence: `evidence/verification.json`, `evidence/environment.json`, `evidence/declarations.json`, both whole-source logs, `evidence/all-public-axioms.log`, and before/after hash manifests. Replay from the workspace root: `python3 research/finite_child_trace_homotopy_peer_review/verify.py`.
