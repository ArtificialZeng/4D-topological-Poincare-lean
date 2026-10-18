# Independent review: branching stage connectivity and frontier-block nullity

Verdict: **PASS**, no defect found. Reviewer: supported_avoidance, independent of the two sources' author. No frozen author source, canonical source, previous evidence, or delivered ZIP was modified.

## Frozen source identities

| Source | SHA256 | Public queries |
| --- | --- | ---: |
| `StagePathConnected.lean` | `165145ba490bbeb0fe033ff1f17f66d8494c262fd6e4154fa2c5dc0f70a6b430` | 2 |
| `FrontierBlockNullity.lean` | `f8d875d48d183687aa63045b883f200f2073aae8394694aa7d706be46f0305e8` | 11 |

The complete source bodies were read and their hashes matched the final freeze and completed author gate. The relevant canonical family-path, quotient-map, node-model and whole-parent-nullhomotopy implementations were also inspected. `semantic-read-hashes.json` records this review's source identities.

## Semantic review

**Whole-stage path connectivity is genuinely derived.** At depth zero, the existing actual root-block-to-frontier homeomorphism transfers the actual finite-kink block's path connectivity. At a successor, `familyPathConnected` applies to the literal recursive adjunction with the already connected old stage as parent. That canonical family theorem connects each individual child through an actual marking point and covers every quotient representative. It does not assume that the entire disjoint Sigma of children is path connected, and no circular target-stage instance or supplied connectivity field is used. Empty successor families still retain and use the old parent. The `stagePath` function provides an individual actual path for each pair of points; no joint continuity of a choice of paths in its two endpoints is asserted or used.

**The actual quotient comparison has the correct direction.** `modelToSuccessor` goes from the attachment whose parent is the current frontier into the actual attachment whose parent is the old entire stage. It is the quotient map induced by identity on the whole child family and the actual frontier inclusion on the parent. The maps commute with both attaching traces, and continuity is proved by the actual sum-representative quotient lift. It is not assumed to be injective or a homotopy equivalence. Its child and parent formulas are exact on every point, including the entire seam.

**Node coordinates and next-frontier coordinates are checked on the whole maps.** `nodeToSuccessor` includes a real node-model component into the dependent Sigma, applies the inverse of the proved regrouping homeomorphism, then applies the actual model-to-successor map. The parent formula uses the exact `modelHomeomorph_lower` equality in the correct inverse direction. `successor_child_map` identifies each whole actual child inclusion with its corresponding next-frontier node inclusion via the genuine successor-incidence equivalence; it is not an equality only away from the seam.

**Nullhomotopy comes from actual fillings, not from pi1 vanishing alone.** The canonical `FiniteKinkActualChildren.parentInclusion_nullhomotopic` supplies a nullhomotopy of the whole parent block in its actual finite-child attachment. That theorem uses the actual child core-disk fillings, exact positive-circle factorization and proved graph nullity. Postcomposition with `nodeToSuccessor`, together with the exact equality of the composite maps, gives `frontierNode_successor_nullhomotopic`. Thus the entire current block, not just its central loops, is killed. The subsequent fundamental-group theorem is a legitimate consequence of this actual map nullhomotopy, at the displayed source basepoint and its actual image.

**The whole-stage claim is restricted correctly.** `step_zero_nullhomotopic` precomposes the root node's already proved nullhomotopy with the inverse actual root-frontier homeomorphism. The explicit composite equality uses its forward-after-inverse identity; only at depth zero does that single block cover the whole stage. The source does not extrapolate frontier-block nullity to an arbitrary-depth whole-stage map. Zero-kink nodes and independently varying child counts are included by the canonical finite-child theorem; empty frontier levels make the node-indexed assertions vacuous without disrupting whole-stage path connectivity.

## Exact scope

The result proves path connectivity of every actual finite branching stage, constructs the actual one-level-model and node maps to its successor, kills every full current frontier block and its induced pi1 map, and kills the whole first step. It does **not** prove general whole-stage step nullity, generation of all stage loops by its frontier, simple connectivity of a next stage or infinite limit, required zero framing, Casson standardness, or the final Poincare theorem. No such conclusion is supplied as a hypothesis or structure field.

## Fresh independent gate

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Both complete sources were recompiled to this peer directory's own fresh objects, in dependency order. Neither author object was used. Both whole-source logs are empty: zero diagnostics and zero warnings. The axiom queries also produced no warnings.

All **13** named public declarations (2 + 11), including the named `stagePathConnected` instance, were extracted with leading whitespace allowed and matched the author's declaration manifest. Every declaration was queried against the fresh peer objects, using only `propext`, `Classical.choice`, and `Quot.sound`. No forbidden proof token or unresolved import occurred.

Actual recursive import-header traversal resolved **5165** Lean source files. Those sources, the complete package/configuration set and provenance scripts/manifests gave **5202** tracked hashes, all identical before and after. Both frozen SHAs match. `evidence/fresh-object-hashes.json` separately identifies the independently produced objects.

Evidence: `evidence/verification.json`, `evidence/environment.json`, `evidence/declarations.json`, the two source logs, `evidence/all-public-axioms.log`, and before/after hash manifests. Replay from the workspace root: `python3 research/branching_tower_connectivity_peer_review/verify.py`.
