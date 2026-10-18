# Independent review: span parent homeomorphism

Verdict: **PASS**, no defect found. Reviewer: supported_avoidance; no author source was edited.

Reviewed frozen source: `research/span_parent_homeomorph/SpanParentHomeomorph.lean`, SHA256 `bf6351ba07bbfa133a1430d687434e24221af6f47ac26780facc75374aa8695d`.

## Mathematical and topological review

`Span i f` is the literal adjunction of `MappingCylinder i` to the parent along `freeEnd i` and `f`. The representative homeomorphism is the identity on the entire mapping cylinder and the supplied homeomorphism `e` on the parent. All four sum-branch cases prove equivalence of the original generating relations, including both directed seam relations. `Homeomorph.Quot.congr` uses this relation equivalence to provide the actual quotient equivalence and continuous forward and inverse quotient maps; this is not a set-level bijection with topology assumed later.

The six pointwise theorems compute both directions on every mapping-cylinder point, every parent point, and hence every original child point. The inverse really uses `e.symm`. No injectivity or embedding of either attaching map, separation property, compactness, nonemptiness, or desired span equivalence is assumed. Empty spaces and arbitrary universes are permitted by the actual statements.

The exact scope is transport through an actual parent **homeomorphism**. The source does not assert the same strict cylinder preservation for an arbitrary parent homotopy equivalence, does not solve a framing comparison, and does not identify an infinite Casson handle.

## Fresh independent verification

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The complete source was recompiled to this peer directory's fresh object, without using the author's object. All **7** named public declarations were queried against that fresh object: only `propext`, `Classical.choice`, `Quot.sound` occur. The full source emitted no diagnostics or warnings; the axiom query emitted no warnings. Recursive actual-header traversal resolved **4097** source files; these and configuration files gave **4130** unchanged before/after hashes. Frozen-source SHA matches; no forbidden token or unresolved import was found.

Evidence: `evidence/verification.json`, `evidence/declarations.json`, `evidence/SpanParentHomeomorph.log`, `evidence/all-public-axioms.log`, `evidence/source-hashes-before.json`, `evidence/source-hashes-after.json`. Reproduction: `python3 research/span_parent_homeomorph_peer_review/verify.py` from the workspace root.
