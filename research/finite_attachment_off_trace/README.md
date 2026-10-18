# Actual finite-child off-trace open branches

This is a new author batch against the stable canonical296 project. It does not
modify canonical sources or the other author's attachment-atlas research files.
Author: `supported_avoidance`; the root will provide a separate independent review.

The single source `FiniteAttachmentOffTrace.lean` has 22 public declarations in
`Poincare4D.FiniteAttachmentOffTrace`.

It preserves the actual dependent family of children: the child at `k : Fin n`
has its own count `count k` and signs `childSign k`. `ChildrenAway` is the literal
complement of the full Sigma child marking; `ChildAway childSign k` is the
corresponding individual block complement; `ParentAway` is the literal
complement of the full parent marking. All maps go into the actual
`FiniteKinkActualChildren.Next` adjunction with its original quotient topology.

The compact dependent trace and its actual continuous markings give the two
closed-range lemmas. The canonical `AdjunctionOffTrace` theorems then give the
whole-child-Sigma and parent open embeddings, together with their complete
quotient inverse-image equations for every subset. Actual Sigma coordinate
membership is proved equivalent to membership in the individual child's outer
mark. The individual child-away inclusion into the whole Sigma complement is
therefore an open embedding as well, and its composite is exactly the actual
child inclusion. No branch openness or cover is taken as an input.

The exhaustive `point_cases` and `cover` theorems are proved by the actual
quotient-point cases, then unpack the Sigma child representative to its actual
index. Their three cases are an individual child-away point, a parent-away
point, or a point of the complete attaching trace. The latter is also exactly
the parent trace by actual adjunction coherence. Zero parent count and zero
individual child counts require no new hypotheses.

Consumer API:

* `isClosed_range_childMark count childSign`
* `isClosed_range_parentMark parentSign count`
* `isOpenEmbedding_childAwayMap parentSign count childSign k`
* `isOpenEmbedding_childrenAwayMap parentSign count childSign`
* `isOpenEmbedding_parentAwayMap parentSign count childSign`
* `childAwayMap_apply`, `parentAwayMap_apply` (exact actual inclusions)
* `preimage_image_childrenAwayMap`, `preimage_image_parentAwayMap`
* `attachingTrace_eq_parent_trace`
* `point_cases parentSign count childSign q`
* `cover parentSign count childSign`

The point cases have shape
`(exists k, q in range childAwayMap_k) or q in range parentAwayMap or q in attachingTrace`.
This source proves no chart on the attaching trace, no complete attachment
atlas, and no retained-boundary identification. It adds no manifold, boundary,
framing, simple-connectivity, contractibility or standardness premise. Those
conclusions are not supplied here.

Reproduce the author gate with
`python3 research/finite_attachment_off_trace/verify.py`.
It freshly compiles the entire source into `objects/`, checks all 22 public
axiom dependencies, scans forbidden tokens, parses the actual full import
closure, and records before/after source/configuration hashes. Exact source
freeze, commands and logs are under `source-freeze.json` and `evidence/`.
