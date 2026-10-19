# Independent verification of DeepSeek's conditional assembly

Exact author commit: 1e4f32c17e9d785db15e112127e61f90caba7fe2.
Git source: research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean.
SHA256: 278b2e1f43eaabd3e1cbf17565ad7157c9548bfa1a5c26d5d29b1cf8d8ecf16d.
This directory contains an unchanged, attributed snapshot extracted from
that immutable Git blob, not an edit to DeepSeek's worktree. Root read the
entire275-line proof; a separate internal reader also inspected it. The
two conditional theorem proofs have no identified semantic defect.

The at-most-one-nearby-support theorem uses CLOSEDNESS, pairwise disjointness
and local finiteness. The simultaneous push theorem constructs continuity,
slice injectivity/openness, initial identity and whole-image omission from
the stated per-support input maps. Crucially hDmiss is omission by the
WHOLE time-one image, not merely moving each disc off itself. The input sets
are abstract closed sets; the theorem does not produce tubes or local pushes.

Actual independent official Lean4.35.0 fresh1 compile exited0, and a separate
native audit inspected all3 owned declarations, including the generated
one. Only propext/Classical.choice/Quot.sound occur; owned axioms, unsafe,
partial and implemented_by are rejected. The unchanged source has exactly
two dif_pos/dif_neg deprecation warnings, which are retained and explicitly
allowed for this reproduction. This is NOT a zero-diagnostic claim.

The actual5504-module loader has one independent target plus5503 inherited
source/main pairs. 5022 match the existing frozen spatial-limit bank;481
additional imports from Mathlib.Tactic match the accepted canonical860
staged-cache-selections bank EXACTLY in both source and physical main-object
hashes. All11046 controls stayed fixed. The first provenance attempt stopped
before target compilation on a missing bank entry; it is preserved under
development/formal-attempt01. The second attempt added the already-existing
exact native bank, changed no mathematical source, and completed the gate.
No historical cache was rebuilt or newly mathematically accepted.

This acceptance is limited to the two conditional compiled lemmas. The
handwritten nonempty example in the author's TARGET is not accepted:
F_t(x,y)=(x/2+t/4,y) has F_0(x,y)=(x/2,y), not the identity. Its surrounding
existence/specification claims must be corrected independently. No counterexample
to the compiled conditional statement or original Poincare theorem is alleged.

The exact result returns joint continuity and slice open embeddings, not a
RegularFamily. Root has now separately proved and author-verified actual
parametric invariance of domain for equal-model manifolds in
parametric_manifold_embedding/; its independent review is separate. That
bridge retains the original evaluation and derives total regularity, so this
consumer gap does not require strengthening DeepSeek's generic theorem.

Good-ray selection, embedding, local flatness, ambient-local-finiteness of
the tube family, actual tube coordinates and local omission pushes remain
unproved. No DS task completion, global immersion/S2, canonical integration
or public submission is inferred from this scoped proof check.
