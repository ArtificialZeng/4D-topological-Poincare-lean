# CX-COLLAR-PAIR-AMBIENT-GLUING

Status: AUTHOR_COMPILED; ALL_OWNED_AUDIT_PASS; generic consumer complete. Independent milestone semantic review is not claimed by this author.
Owner: Codex subagent relative_collar_gluing_source.
Exclusive scope: research/git_codex/collar_pair_ambient_gluing/.

## Precise input

Let W be any topological space. A,C,B are literal subsets of W.
`ClosedCollarPair A C B` records exactly:

* A and C are closed, A ∪ C = univ, and A ∩ C = B.
* left : C(B × Ico (0:ℝ) 1, A), right : C(B × Ico (0:ℝ) 1, C).
* Each given map is an IsOpenEmbedding into its stated subspace.
* For each same original b:B, the ambient values of left(b,0) and right(b,0) are b.
* On both entire sources, ambient membership in B is equivalent to real clock = 0.

There is no ambient-open image, desired bicollar, desired embedding, manifold hypothesis, compactness, or extra boundary parameterization in the record.

## Exact terminal

Namespace `Poincare4D.CollarPairAmbientGluing`; import `AmbientCollarTerminal`.
`gluedCollar D : C(B × Ioo (-1:ℝ) 1, W)` uses left(b,-t) when t ≤ 0 and right(b,t) when t ≥ 0, with the same literal b at zero. The implementation clips the unused opposite clock to 0, making both branches globally continuous before pasting.

`exists_ambient_collar_two_markers D O Ebottom Etop hAO hCO hAbottom hCbottom hAtop hCtop` supplies one c with:

1. IsOpenEmbedding c.
2. c(b,signedZero) = (b:W).
3. c(q) ∈ B ↔ (q.2:ℝ)=0.
4. range c = range(leftMap D) ∪ range(rightMap D).
5. range c ⊆ O.
6. c(q) ∈ Ebottom ↔ (q.1:W) ∈ Ebottom.
7. c(q) ∈ Etop ↔ (q.1:W) ∈ Etop.

The hAO/hCO assumptions assert only that the two given original half collars stay in O. Each hAmarker/hCmarker asserts whole-source marker iff original base for that original half collar. Both terminal marker laws concern the same c.

## Mathematical derivation and source correspondence

This is the elementary closed-cover gluing step after the one-sided collar construction, rather than a new use of Brown's collaring theorem. `isOpen_of_closed_cover` is proved by expressing the ambient complement as the union of two closed-subspace images. Exact preimage/image formulas for each half turn their open embeddings into an ambient open map. The intersection and boundary laws give the sign of the signed clock and force cross-side coincidence onto zero; original half-collar injectivity then proves signed injectivity. Continuous + injective + open map is Mathlib's existing kernel-checked open embedding criterion. No invariance of domain is used.

The upstream collar construction is sourced to Connelly, A New Proof of Brown's Collaring Theorem, Proc. AMS 27 (1971), 180–182. This packet does not assume or re-prove its one-sided collar supplier.

## Dependencies, consumer, and completion standard

Imports only existing pinned Mathlib objects and the five modules within this scope. No other research package is an import dependency. The actual geometric consumer will instantiate A with the root's protected physical tail, C with closure(Aᶜ), and B with the same frontier. Root/DS158/opposite-atlas author must still supply the actual C-side collar and both input collars' common O/physical marker laws. This packet does not claim those inputs or actual ambient bicollar are already available.

Completion required: actual official Lean4.35 compilation, no warning in all final mathematical logs, one all-owned axiom/safety audit including generated declarations, explicit whole-source range/marker laws, no sorry/admit/new axiom/unsafe/partial/implementedBy. All are met for this generic packet. Git commit is assigned by root host; this subagent did not touch Git, Engine, UI, dependency source, or dependency objects.
