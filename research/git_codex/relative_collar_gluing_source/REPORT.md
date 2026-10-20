# A bounded primary-source route from actual frontier charts to a relative collar

Status: **the explicit finite-push fiber homeomorphism is proved in Lean; the global collar is not proved here.** No original theorem, global exchange, smooth rounding, or prescribed collar extension is claimed. This task did not modify the atlas, the two local-patch authors' files, Git, the shared scheduler, or another model's session.

## Primary evidence and the decision

Robert Connelly, *A New Proof of Brown's Collaring Theorem*, Proc. AMS **27** (1971), 180–182, DOI [10.1090/S0002-9939-1971-0267588-7](https://doi.org/10.1090/S0002-9939-1971-0267588-7). [Full primary paper](https://webusers.imj-prg.fr/~christian.blanchet/Hefei/collar.pdf). The actual compact proof is printed **180–181**, PDF indices 1–2. It attaches a negative collar, then uses finitely many local fiber pushes. Its inputs are a compact closed subspace, Hausdorff ambient space, closed local collar embeddings, and open local collar interiors. Its introductory pair/flag remark is not treated here as an already formalized relative theorem.

Morton Brown, *Locally Flat Imbeddings of Topological Manifolds*, Annals **75** (1962), 331–341, DOI [10.2307/1970177](https://doi.org/10.2307/1970177). [Full primary paper](https://www.maths.gla.ac.uk/~mpowell/Brown%20collars.pdf). The alternative finite overlap mechanism is **Lemma 2, printed 334–335**, followed by **Lemma 3, printed 335–336**. A transition between two collars is modified to be the identity near a chosen closed overlap, with the image and boundary values retained. Spindle compression supplies the modification. This avoids assuming that initially chosen local collars already agree.

**Decision:** use Connelly for this compact actual frontier. It replaces an overlap-equivalence problem with an explicit affine push and a quotient/pasting obligation. Brown's overlap lemma is a valid alternative, not an additional prerequisite. No noncompact collaring limit, isotopy extension, torus trick, or invariance-of-domain invocation is needed by the two-page compact construction.

## Same-data consumer and orientation

Let `W` be the literal capped cylinder, `A` the already selected coherent `Q.family`'s actual enlarged tail, and `B = frontier A`. The new atlas commit is `80ee53e3470294eb099e88d9fde520fbcb764a5f`. At every chart it has `A ↔ normal ≤ 0`; at a physical end it also has `end ↔ halfline = 0`.

For a one-sided collar **inside A**, take `X = A` and inward collar height `t = -normal ≥ 0`. The negative height in the construction below belongs to a newly attached formal collar; it must not be confused with an actual negative normal coordinate in W. For the outside side, take `X = W \ interior A` and use `t = normal ≥ 0`.

The two currently assigned local-patch producers must supply the following data, without assuming the final collar: a finite cover `U_i` of B, a smaller finite cover `V_i` with `closure V_i ⊆ U_i`, and

```
h_i : closure U_i × [0,1] → X
closedEmbedding h_i
h_i(b,0) = b
h_i⁻¹(B) = closure U_i × {0}
IsOpen (h_i '' (U_i × [0,1)))  -- relative to X
```

All closures in this display are relative to B. Uniform local boxes may be shrunk before scaling their interval to `[0,1]`. Compactness of B and the closed product patch gives actual compact closed patches; openness of an arbitrary chart image alone is insufficient.

For each literal marked physical subset `E_k ⊆ X`, require on the **whole closed local product**:

```
h_i(b,t) ∈ E_k ↔ b ∈ B ∩ E_k.
```

This is available from the physical chart's independent halfline coordinate after genuine product-box restriction. It is stronger than a law only at height zero, and weaker than pointwise fixation of E_k.

## Exact next obligation: one finite push, not the collar as an input

Form the genuine quotient `X⁺ = X ⨿_B (B × [-1,0])`, identifying `b ∈ X` with `(b,0)`. Establish its original and attached embeddings, closed/open patch laws, and Hausdorffness from the actual input spaces. Do not postulate a homeomorphism `X ≃ₜ X⁺`.

The induction state consists of continuous `f : B → [-1,0]` and a **closed embedding** `g : X → X⁺`, with exactly

```
g(b) = (b,f(b))
range g = X ∪ {(b,t) ∈ B × [-1,0] | f(b) ≤ t}.
```

Initially `f = 0` and g is the original summand embedding. Extend one actual h to

```
H : closure U × [-1,1] → X⁺,
H(b,t) = h(b,t) if 0 ≤ t,
H(b,t) = attached(b,t) if t ≤ 0.
```

Choose a continuous global cutoff `λ : B → [0,1]`, zero on `B \ U` and one on `closure V`. On this patch put

```
a = f(b)
c = (1 - λ(b)) * a - λ(b)
s_b(t) = 1 + ((1-c)/(1-a)) * (t-1).
```

The exact old local domain is **`a ≤ t ≤ 1`**, not the entire attached interval. The exact new local range is **`c ≤ t ≤ 1`**. The denominator satisfies `1-a ≥ 1`, so there is no singular endpoint at `a = -1`. Bottom a maps to c; top 1 is fixed; cutoff zero fixes the whole fiber; cutoff one sends the bottom to -1.

Define Φ on `range g` by `H ∘ (b,t ↦ (b,s_b(t))) ∘ H⁻¹` inside the closed H-patch and by identity off its open interior. The required **actual missing gluing theorem** proves:

1. These formulas agree on the side boundary and height-one seam, using cutoff zero and fixed top.
2. Φ is a closed embedding onto the new exact epigraph, using the already proved explicit fiber inverse, not a desired homeomorphism input.
3. `g' = Φ ∘ g` has the displayed induction invariant for the continuous global function `f' = (1-λ)*f-λ`.
4. The marked-subspace invariant below is preserved.

This is a real finite patch extension lemma. Its inputs are local closed collar data and a previous induction state, rather than a collar of B or an ambient isotopy. Source and range saturation, the quotient seam at height zero, and the closed-pasting topology must all be proved.

## Relative invariant: an independently checked consequence of the formulas

Define `E_k⁺ = E_k ∪ ((B ∩ E_k) × [-1,0])` in X⁺. Each local H has `H(b,t) ∈ E_k⁺ ↔ b ∈ B ∩ E_k`. Since the scalar map leaves b literally unchanged, every local Φ preserves E_k⁺ in both directions; the identity portion does too. Therefore induction can maintain

```
g(x) ∈ E_k⁺ ↔ x ∈ E_k.
```

This relative assertion follows from the actual formula and marked local laws. It is not justified merely by citing the paper's short pair/flag remark. `fiberHomeomorph_marked_iff` and `epigraphHomeomorph_marked_iff` below already establish its local algebra in Lean for **every** base subset.

The smaller V_i cover B. Once a previous f equals -1 it remains -1 under every subsequent push; a cutoff equal to one makes it -1. Finite induction thus gives `f_n = -1`, an onto closed embedding `g_n : X ≃ₜ X⁺`, and

```
c(b,t) = g_n.symm (b,-1+t),  0 ≤ t ≤ 1.
c(b,0) = b
c(b,t) ∈ E_k ↔ b ∈ B ∩ E_k.
```

The half-open collar image is open in X. Prove this from the attached summand's half-open product being open at its outer boundary, then transport by the actual inverse. Do not replace this with the claim that an arbitrary compact embedding has open image.

For a bicollar, perform the one-sided construction on A and `W \ interior A`, then glue at B using the exact common zero-section and their disjoint sides. Orient its final signed coordinate so that `A ↔ signed ≤ 0`. The marked laws on both sides then give literal physical-end preservation. This last gluing and its open image are further actual obligations, not results of this packet.

## What is proved here in Lean

`source/ConnellyFiberPush.lean`, namespace `Poincare4D.ConnellyFiberPush`, imports only Mathlib:

- `lowered_mem`, `lowered_le`: exact depth bounds and monotone lowering.
- `stretch_old`, `stretch_top`, `stretch_zero`: the two seams and zero-cutoff identity.
- `unstretch_stretch`, `stretch_unstretch`, `stretch_strictMono`, `stretch_mem_iff`: actual inverse, strict monotonicity, and exact variable interval range.
- `fiberHomeomorph`: for arbitrary topological B and continuous depth/cutoff functions with the stated bounds, a genuine continuous homeomorphism of `B × ℝ`, fixing its base.
- `epigraphHomeomorph`: the restriction to the exact old/new closed variable fibers.
- The corresponding base, seam, and arbitrary marked-subspace laws.

Official Lean **4.35.0**, `ConnellyFiberPush-003`: exit 0, empty log. ONE all-owned `Audit-001`: **34 declarations** including generated helpers, standard `propext`, `Classical.choice`, `Quot.sound` only; no owned axiom, unsafe, partial, implementedBy, or sorry dependency. Thirteen named `#print axioms` queries pass. Earlier development failures are preserved and not used as acceptance evidence.

The search path reuses the pinned local build environment; actual imports are only Mathlib. This small source does not import or assume an actual collar, the frontier atlas, an adjunction-space equivalence, or the original theorem.

## Boundaries and risks

- Preserve the SAME saved Q and its NEW A throughout; `Aphys ⊆ D.Aplus` is not equality.
- Compactness of the actual B, its closedness, and the local closed product inputs must be supplied by the existing actual producers. They are not additional axioms.
- A pair-preserving collar is **setwise relative**. It does not fix every physical-end point, provide smoothness, or agree with an independently prescribed physical-end collar and its parameter. Prescribed-collar extension would need an extra, explicitly different relative theorem.
- A global bicollar is still not an end-preserving ambient homeomorphism carrying old A to enlarged A, nor an ambient extension of the existing SDR, nor the (5,4) handle exchange. The physical trace component-count objection to that incorrect ambient equivalence remains.
- Brown's two-collar modification can also retain marked subsets when both original collars and their transitions do, because spindle compression changes only height. That is an alternative implementation, not evidence that its Lean theorem already exists.

The bounded source review inspected Connelly's two proof pages and Brown's three overlap-proof pages. No unbounded survey, secondary-source theorem, new mathematical conjecture, or model-consensus acceptance is used.
