# Semantic audit of relative sphere shrinking

Date: 2026-10-15 UTC. Verdict: **pass for the precise relative sphere statements in the frozen source; no blocking semantic issue found.** This is not a verdict that the original four-dimensional topological Poincare benchmark is complete.

## Frozen source and review provenance

The reviewed source is `formal435/Poincare4D/RelativeSphereShrinking.lean`, SHA256

`546b7e8b7e6a01148d700d9ab4347b2fb18a4b2786c3a2c32e8ae4d0422deb38`.

This matches the author's final freeze message. I independently read the whole relative assembly, with particular attention to graph preservation under transposition, the changing source base map, the closed-neighborhood limit, and the marked restricted-map wrapper. I did not edit its Lean source. I authored `RelativeFiniteShrinking` and earlier finite helpers; I did not author this infinite relative assembly. Thus the fresh independent review concerns the new infinite assembly and its use of the actual relative finite contract, with that authorship limitation stated explicitly. The parent separately reviewed the relative finite proof.

An early source check, made before freeze, found four elaboration errors where equality transport needed an explicit definitional `change`. The author independently found and repaired these during the module build. They did not change the mathematical claim or proof strategy. Preliminary evidence remains separately named `prefreeze-*`; the final evidence below is bound to the frozen repaired source.

## Exact public statements

The generic endpoint is

`RelativeSphereShrinking.exists_homeomorph_in_open_relation_fixing_graph`.

It starts with an actual admissible diagram `d` on the standard four-sphere, a closed target-base set `C` missing both singular-value sets, and a fixed relation `G ⊆ d.relation` whose source base values belong to `C`. Given an open relation neighborhood `Ω` containing the diagram relation, it constructs an actual homeomorphism `e` such that

```text
∀ x, (x, e x) ∈ Ω,
∀ p ∈ G, e p.1 = p.2.
```

The closed regular-set wrapper is

`exists_homeomorph_approximating_flat_singularValues_fixing_closed`.

For a continuous surjection `f : DiagramSphere → DiagramSphere`, the explicit flat-cell-neighborhood and nowhere-dense singular-value hypotheses, a closed `C` disjoint from `SingularValues f`, and positive `ε`, it constructs `e` with

```text
∀ x, dist (f x) (e x) < ε,
∀ x, f x ∈ C → e x = f x.
```

This is agreement with **the actual original map on the complete preimage `f ⁻¹' C`**. It is not a statement that `e` fixes the ambient set `C` pointwise without an additional condition on `f`.

The final marked-homeomorphism wrapper has an actual

`k : (f ⁻¹' C) ≃ₜ C`

and the explicit marking

`∀ x : f ⁻¹' C, (k x).1 = f x.1`.

It obtains exactly the same approximation and agreement conclusion. The marking, not merely the existence of an abstract homeomorphism between these spaces, is essential and present.

## Actual relative finite input

Each round directly invokes `exists_relative_finite_right_shrinking`. No relative finite-step oracle is a parameter or a stage field. That theorem constructs its cells by intersecting the derived open fiber-rectangle cover with `Cᶜ`; the closed cells therefore actually miss `C`. It performs actual local replacements and returns unchanged source base map, relation containment, small right fibers, regularity of `C`, complete target-preimage protection, and exact original relation membership over source base values in `C`.

The finite induction composes map agreement only after transporting through the complete protected-preimage equality. This prevents incoming new fiber points. Its protected singular traces give the regularity conclusion. Closedness of `C` is used to keep the complement open; it does not require `C` to miss the closure of the singular union. The new infinite assembly uses the exact protected relation consequence and the proved new regularity, rather than silently strengthening them.

## Fixed graph through the first run and transposition

The private stage stores the same two fixed sets `C` and `G` throughout recursion. Its graph fields are the actual statements

```text
G ⊆ diagram.relation,
∀ p ∈ G, diagram.r p.1 ∈ C.
```

For the first finite run `d → d₁`, the protected relation equivalence gives `G ⊆ d₁.relation`. Its unchanged source map gives `d₁.r p.1 ∈ C`. Both are proved explicitly.

For the transposed diagram the marked graph is the actual coordinate swap

`Gt = Prod.swap ⁻¹' G`.

If `(x,y) ∈ G`, the transposed source base map is `d₁.s y`. The proof does not assume that this is the old source map. It uses the actual diagram base equation on the preserved point,

`d₁.r x = d₁.s y`,

to transport the already proved `d₁.r x ∈ C` to `d₁.s y ∈ C`. This supplies exactly the protected-base hypothesis required by the second finite run. The regularity condition survives transposition by swapping the two singular-value sets in their union.

## Transposition back and the changing base map

Write `q` for the finite update of `d₁.transpose`, and `d₂ = q.transpose`. Protection gives `Gt ⊆ q.relation`, hence `G ⊆ d₂.relation`.

The important new source-base proof is reconstructed from current data:

1. The second finite run has `q.r = d₁.transpose.r`, so `q.r y ∈ C` on a marked swapped point.
2. The actual current relation equation gives `q.r y = q.s x`.
3. Therefore `q.s x ∈ C`, which is precisely `d₂.r x ∈ C`.

This establishes the graph-base field for the next recursive stage. It does not assert `d₂.r = d.r`, nor retain `initial.r = f` after a pair of oppositely oriented updates. Both new source and target base maps may have changed, and the proof accommodates this.

## Closed neighborhoods retain the graph and converge correctly

The two neighborhood constructions produce

```text
R(d₁) ⊆ O₁ ⊆ N₁ ⊆ old.openRel,
R(d₂) ⊆ O₂ ⊆ N₂ ⊆ O₁ ⊆ N₁.
```

`N₁` has the first right-fiber bound. `N₂` has the second left-fiber bound and inherits the right bound through its inclusion in `N₁`, using explicit compact-space boundedness in `diam_mono`. As `G ⊆ R(d₂)`, the next closed neighborhood contains the fixed graph. Neither arbitrary neighborhood shrinking nor mere closeness of a finite update is used to infer graph preservation.

The sequence passed to `RelationLimit` is the closed relation of stage `n + 1`, with both diameter bounds at `1 / (n + 1)`. Each next closed relation lies in the previous open relation, hence in the previous closed relation. Its two full projections come from its own actual admissible diagram. Thus the initial `univ` seed is not mistakenly used as a term satisfying the small diameter bound.

The shared limit theorem obtains nonempty intersections of nested compact closed fibers in both directions. It proves uniqueness by bounding pair distances at every positive reciprocal scale and taking the limit to zero. Compact fiber boundedness is explicitly used before deriving distances from metric diameter. There is no unbounded-set diameter-zero loophole. The closed biunique full limit relation yields an actual homeomorphism, with continuity and inverse continuity proved.

For each `p ∈ G`, the final proof places `p` in every stage's actual diagram relation, then its open relation, then its closed relation. Consequently `p` belongs to the entire intersection. Applying the exact graph equivalence from `RelationLimit` yields **`e p.1 = p.2`**. Graph membership is retained, rather than only an error estimate whose limit would need an extra argument. No closedness of `G` is needed: its actual membership in each closed relation already suffices.

## Initialization and the restricted-map marking

The initial diagram has `r = f`, `s = id`, and relation `{(x,y) | f x = y}`. Since the identity has no singular values, the wrapper's `Disjoint C (SingularValues f)` is exactly the stage's initial regularity condition.

The fixed graph is

`G = {(x,y) | f x = y ∧ y ∈ C}`.

It is contained in the initial relation and has initial source base in `C`. The open relation

`Ω = {(x,y) | dist (f x) y < ε}`

is open by continuity and contains the initial graph because `0 < ε`. The generic result gives uniform approximation in the correct coordinate direction. Substitution of the marked pair `(x, f x)` gives the required exact equality whenever `f x ∈ C`. This final use of `f` is tied to the fixed original `G`, not to a changing current base map.

The helper `disjoint_singularValues_of_marked_preimage_homeomorph` proves regularity by taking two complete-preimage points over the same `a ∈ C`. The pointwise marking makes their images under `k` equal. Injectivity of `k`, then injectivity of subtype coercion, makes the original points equal. The argument includes **all** points of `f ⁻¹' C`. A homeomorphism defined only on some smaller source subset, or an unrelated homeomorphism without the marking, would not prove this and is not accepted by the actual wrapper.

## Scope and verification

Both domain and codomain remain the already standard four-sphere. `HasFlatCellNeighborhoods` remains the explicit whole-`ℝ⁴` chart predicate with arbitrarily small closed cell neighborhoods and boundary avoidance. This audit establishes no equivalence with every literature use of tame zero-dimensionality, no reduction from an arbitrary homotopy four-sphere to these inputs, and no completion of the Casson-handle or four-dimensional Poincare argument.

I independently checked the final frozen source with Lean 4.35.0-rc3 using `lake env lean Poincare4D/RelativeSphereShrinking.lean`: exit code 0, no output, warnings, or errors. A separate import-based audit checked all four public declarations: each uses only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or additional axiom. The checked source and 11 recorded dependencies were unchanged before and after the checks and at report completion.

The independent command records, frozen hash, and logs are in `research/relative_sphere_shrinking_semantic/verification.json`, `kernel.log`, `axioms.log`, and `AxiomAudit.lean`. The earlier pre-freeze elaboration-check evidence is separately preserved and is not the final verification record. No Lean source modification or mathematical correction is requested by this audit.
