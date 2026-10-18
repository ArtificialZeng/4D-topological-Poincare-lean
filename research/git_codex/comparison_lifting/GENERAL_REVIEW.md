# Independent semantic review: arbitrary-parameter exact comparison

2026-10-19. **PASS for the abstract statement in SourceContract §2; no semantic blocker found.** This extends `POINT_REVIEW.md` by reading `GeneralComparison.lean`, `MappingParameters.lean`, `InternalHomHomotopy.lean`, and the directly relevant pinned Mathlib internal-hom instances. No recompilation, object hashing, or all-owned audit was performed.

Proof commit: `7beba8d1834d14a35d3833746fcd84542ba671d6` (author's frozen submission). The semantic verdict below is independent of the author execution result recorded separately at the end.

The reviewed terminal is `LashofComparison.exists_comparison_of_homotopy_equivalences`. For arbitrary `K : SSet.{u}`, its original input is:

* `f₂ : K ⟶ A₂`, `φ₁ : K ⟶ B₁`;
* the supplied `h₂ : SSet.Homotopy (f₂ ≫ d₂) (φ₁ ≫ q)`;
* genuine vertical Kan fibrations `p,q`, a strictly commuting square, and actual simplicial inverse homotopies for each horizontal `dᵢ`;
* `KanComplex B₁` and `KanComplex B₂`.

It returns `f₁ : K ⟶ A₁`, **`f₁ ≫ p = f₂`**, and `h₁ : SSet.Homotopy (f₁ ≫ d₁) φ₁` with **`h₁.h ≫ q = h₂.h`**. The homotopy type supplies both exact endpoint equations. This is the desired equality on the entire original `K ⊗ Δ[1]`, not a class, a subdivision, or a replacement homotopy. No finiteness, Kan condition, or nonemptiness of `K` is added. All objects lie in the same arbitrary universe, as explicitly quantified.

## Why the reduction preserves the required data

1. **Mapping objects satisfy the point theorem's hypotheses.** In pinned Mathlib `Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/PushoutProduct.lean:143–162`, `[Fibration p]` gives `Fibration ((ihom K).map p)` for arbitrary `K`, and `[KanComplex B]` gives `KanComplex ((ihom K).obj B)`. Their proofs use the established pushout-product lifting theorem; there is no extra desired comparison or acyclic-fibration assumption. As in the point theorem, not requiring Kan instances on `A₁/A₂` is harmless strengthening relative to SourceContract.

2. **The horizontal equivalences remain actual simplicial homotopy equivalences.** `LashofSimplicialHomotopy.mapInternalHom` uses evaluation and the original homotopy, reassociating `K ⊗ ([K,X] ⊗ Δ[1])` before currying. Its two endpoint proofs give exactly `((ihom K).map f)` and `((ihom K).map g)`. Applying this to the four supplied inverse homotopies produces the required inverse homotopies for the mapping objects. The square is mapped by the functor composition law. No groupoid-equivalence premise is added to the terminal theorem.

3. **Vertices represent complete maps from the original K.** `LashofMappingParameters.vertexEquiv` is an actual equivalence `(K ⟶ X) ≃ ([K,X])₀`, and `vertexEquiv_comp` preserves postcomposition literally. Its injectivity is used to turn the point lift's vertex equality into `f₁ ≫ p = f₂`.

4. **Edges represent specified homotopies without quotienting.** `homotopyEdge` takes the Yoneda 1-simplex of `curry H.h`; its endpoint lemmas identify δ₁ with time 0 and δ₀ with time 1. `edgeHomotopy` uncurries that same 1-simplex. Both inverse laws are proved in `homotopyEdgeEquiv`, so neither direction discards parameter values or homotopy data. The `rel` fields proved by contradiction concern the empty relative subcomplex in Mathlib's ordinary `SSet.Homotopy` definition; they do not assert that `K` is empty.

5. **The final equality is exact.** The point theorem is applied to the mapping square with the edge corresponding to the original `h₂`. `Edge.ofEq` only aligns endpoint equalities and leaves its underlying simplex unchanged. After reconstructing `h₁`, `homotopyEdge_map_edge_eq_iff` uses naturality and injectivity of Yoneda and currying to conclude `h₁.h ≫ q = h₂.h`. There is no intervening homotopy-class quotient in this final decoding step. The point theorem already supplies the exact-edge correction reviewed separately.

No hidden assumption of a desired lift, prescribed triangle, equality of projected classes, or already realized regular family appears in these three source statements. The inverse homotopies are precisely the horizontal-equivalence data authorized by the contract, not substitutes for the sought conclusion.

## Execution evidence and scope

The existing `build-general/run-06.json` records exit 0; `run-06.log` prints only the terminal theorem's standard axioms `[propext, Classical.choice, Quot.sound]`. Earlier failed logs remain preserved. This review relies on that author build evidence; it is an independent semantic review, not a fresh kernel execution or a new transitive all-declaration audit.

The abstract arbitrary-K comparison is now supplied in the stated strong simplicial-homotopy-equivalence form. Application still requires the actual regular/formal germ simplicial objects, their restriction fibrations and horizontal equivalences, and extraction of one common spatial representative neighborhood. Those are not consequences of this theorem alone. No finite-handle realization, S2, or original manifold theorem is declared closed here.

The reviewer did not author these three proof modules. Only this Markdown file was written.
