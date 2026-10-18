# Independent semantic review: exact point comparison

2026-10-19. Verdict: **no mathematical semantic blocker found for the point case in SourceContract §2**. This review reads the four requested proof sources and their directly used lifting/quotient definitions. It does not recompile, hash objects, audit the library, or certify the full parameterized theorem.

Target: `LashofComparison.exists_point_comparison_of_homotopy_equivalences` in `KanPointComparison.lean:92`.

The actual assumptions are genuine vertical Kan fibrations `p : A₁ ⟶ A₂`, `q : B₁ ⟶ B₂`, a strictly commuting square, horizontal maps with supplied simplicial homotopy inverses, `KanComplex B₁`, `KanComplex B₂`, and the original vertices `a₂`, `b₁` and edge `h₂ : Edge (d₂ a₂) (q b₁)`. The terminal statement has no desired comparison-class, chosen representative, triangular filler, or regular-extension assumption.

The output supplies `a₁`, the literal equality `p a₁ = a₂`, and `h₁ : Edge (d₁ a₁) b₁`, with `(h₁.map q).edge = h₂.edge`. The edge type records both required endpoints. Equality of its underlying 1-simplex is equality of the actual maps `Δ[1] ⟶ B₂` under Yoneda, not just equality of path classes. Together with the standard point/product identification, this is SourceContract's `K=Δ[0]` conclusion. It is not a claim about the two-point sphere `S⁰`.

The proof needs fewer Kan-object assumptions than the source contract; omitting `KanComplex A₁/A₂` is harmless strengthening. Their vertical map's horn lifting supplies what is used.

## Checked dependency steps

1. **Horizontal hypotheses are correctly oriented.** For each `d : A ⟶ B`, `r : B ⟶ A`, the hypotheses are homotopies `d ≫ r ~ 𝟙 A` and `r ≫ d ~ 𝟙 B`. `SimplicialHomotopyGroupoid` constructs a natural isomorphism from the actual vertex edges of each homotopy. Its two edge-prism triangles prove naturality on edge generators; the induction handles inverses and composites. The resulting equivalence has the original `mapFundamentalGroupoid d` as its forward functor. Thus top essential surjectivity and bottom full/faithfulness are derived, not newly assumed at the terminal theorem.

2. **The categorical comparison supplies the class.** `LashofComparison.exists_comparison_lift` uses ordinary isomorphism lifting, top essential surjectivity, and bottom full/faithfulness. `LashofComparison.kan_hasIsoLifting` derives that vertical lifting from actual 1-horn lifts, including reversed edges and compositions. The strict object equality descends to `p.app _ a₁ = a₂`; it is not merely an isomorphism to `a₂`.

3. **Single-edge representatives are constructed.** `LashofKanRepresentatives.homMk_surjective` fills an outer 2-horn for inverses and an inner 2-horn for composites, then uses the fundamental-groupoid induction. Its only geometric premise is the Kan condition on `B₁`.

4. **Class equality really yields a triangle.** `LashofKanExactEdge.exists_homotopy_triangle_of_homMk_eq` maps the fundamental groupoid to Mathlib's actual `HomotopyCategory₂`. It proves every arrow there invertible using the constructed inverse triangles, which licenses this groupoid-valued descent. `Quotient.exact` then gives `HomotopicL e b`. I checked the pinned definition: this is literally `Nonempty (CompStruct e (Edge.id y) b)`, not an unspecified transitive closure or a postulated comparison of constructions. No faithfulness of the descent functor is required: equality is only transported forward.

5. **The correction preserves endpoints and the selected edge.** `exists_exact_edge_lift` feeds that triangle to `exists_right_homotopy_lift`, with the other supplied horn edge the constructed degenerate edge at the original target. The resulting diagonal retains the source and target of the original lifted edge, maps exactly to the supplied base edge, and preserves its upstairs groupoid class. Endpoint transports in `KanPointComparison` change equality proofs, not the underlying base 1-simplex. The final `.edge` equality therefore remains the original `h₂.edge`.

The naming “right homotopy lift” versus Mathlib's `HomotopicL` causes no defect: both code paths explicitly use the same triangle `CompStruct e (id target) b`.

## Evidence and limits

I read existing `build-point/run-05.json` and `.log`: official Lean 4.35.0, exit 0; two `letI` style warnings; the three printed point-comparison declarations depend only on `propext`, `Classical.choice`, `Quot.sound`. These are author execution records, not a fresh independent kernel run. No extra audit was performed.

This closes the abstract point/selected-edge comparison. It does not yet give the theorem for arbitrary `K`, construct the actual regular/formal germ complexes and their comparison equivalences, or extract equality on one common spatial neighborhood of raw representatives. It therefore does not by itself close finite-handle realization, S2, or the original manifold theorem.

Independence: reviewer did not author these four proof modules; earlier API/specification notes were advisory. Only this review file was written.
