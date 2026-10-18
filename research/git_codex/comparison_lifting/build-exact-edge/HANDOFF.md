# Exact Kan edge correction — actual normal build PASS

`KanExactEdge.lean` is 122 lines, SHA256 `7a5770a1b6361e87e932906d4961b25f34a678e74daaadb0dfcee17e93f222df`. `main-04.json`/`.log` record official Lean4.35, **exit0**, 2.403 seconds, no diagnostics, and actual terminal axioms `[propext, Classical.choice, Quot.sound]` for both public theorems. No independent/all-owned audit or historical-closure rebuild was performed. All failed elaboration attempts are retained; the passing source is unchanged afterwards.

The consumer is:

```lean
LashofKanExactEdge.exists_exact_edge_lift
  (p : E ⟶ B) [Fibration p] [KanComplex B]
  (e : Edge x y) (b : Edge (p.app _ x) (p.app _ y))
  (h : FundamentalGroupoid.homMk (e.map p) = FundamentalGroupoid.homMk b)
-- ∃ e' : Edge x y, e'.map p = b ∧
--   FundamentalGroupoid.homMk e' = FundamentalGroupoid.homMk e
```

The endpoints are the same x,y. The actual projected edge equals the supplied b; it is not merely the same groupoid class. No single-edge representative, triangle, chosen lift or desired correction is assumed. Kan E need not be separately assumed; the proof only uses Kan B and the genuine fibration p.

Proof: root's actual inverse-triangle producer gives right inverses for all arrows of the edge-homotopy quotient HC₂. Taking a right inverse again and associating gives two-sided inverses. The actual free fundamental groupoid then maps into this groupoid via `FundamentalGroupoid.desc`; a supplied class equality maps to HC₂ equality. `Quotient.exact` supplies an actual `CompStruct (e.map p) (Edge.id _) b`. Existing `KanPathLifting.exists_right_homotopy_lift` lifts that triangle, retaining both endpoints and producing the literal projection b. The upstairs triangle also preserves the original edge class.

The intermediate public theorem `exists_homotopy_triangle_of_homMk_eq` exposes the actual triangle. This is a one-way bridge into HC₂; it does not assert an unproved equivalence between Mathlib's two homotopy-category constructions.

Environment: use the **exact** `LEAN_PATH` in `environment.json` / `main-04.json`, with official Lean core first, then this build's `objects` before older Mathlib namespaces. The private object prefix combines existing read-only support aliases with three newly compiled unchanged Mathlib sources: `Quasicategory.TwoTruncated`, `Quasicategory.Basic`, `Quasicategory.TwoTruncatedQuasicategory`. The root's frozen `KanSingleEdge` and `KanComplex` output are reused via read-only aliases; they are not recompiled by this task. No shared source/cache is changed.

For downstream normal development:

```sh
# Read LEAN_PATH from build-exact-edge/environment.json.
# Prepend your own flat object directory if it does not shadow Mathlib.
# import KanExactEdge
```

This closes only selected-edge representative correction. It supplies neither local derivative homotopy equivalences nor actual regular/formal restriction fibrations for geometric germ complexes, and makes no S2/global immersion claim. Root owns combined comparison and geometric instantiation.
