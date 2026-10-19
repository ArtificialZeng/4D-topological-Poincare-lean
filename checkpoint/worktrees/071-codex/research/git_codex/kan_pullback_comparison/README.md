# CX-KAN-PULLBACK-COMPARISON

Author: Codex `/root/boundary_consumer_packet`.

## Actual proved contract

For original spans `p : A ⟶ C`, `g : B ⟶ C`, `p' : A' ⟶ C'`,
`g' : B' ⟶ C'`, suppose all six simplicial sets are Kan, `p` and `p'`
are Kan fibrations, and `a : A ⟶ A'`, `b : B ⟶ B'`, `c : C ⟶ C'`
commute with both structure maps. Each of `a,b,c` has supplied actual
simplicial inverse data: an inverse map and both genuine `SSet.Homotopy`s.

`LashofKanPullbackComparison.exists_pullback_homotopy_equivalence` constructs
an inverse to the literal Mathlib
`pullback.map p g p' g' a b c sqA sqB`, with both original interval homotopies.
There is no fibration hypothesis on `g` or `g'`, no supplied pullback inverse,
no right-properness premise, and no unimplemented Quillen ModelCategory instance.
`comparisonGoal` proves the exact statement recorded in the original contract.
The contract file itself only defines that proposition; the terminal file proves it.

## Proof and exactness

1. `PullbackHomotopyTools`: actual postcomposition, internal-Hom inverse data,
   mapping fundamental-groupoid equivalence, and literal compatible homotopy
   gluing by the strict pullback universal property. Fullness supplies an
   actual original source homotopy with the prescribed image *class*.
2. `PullbackRightInverse`: the existing genuine Lashof comparison supplies
   the A-component inverse, while preserving the chosen B-component's base
   homotopy exactly. They therefore define a strict pullback map and a genuine
   right inverse homotopy.
3. `PullbackHomotopyReflection`: lift both projected homotopy classes using
   fullness. Faithfulness of the base comparison and the two commuting squares
   imply equality of their base path classes. The already proved actual Kan
   edge correction turns that equality into literal equality of the projected
   edges, hence of the full homotopy maps. Only then are they glued into the
   original pullback. Path arrows retain actual endpoint information; class
   equality is never used to assert literal homotopy equality without lifting.
4. `KanPullbackComparison`: precompose the right inverse homotopy with the
   original pullback map and apply the reflection result to produce the left
   inverse homotopy. Unpack both into the consumer terminal.

The argument works for arbitrary original simplicial parameter objects in the
reflection step. It does not assume the pullback object is already Kan.
The six-Kan contract is retained; some subsidiary lemmas need fewer of them.

## Sources, reuse, and consumer

The comparison input is the project's already proved
`LashofComparison.exists_comparison_of_homotopy_equivalences`
(`comparison_lifting/GeneralComparison.lean`, Lashof Aarhus notes printed p.306).
The exactness input is
`LashofKanExactEdge.exists_exact_edge_lift`; the mapping-space and groupoid
facts are their existing actual Mathlib-based interfaces. These dependencies
were read at their consumed interfaces and reused, not re-proved or rebuilt.

The actual consumer is `higher_handle_descent`: the original regular/formal
closed-overlap pullback squares, their three actual differential equivalences,
and the regular/formal equator-to-half restriction fibrations. Those geometric
and germ-specific premises must be supplied separately. No instance of them,
whole-handle theorem, smoothing, DET or final Poincare theorem is asserted here.

## Build evidence

Official Lean 4.35.0 compiled all five new modules, with zero errors/warnings in
the final receipts. Fourteen public proof/definition axiom queries report only
`propext`, `Classical.choice`, `Quot.sound`. See `author-verification.json` for
exact current source hashes and successful receipt paths. The inherited library
was not rebuilt. Failed development attempt logs remain explicit history and
are not counted as successful receipts.

To reproduce new modules only, use `python3 compile.py` followed by their names
in the order listed in `author-verification.json`. `environment.json` records
the actual official compiler and inherited local `LEAN_PATH`.

This is author-verified mathematical development. Independent semantic review
belongs at the next assembled higher-handle milestone; it has not been silently
claimed by successful compilation. No existing source was edited or public push made.
