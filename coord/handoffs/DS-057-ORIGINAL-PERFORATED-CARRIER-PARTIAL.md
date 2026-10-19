# DS-057 INCOMPLETE — original perforated carrier (honest status, no claim of proof)

**Status: NOT DELIVERED.**  No theorem of the contracted seven-conjunct package is claimed proved.
The ACK is at `89ac42e3`; the scratch proof attempt does not compile and is not committed.

## What was established (mathematical analysis, not Lean-verified)

1. **The contracted statement is provable from the listed hypotheses.**  The only apparently
   problematic case is fact 2 (`Disjoint (A m) (⋃ closedHole)`) when a point of a selected top
   cell `c s '' closedBall 0 (ρ s)` also lies in `cell R t` for some `t ∈ previousFaces m` with
   `s.val ⊂ t`.  For `t = order j` with `j < m` this is impossible because `card t ≤ 4 < 5 = card s`.
   For `t ∈ L.faces` it is impossible because `L.faces` is **downward closed** (`SimplicialComplex.down_closed`),
   so `s.val ⊂ t` would put `s.val ∈ L.faces`, contradicting `s ∉ L.faces`.  Hence in every case
   `t ⊆ s` with `t ≠ s`, so the overlap is exactly inside `lowerTrace R s.val`, and the radius
   `ρ s < 1/2 < 1` contradicts `c s '' sphere 0 1 = lowerTrace R s.val` via injectivity of `c s`
   (source `univ`).  No missing geometric hypothesis is needed and no manifold structure on `R`
   is required for this step.
2. Fact 1 (low-prefix trace) follows from `manifoldCarrier_mono` + the existing
   `LashofOrderedManifoldCells.manifoldCarrier_inter_cell` at the index of the top face (which is
   `≥ m` by the DS054 cut), and from `S.down_closed`/`Finset.card_lt_card`/`hcut` for the reverse
   inclusion.
3. Facts 4 and 5 are immediate from `hDisj` (the holes are contained in `χ '' cell R s.val`).
4. Fact 6 is an image-difference computation using injectivity of `c s` (source `univ`) and of `χ`
   on `χ.source`, together with `hunit`/`hsphere`.
5. Fact 7 is a case split on `C ⊆ ⋃ t ∈ S.faces, cell R t`: a point is either in a low-prefix cell
   (hence in `A m`) or in a card-five selected cell, where exclusion from the closed holes puts it in
   the shell.
6. Fact 3 reduces to `manifoldCarrier_last` plus `S.faces = previousFaces S L order m ∪ TopFaces S L`
   (using `hcut` and `hcard`), `image_iUnion`, the disjointness of distinct equal-cardinality cells
   (`disjoint_derivedNeighborhoodCell_space`) transported through `χ`'s `injOn`, and facts 2 and 4.

## What blocked the Lean delivery

The scratch file `OriginalPerforatedCarrier.lean` was written with a single section `variable` block
and failed to compile in a way I could not resolve inside this session's remaining budget: Lean reported
`Unknown identifier hcut` / `hDisj` inside theorems whose section variables were demonstrably in scope
for the preceding definition, and `manifoldCarrier_inter_cell` needed an import of
`OrderedManifoldCellOverlap` that the packet's smoke imports do not include.  Neither issue is
mathematical; both are elaboration/plumbing problems.

## Next step for whoever continues

* Import `OrderedManifoldCellOverlap` explicitly (the packet says its object is in the prepared bank);
  the smoke's four imports do not bring `manifoldCarrier_inter_cell` into scope.
* Avoid one giant section `variable` block: pass `hcut`, `hDisj`, `he`, `hCell` explicitly to the
  helper lemmas, or split the lemmas into separate files/sections; the scoping failure above suggests
  Lean silently dropped some binders of the long `variable` command.
* Then prove facts in the order 4, 5, 6, 1, 2, 7, 3 using the routes recorded above.

No `sorry`, `admit`, new axiom or weakened statement is present anywhere, because nothing is claimed.
