# DS-057 PARTIAL — 3 of the 7 conclusions proved; task NOT complete

**Scope**: `research/git_deepseek/DS-057-original-perforated-carrier/OriginalPerforatedCarrier.lean`,
namespace `DS057OriginalPerforatedCarrier`.  Import repaired (`OrderedManifoldCellOverlap` added) and
all section-variable hypotheses replaced by explicit theorem binders, per `CONTINUE.md` at `2b3711fe`.

## Delivered and independently consumed

`carrier_inter_top_cell` (commit `8cdc30b3`) — the low-prefix top-cell trace, **independent of the
top-cell charts `c` and radii `ρ`**:

```lean
theorem carrier_inter_top_cell
    (R S L) (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    (order : Fin n ≃ ↥(S.faces \ L.faces)) (he) (m)
    (hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4)
    (χ) (D) (hCell) (hDisj) (s : TopFaces S L) :
    manifoldCarrier R S L order χ D m ∩ (χ '' cell R s.val) = χ '' lowerTrace R s.val
```

Plus, in this continuation:

```lean
theorem original_disjoint_closedHole :                      -- conclusion 4
    Disjoint D (⋃ s : TopFaces S L, χ '' (c s '' closedBall 0 (ρ s)))
theorem original_sdiff_holes :                              -- conclusion 5
    D \ (⋃ s : TopFaces S L, χ '' (c s '' ball 0 (ρ s))) = D
```

Compiler: `python3 compile.py …/OriginalPerforatedCarrier.lean OriginalPerforatedCarrier` → exit 0.
Axioms for all three terminals: `[propext, Classical.choice, Quot.sound]`.  No sorry/admit/new axiom.

## Still missing (conclusions 2, 3, 6, 7 and the bundled terminal)

* Conclusion 2 (`Disjoint (A m) (⋃ closedHole)`): proof route is fixed and needs no manifold structure:
  for a point of `c s '' closedBall 0 (ρ s)` also lying in `cell R t` with `t ∈ previousFaces m`, the
  case `t = order j (j < m)` is excluded by `card t ≤ 4 < 5 = card s`, and the case `t ∈ L.faces` is
  excluded by downward closure of `L.faces` (`s.val ⊂ t ∈ L` would put `s.val ∈ L`).  Hence `t ⊆ s`
  properly and the overlap lies in `lowerTrace R s.val = c s '' sphere 0 1`, contradicting
  `‖z‖ ≤ ρ s < 1` via injectivity of `c s` (source `univ`).
* Conclusion 6 (shell as `χ '' (c s '' (closedBall 0 1 \ ball 0 (ρ s)))`): two image-difference steps
  with injectivity of `c s` and of `χ` on `χ.source`.
* Conclusion 7 (coverage of any original `C`): case split on the cell containing a point, using
  `hcut` and the fact that only card-five faces can be outside `previousFaces m`.
* Conclusion 3 (perforated identity): `manifoldCarrier_last`, `S.faces = previousFaces S L order m ∪
  TopFaces S L`, `Set.image_iUnion`, disjointness of distinct equal-cardinality whole cells
  (`disjoint_derivedNeighborhoodCell_space`) transported through `χ.injOn`, plus conclusions 2 and 4.
* Bundled `original_perforated_carrier` with the exact `TypeSmoke.lean` statement (seven conjuncts).

Nothing above is claimed, assumed, or axiomatised here.
