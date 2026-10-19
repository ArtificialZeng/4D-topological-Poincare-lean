# DS053 — exact attaching trace of the next original ordered cell

Prepared for root dispatch. No target theorem is proved by this packet.

| Field | Contract |
|---|---|
| Task | DS-053-ORDERED-CELL-TRACE |
| Author | Existing DeepSeek Desktop / `agent/deepseek` |
| Write scope | `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-053-ordered-cell-trace/` |
| Module | `OrderedCellTrace.lean` |
| Namespace | `DS053OrderedCellTrace` |
| Status | PREPARED; original target proposition and prerequisites type-checked |
| Proof / handoff SHA | None yet; author records actual SHA after completion |
| Verification | Official Lean 4.35.0 type-smoke exit 0; zero errors and warnings |
| Immediate consumer | Actual derived-cell relative comparison and original protected adjoining, with `Dₚ := protectedCarrier S L e R D i.val` |

## One primary theorem, preserving all original sets

```lean
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OrderedCellProtection
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DerivedHandlePair

open Set
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair

namespace DS053OrderedCellTrace

theorem cell_inter_protectedCarrier_eq_lowerTrace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R S L : Geometry.SimplicialComplex ℝ E)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (e : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (e j).val.card)
    (i : Fin n) (D : Set E)
    (hAD : Disjoint (cell R (e i).val) D) :
    cell R (e i).val ∩ protectedCarrier S L e R D i.val =
      lowerTrace R (e i).val

end DS053OrderedCellTrace
```

This is the literal original derived cell; the literal original previously
processed protection set; and the literal original proper-face trace. Do not
introduce alternative definitions, substitute a chart's boundary, assume the
desired intersection equality, or replace the finite order by a freely chosen
set of faces. The two imports above suffice for the successful type smoke.

The hypotheses are already supplied by the real selection/order machinery:
`S.faces ⊆ R.faces`, `L.faces ⊆ S.faces`, the actual enumeration `e` monotone
in cardinality, and the selected cell's disjointness from the original `D`.
This elementary intersection statement needs no additional dimension bound,
manifold structure, compactness, or closedness hypothesis. Finite `e` is kept
exactly; `i : Fin n` is the actual next cell.

Optional directly useful terminal corollaries, only if convenient in the
same proof file, are the two original adjoining inputs:

```lean
lowerTrace R (e i).val ⊆ protectedCarrier S L e R D i.val
(derivedNeighborhoodCell R (e i).val).space ∩
  protectedCarrier S L e R D i.val ⊆ lowerTrace R (e i).val
```

The main equality is the deliverable. Do not expand into a library of renamed
set equalities merely to increase terminal counts.

## Direct proof inputs, already available

Let `C = /Users/zeng/Lean4D-worktrees/codex`. Exact source hashes, full commits,
and inherited import-object paths are recorded in `source-manifest.json`.
Bounded reading only:

1. `C/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/EdwardsKirby/OrderedCellProtection.lean`
   - `previousFaces`, `protectedCarrier` are the actual definitions.
   - `previousFaces_subset S L e hLS i.val` places every old face in `S.faces`.
   - `previousFaces_no_coface S L e he i` rules out `(e i).val ⊆ t` for old `t`.
   - `proper_faces_previous S L e he i ht hts` puts every proper nonempty subface in the old set.
2. `C/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/EdwardsKirby/DerivedHandlePair.lean`
   - `lowerTrace R s` is `cell R s` intersected with the union of original
     `cell R t` over nonempty proper subfaces `t ⊂ s`.
   - `lowerTrace_eq_preceding_filtration` is already proved, but does not
     identify an arbitrary prefix of the actual relative order.
   - Imported existing theorem:
     `DifferentialGeometry.Topology.PiecewiseLinear.subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter`.
     Its complete compiled signature appears in `type-smoke-output.txt`.
3. `C/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/EdwardsKirby/FiniteCellSelection.lean`
   - `cell R s := (derivedNeighborhoodCell R s).space`.
   - `exists_protected_cell_selection` supplies the real original cell/D
     disjointness for every selected face outside `L`.

Proof direction guidance: if a point is in the new cell and the old protected
set, the `D` case contradicts `hAD`. Otherwise select an old face containing
that point. Existing cell-intersection comparability and the no-coface lemma
force that face to be a proper subface of the new one. Conversely every proper
nonempty subface is previous by the existing ordered-face theorem. These are
suggestions for implementing the new connection, not replacement assumptions.

## Concrete consumer and non-duplication

`C/research/git_codex/derived_cell_protected_adjoining/DerivedCellProtectedAdjoining.lean`,
`LashofDerivedCellAdjoining.exists_original_horn_extension`, currently takes
the actual `hBD : lowerTrace K s ⊆ Dₚ` and
`hCD : (derivedNeighborhoodCell K s).space ∩ Dₚ ⊆ lowerTrace K s`.
For `K=R`, `s=(e i).val` and the actual ordered `Dₚ`, DS053 supplies both from
the already-produced selection data. Root's new derived-cell relative
comparison consumes the same original spatial intersection; do not edit or
implement that comparison.

Already inspected; do not re-prove:

- `ProtectedFaceComparison.expanded_carrier_fixed_faces_iff_trace` concerns
  points in an expanded chart's `recombine` image. It is not the requested
  equality of the whole original sets.
- `FiniteCompactDeformation.exists_ordered_cell_operator` derives
  `lowerTrace ⊆ V` internally, then uses protected-chart boundary data. It
  does not export the present original intersection identity.
- The ordered carrier's successor formula, finite enumeration, selection,
  compactness and closedness already exist in `OrderedCellProtection`.
- The bounded search also checked the actual
  `derived_cell_protected_adjoining`, `ordered_protected_globalization`, and
  `finite_grid_handle_assembly` sources, and the relevant canonical
  Protected/Ordered/Finite files. No complete original intersection API was
  found. `comparison_lifting/FiniteHandleConsumer.md` §3 lists precisely this
  connection as a derivation target, not an existing theorem.

Mathematical provenance: this is the explicit elementary consequence of the
existing derived-neighborhood-cell comparability theorem, the original
relative face order, and original protected-cell selection. It supplies the
attaching-pair correspondence needed by the source-backed Lashof finite
comparison consumer (`FiniteHandleConsumer.md` §§3–5). No unverified new
quotation or new geometric recognition theorem is being asserted.

This task is not a regular/formal comparison theorem, parameter realization,
zero/one-handle union, prism gluing, smoothing, DET, or final Poincare proof.
Those are owned elsewhere. Stop after this equality and its immediate
consumer subsetting facts; no new task invention or whole-project scan.

## Build and handoff

Prepared environment inherits the proven DS052 official4.35 object bank,
prepending only your new DS053 object directory. The actual original types
and all named prerequisites imported in a 3.08-second successful type smoke;
no inherited producer was rebuilt. See `type-smoke-receipt.json`.

```sh
python3 /Users/zeng/Lean4D-worktrees/integration/coord/dispatch/deepseek-ordered-cell-trace/compile.py \
  /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-053-ordered-cell-trace/OrderedCellTrace.lean \
  OrderedCellTrace
```

Append `#print axioms DS053OrderedCellTrace.cell_inter_protectedCarrier_eq_lowerTrace`
and queries for any substantive extra terminal. Actual proof must compile
with only the standard three axioms and no `sorry`, `admit`, or custom axiom.
Record exact source SHA and actual successful receipt. Commit the proof,
then a handoff naming its real commit and consumer boundary. No routine
whole-library rebuild, GUI operation, new worker, public push, or mathematical
acceptance claim is part of this task. Root alone handles formal dispatch.
