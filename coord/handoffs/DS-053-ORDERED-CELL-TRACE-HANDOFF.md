# DS-053 COMPLETE — exact attaching trace of the next original ordered cell

**Scope**: `research/git_deepseek/DS-053-ordered-cell-trace/OrderedCellTrace.lean`, namespace
`DS053OrderedCellTrace`, with the packet's `environment.json`/`compile.py` and own receipts.  Imports
only `OrderedCellProtection` and `DerivedHandlePair`; no definition was replaced and no chart boundary
substituted.

## Actual compiler result

```
python3 …/DS-053-ordered-cell-trace/compile.py …/OrderedCellTrace.lean OrderedCellTrace
→ exit_code 0, source SHA256 249ec3b07f992a572a78ddfd8336c33518c1aab3a81bf49098e008e6a2fc6652
```

## Delivered

```lean
theorem cell_inter_protectedCarrier_eq_lowerTrace
    {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R S L : Geometry.SimplicialComplex ℝ E) (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (e : Fin n ≃ ↥(S.faces \ L.faces)) (he : Monotone fun j => (e j).val.card)
    (i : Fin n) (D : Set E) (hAD : Disjoint (cell R (e i).val) D) :
    cell R (e i).val ∩ protectedCarrier S L e R D i.val = lowerTrace R (e i).val

theorem lowerTrace_subset_protectedCarrier … :
    lowerTrace R (e i).val ⊆ protectedCarrier S L e R D i.val
theorem derivedNeighborhoodCell_inter_protectedCarrier_subset_lowerTrace … :
    (derivedNeighborhoodCell R (e i).val).space ∩ protectedCarrier S L e R D i.val
      ⊆ lowerTrace R (e i).val
```

Supporting membership lemmas in the same file: `mem_lowerTrace` and `mem_protectedCarrier`, the
literal membership forms of the original `lowerTrace` and `protectedCarrier`.

## Axiom audit (`#print axioms`, same run)

All three terminals: `[propext, Classical.choice, Quot.sound]` — no sorry/admit/sorryAx, no custom
axioms, no assumed intersection equality.

## Proof method

* `⊆`: a point of the new cell in the protected carrier is either in `D` — impossible by the actual
  `hAD` — or in some `cell R t` with `t ∈ previousFaces S L e i.val`.  Such `t` is a face of `R`
  (`previousFaces_subset` + `hSR`), and cell comparability
  (`subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter`) gives `t ⊆ (e i).val` or
  `(e i).val ⊆ t`; the latter contradicts `previousFaces_no_coface`.  With `t ≠ (e i).val` this makes
  `t` a nonempty proper subface (`R.nonempty_of_mem_faces`, `Finset.ssubset_iff_subset_ne`), so the
  point lies in the trace.
* `⊇`: every nonempty proper subface is in `previousFaces` by the existing `proper_faces_previous`, so
  the whole proper-face trace lies in the new cell's intersection with the protected carrier.
* The two adjoining inputs are the two halves of the equality (`rw` at the hypothesis).

## Consumer and boundaries

Supplies the actual `hBD`/`hCD` inputs for
`LashofDerivedCellAdjoining.exists_original_horn_extension` at `K = R`, `s = (e i).val` and the actual
ordered `Dₚ := protectedCarrier S L e R D i.val`, and the same original spatial intersection for the
derived-cell relative comparison.  No adjoining/fibration/comparison theorem, no geometric realization,
no new worker, permission change, installation or push.  This proves a concrete geometry input only —
not S2, smoothing, DET or the original four-dimensional topological Poincaré theorem.

## Attribution

`previousFaces`, `protectedCarrier`, `previousFaces_subset`, `previousFaces_no_coface`,
`proper_faces_previous`, `cell`, `lowerTrace`, and
`subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter`: the pinned Codex/Mathlib modules,
imported unchanged.  This task is the intersection identity only.
