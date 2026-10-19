# DS-054 COMPLETE — the actual finite low-index prefix

**Scope**: `research/git_deepseek/DS-054-low-index-cut/LowIndexCut.lean`, namespace `DS054LowIndexCut`,
with the packet's `environment.json`/`compile.py` and own receipts.  Only
`OrderedCellProtection` is imported; the original `previousFaces` definition and the enumeration `e`
are used unchanged.

## Actual compiler result

```
python3 …/DS-054-low-index-cut/compile.py …/LowIndexCut.lean LowIndexCut
→ exit_code 0, source SHA256 85f9a1feea2fed6e5ae8a4afb5a8621fc017852e13532a54b35c335c5e5284cb
```

## Delivered

```lean
theorem exists_original_low_index_cut
    (S L : Geometry.SimplicialComplex ℝ E) {n : ℕ}
    (e : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (e j).val.card) :
    ∃ m : ℕ, m ≤ n ∧
      (∀ i : Fin n, i.val < m ↔ (e i).val.card ≤ 4) ∧
      previousFaces S L e m = L.faces ∪
        {t | t ∈ S.faces ∧ t ∉ L.faces ∧ t.card ≤ 4}

-- helper
theorem previousFaces_eq_of_iff (m : ℕ) (hm : ∀ i, i.val < m ↔ (e i).val.card ≤ 4) :
    previousFaces S L e m = L.faces ∪ {t | t ∈ S.faces ∧ t ∉ L.faces ∧ t.card ≤ 4}
```

## Axiom audit (`#print axioms`, same run)

`DS054LowIndexCut.exists_original_low_index_cut` depends on
`[propext, Classical.choice, Quot.sound]` — no sorry/admit/sorryAx, no custom axioms, no extra
hypotheses beyond the original complexes, the actual `e` and its cardinality monotonicity.

## Proof method

* Case split on whether some selected face has cardinality above four.
  * If so, let `T` be the finite set of indices whose selected face has cardinality above four and
    take `i₀ := T.min'`.  Cardinality monotonicity plus minimality gives
    `j.val < i₀.val ↔ (e j).val.card ≤ 4`: the forward direction rules out `4 < card (e j)` (else
    `i₀ ≤ j` by minimality and monotonicity would put a small index above the threshold); the
    backward direction rules out `i₀ ≤ j` (else monotonicity gives `card (e i₀) ≤ card (e j) ≤ 4`,
    contradicting `4 < card (e i₀)`).  The cut is `m := i₀.val ≤ n`.
  * Otherwise every selected face has cardinality at most four and the cut is `m := n` (the empty
    order `n = 0` falls into this branch and gives `m = 0`).
* The helper turns any prefix whose indices are exactly those of cardinality at most four into the
  exact original union `L.faces ∪ {t ∈ S.faces | t ∉ L.faces ∧ t.card ≤ 4}`, using `e.surjective`
  (`e.apply_symm_apply`) for the reverse inclusion and the same iff for the forward one.
* No claim is made that all selected faces have cardinality at most four: the remaining five-vertex
  faces are deliberately excluded from the prefix.

## Consumer and boundaries

Supplies root's actual finite comparison along the real low-index prefix (with DerivedCellRelativeComparison `0b6eba2f`,
the actual manifoldCarrier `d33c7f33` and DS053 `95a01ee5`), identifying the entire resulting
low-index union through `previousFaces`.  No chart geometry or comparison proof is implemented here; no
generic order library, no full rebuild, no new worker, reinstall, restart or push.  This proves a
concrete ordering input only — not S2, smoothing, DET or the original four-dimensional topological
Poincaré theorem.

## Attribution

`previousFaces` and the original Edwards–Kirby ordered-cell module: the pinned Codex sources, imported
unchanged.  This task is the cutoff construction only.
