# DS054 — select the actual finite low-index prefix

Task ID DS-054-LOW-INDEX-CUT. Owner existing DeepSeek Desktop, agent/deepseek.
Exclusive scope /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-054-low-index-cut/.
Module LowIndexCut.lean, namespace DS054LowIndexCut.
Status PREPARED, no proof or author commit claimed.

## Precise target

Using the exact original complexes S,L, actual order e:Fin n ≃ (S.faces\L.faces), and its monotonicity in cardinality, prove:

```lean
theorem exists_original_low_index_cut
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S L : Geometry.SimplicialComplex ℝ E) {n : ℕ}
    (e : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (e j).val.card) :
    ∃ m : ℕ, m ≤ n ∧
      (∀ i : Fin n, i.val < m ↔ (e i).val.card ≤ 4) ∧
      previousFaces S L e m = L.faces ∪
        {t | t ∈ S.faces ∧ t ∉ L.faces ∧ t.card ≤ 4}
```

TypeSmoke.lean checks the exact original target proposition. Do not change the enumeration or original previousFaces; no hSR/hLS, manifold, top-dimensional coverage, or comparison hypotheses are needed. Empty order must work. There is no theorem that all selected faces have cardinality at most four: in four dimensions the remaining five-vertex faces are deliberately left for top-cell holes.

## Concrete consumer

Root's actual finite comparison uses DerivedCellRelativeComparison (0b6eba2f), actual manifoldCarrier (d33c7f33), and DS053 (95a01ee5). It proves comparison along original prefixes whose added cells have cardinality ≤4. Your theorem chooses the actual final prefix without assuming all original cells are low-index; its exact previousFaces formula identifies the entire resulting low-index union. Root owns this comparison and all chart geometry; do not re-prove them.

## Bounded inputs and proof direction

Read only the original previousFaces definition in codex/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/EdwardsKirby/OrderedCellProtection.lean and RelativeFaceOrder.lean. No such cutoff is exported there. Existing generic grid/ordered protected globalization handles arbitrary old prefixes and is not this cutoff. Mathlib finite monotone initial-segment results may be reused if convenient. One direct route: choose the first i with card>4, else n; monotonicity shows exactly earlier indices have card≤4. The set identity follows by e.surjective and this iff. Do not build a generic order library or wrapper collection.

## Validation and handoff

Copy prepared environment/helper to your own scope or invoke packet compile.py; only compile the new file. Official Lean4.35 already imported the exact signature, inherited objects read-only. Add #print axioms DS054LowIndexCut.exists_original_low_index_cut, require standard three axioms only, no sorry/admit/custom axioms. Record ACK, actual Lean/receipt, proof commit and handoff. No routine peer wait, full rebuild, newworker, session reinstall/restart or publicpush.
