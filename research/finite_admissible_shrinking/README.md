# Complete finite admissible right-fiber shrinking

Source: `formal435/Poincare4D/FiniteAdmissibleShrinking.lean`.

The final theorem is

```
AdmissibleDiagram.exists_finite_right_shrinking
  (d : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)
  (hN : IsOpen N) (hRN : d.relation ⊆ N) (hε : 0 < ε) :
  ∃ d', d'.r = d.r ∧ d'.relation ⊆ N ∧
    ∀ y, diam (rightFiber d'.relation y) < ε.
```

The finite cells, local replacements, and finite induction are actual proved
constructions. No shrinking-step field, finite-replacement existence premise,
or per-step global fiber-diameter bound is introduced.

## Finite induction

`exists_clear_finite_disjoint_cells` performs an actual `Finset` induction.
Each cell has a fixed compact core lying in its open chart ball. Those cores
need not equal the current singular traces, so the same compact cores are
valid throughout the induction.

At a selected cell `B_i`, `automaticSingleCell` constructs the next actual
admissible diagram and clears its entire specified core from the left-only
singular part. It also gives monotonic decrease of that part and the complete
protected base/preimage properties.

For every remaining `B_j`, pairwise disjointness gives `B_j ∩ B_i = ∅`.
The proved `ProtectedFibers` result, using both protected hypotheses over
`B_iᶜ`, proves

```
closure (SingularValues s_new) ⊆ closure (SingularValues s_old) ∪ B_i.
```

Thus `B_j` remains disjoint from the target singular closure. Protection over
`B_j` itself gives exact equality of its target preimages. Together with the
unchanged source map this transports the entire old `B_j` fiber rectangle
into the new stage. These are precisely the hypotheses required for the
recursive automatic replacement. Monotonicity of the left-only part preserves
every core cleared by an earlier step.

The induction returns the unchanged source base map, relation containment in
the same `N`, monotonicity of the left-only part, and avoidance of every fixed
core in the finite family.

## Derived cell family and global estimate

For the final theorem, set `δ = ε/2` and use the proved
`exists_shrinking_cell_cover` to choose actual finitely many disjoint flat
cells covering

```
K = LargeFiberValues d.r δ ∩ (SingularValues d.r \ SingularValues d.s).
```

`large_leftPart_cell_trace` proves that each fixed core `K ∩ B_i` is compact
and lies in its open cell interior. Applying the finite induction clears all
of them. Since they cover `K` and the final left-only part is contained in
the original part, the final left-only part misses every large source value
at scale `δ`. The source map is exactly unchanged, so these are also the
final large values.

`AdmissibleDiameter.rightFiber_diam_lt_of_half_large_leftPart_empty` supplies
the uniform strict diameter estimate: common singular values already have
singleton relation fibers by the exact common graph, while all other relation
fibers have every pair at distance below `ε/2`.

This is the complete finite one-sided shrinking step for the primitive
admissible-diagram interface with its explicit collared flat-neighborhood
input. It does not by itself perform the infinite alternating construction,
identify every literature tameness convention, or prove the original
four-manifold recognition theorem.

## Verification

`lake build Poincare4D.FiniteAdmissibleShrinking` succeeded on Lean 4.35.0-rc3,
3434 jobs, without warnings or errors. Both the finite induction and the
final shrinking theorem were queried with `#print axioms`: only `propext`,
`Classical.choice`, and `Quot.sound` occur. The source contains no `sorry`,
`admit`, new axiom, `opaque`, or `unsafe` declaration.

The exact command, version, and source/dependency hashes are in `build.json`.
Actual outputs and audit inputs are in `build.log`, `AxiomAudit.lean`,
`axioms.log`, and `axioms.json`. The source is frozen; no existing module or
main aggregate was edited by this worker.
