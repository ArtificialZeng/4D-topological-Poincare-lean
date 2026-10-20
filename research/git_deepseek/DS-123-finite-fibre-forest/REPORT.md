# DS123 finite q-fibre star forest

DeepSeek proved the exact primary contract in
`Poincare4D.FiniteFibreForest.exists_finite_fibre_star_forest`:

```lean
theorem exists_finite_fibre_star_forest (q : ι → κ) :
    ∃ r : ι → ι, ∃ E : Finset (ι × ι),
      (∀ i, q (r i) = q i) ∧
      (∀ i j, q i = q j → r i = r j) ∧
      (∀ i, r (r i) = r i) ∧
      (∀ i j, (i, j) ∈ E ↔ ∃ k, k ≠ r k ∧ i = r k ∧ j = k) ∧
      (∀ e ∈ E, e.1 ≠ e.2 ∧ q e.1 = q e.2) ∧
      (∀ i j, q i = q j ↔
        Relation.EqvGen (fun a b => (a, b) ∈ E) i j)
```

The binders are `{ι κ : Type*} [Fintype ι] (q : ι → κ)`.  There is no
`DecidableEq`, no supplied section, no assumed forest, and no assumed
`EqvGen` relation.  `#check` in `source/Audit.lean` confirms the exact type,
including `E : Finset (ι × ι)`.

## Proof route

1. `sectionOfRange q : Set.range q → ι` is one classical choice of a
   preimage for each value in `Set.range q`, with
   `sectionOfRange_spec : q (sectionOfRange q z) = z.1`.
2. `starRoot q i := sectionOfRange q ⟨q i, i, rfl⟩` is the root of the
   `q`-fibre of `i`.  `starRoot_spec` gives clause (1).  If `q i = q j`, the
   two subtype elements of `Set.range q` are equal by `Subtype.ext`, so the
   *same* section value gives `starRoot q i = starRoot q j` (clause (2)).
   Clause (3) is clause (2) applied to `starRoot_spec`.
3. `starEdges q` is the image of
   `Finset.univ.filter (fun k => k ≠ starRoot q k)` under
   `k ↦ (starRoot q k, k)`.  `mem_starEdges` proves the exact edge
   description of clause (4), both directions.
4. `starEdges_spec` reads an edge as `(starRoot q k, k)` with `k` a
   non-root: the first coordinate differs from the second, and
   `starRoot_spec` puts both in one fibre (clause (5)).
5. `eqvGen_starEdges_iff` proves clause (6).  For the forward direction,
   every point `i` is `Relation.EqvGen`-related to its root `starRoot q i`:
   either it is the root (reflexivity), or the actual edge
   `(starRoot q i, i)` is used with symmetry.  If `q i = q j`, then the two
   roots are equal by `starRoot_eq_of_eq`, so transitivity through the common
   root gives `i ~ j`.  For the backward direction, induction over
   `Relation.EqvGen` uses `starEdges_spec` for the `rel` constructor and the
   equivalence laws of equality for `refl`, `symm`, and `trans`.

The edge set is therefore constructed from the actual fibre decomposition;
neither a forest structure nor an `EqvGen` relation is assumed.

## Nonvacuity, source, and consumer

A concrete nonvacuous instance is `ι = Fin 4`, `κ = Bool`, with
`q 0 = q 1 = false` and `q 2 = q 3 = true`.  The construction chooses one
root in each two-point fibre and yields one star edge per fibre, for example
`(0, 1)` and `(2, 3)` when the chosen roots are `0` and `2`; then
`E.card = 2`.  This example is not formalized in the source.

This is the finite selection consumer identified by the root source diagnosis
for Freedman1982, printed pp. 440-441, finite boundary-component mergers.
`ι` is intended to index physical-end tail components and `q` their actual
inclusion into ambient closed-tail components.  The root now owns actual
closed-tail finite components (DS122) and true within-component paths, but
physical-end finiteness and smooth embedded arc/tube production remain
separate inputs and are not hidden here.  `E` selects finitely many same-fibre
component mergers; the root owns the original geometric realization.  This
does **not** prove handle exchanges, does not prove a `π0` injection, and
makes no geometric exchange claim.

## Build and audit receipts

- `build/FiniteFibreForest-001.json`, exit `1`: the first attempt failed at
  an eliminated witness name, a `simp` recursion-depth failure, and a
  `rw` pattern mismatch.  The failed source and log are retained.
- `build/FiniteFibreForest-002.json`, exit `0`: the corrected attempt
  compiled, with two unused-`simp`-argument warnings.
- `build/FiniteFibreForest-003.json`, exit `0`: final clean primary
  mathematics receipt, source SHA-256
  `880ac439a4d38e74c41cad11bd6a9fdbfadb0ba16f7c575898a55567b2842f95`,
  source stable before/after, olean SHA-256
  `dbf512a45bbe1c27b2e492d0450d61c1aaaae1d8e30a2da61fbaba6ec2d8d9b4`,
  log SHA-256
  `2113fbb1df3e972dc749a1bccfb1ed384769b61a17b382bcec8717d7241e74fc`,
  environment SHA-256
  `9e45a6f002a6a4f833d1e00afe26817effabd6c2a3b178aa3575c85048601f29`.
- `build/Audit-001.json`, exit `0`: all 14 owned declarations in module
  `FiniteFibreForest` were checked transitively.  Every dependency set is
  contained in `[propext, Classical.choice, Quot.sound]`; no owned axiom,
  `sorry`/`admit`, unsafe, partial, or `implementedBy` declaration was found.
  The audit also `#check`s the exact primary statement and each named helper.

The official Lean 4.35.0 toolchain was used at
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`.
The tested DS121 environment is copied and this task's own `objects`
directory is prepended; no dependency was rebuilt or downloaded.

## Optional cardinality

The optional secondary claim
`E.card = Fintype.card ι - Nat.card (Set.range q)` is **not** made.  This
handoff is primary-only: the available proof/audit steps were reserved for
the actual audit and READY handoff, as permitted by the dispatch.  There is no
cardinality theorem, axiom, or claim in the source or in this report.

## Scope

Only `research/git_deepseek/DS-123-finite-fibre-forest/` was written.  No root
mathematical source or other task/source directory was edited.  No Git commit
was made; Git remains for the guarded host.  No model or parallel subprocess
was run.  No dependency rebuild, download, public push, account, billing, or
runtime-bound change was made.  The original Poincare theorem is not claimed
complete.

Next step: the root consumer instantiates this finite selection for the
Freedman boundary-component mergers, with physical-end finiteness and smooth
embedded arc/tube production supplied separately by the root; no handle
exchange or broader geometric claim follows from this task alone.
