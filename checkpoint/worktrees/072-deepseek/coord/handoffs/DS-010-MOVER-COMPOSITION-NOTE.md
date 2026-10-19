# DS-010 × accepted mover: the center-compression composition, with exact interfaces

Registry: `CX-ORIGINAL-CENTER-COMPRESSION: IN_PROGRESS — … final producer waits actual DS010 +
bounded mover and semantic/kernel checks.`  Both inputs now exist.  This note records their exact
interfaces and the composition, so the compression can be assembled without re-deriving either.

## Input 1 — actual DS-010 (this branch)

```lean
theorem DSFinitePointCell.exists_precompact_open_cell_containing_finite
    {M : Type*} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]
    (a : M) (S : Finset M) :
    ∃ u : E4 → M, Topology.IsOpenEmbedding u ∧
      ((S : Set M) ∪ {a}) ⊆ Set.range u ∧ IsCompact (closure (Set.range u))
```

(plus the `Set`-finite variant).  Proof commit `1605fe79`, variant `e21dcf80`, audit 29 declarations,
source `f8ea6ed0…`; envelope `coord/orchestrator/inbox/DS-010.json`.

## Input 2 — accepted mover (integration `782f2cbc`, review `4eb1699f`)

`research/git_codex/bounded_finite_point_move/development/attempt-04/BoundedFinitePointMove.lean`:

```lean
theorem exists_point_move (o : E4) {R : ℝ} {F : Set E4} (hF : F.Finite)
    {p q : E4} (hp : p ∈ ball o R \ F) (hq : q ∈ ball o R \ F) :
    ∃ h : E4 ≃ₜ E4, h p = q ∧ EqOn h id F ∧
      IsCompact (closure {x | h x ≠ x}) ∧ closure {x | h x ≠ x} ⊆ ball o R

theorem exists_finite_point_move (n : ℕ) (o : E4) {R : ℝ} {F : Set E4} (hF : F.Finite)
    (a b : Fin n → E4) (ha : Injective a) (hb : Injective b) (hfresh : ∀ i j, a i ≠ b j)
    (haBall : ∀ i, a i ∈ ball o R \ F) (hbBall : ∀ i, b i ∈ ball o R \ F) :
    ∃ h : E4 ≃ₜ E4, (∀ i, h (a i) = b i) ∧ EqOn h id F ∧
      IsCompact (closure {x | h x ≠ x}) ∧ closure {x | h x ≠ x} ⊆ ball o R
```

## Composition (the plan the compression's final producer can follow)

Data per the consumer target: metric E4-charted contractible `P`; injective `b : ι → P` with locally
finite singleton images; nonempty open end `E`; `{i | b i ∉ E}` finite.

1. **Cell** (DS-010): let `S := Finset.univ` of the finite outside set (plus the chosen anchor `a₀`,
   e.g. a point of `E`); obtain `u` with `S ∪ {a₀} ⊆ range u` and `closure (range u)` compact.
2. **Coordinates**: on `range u`, `u.symm` is defined; the outside centres give `a i := u.symm (b i)`
   ∈ E4 and the target positions `w i := u.symm (e i)` for chosen points `e i ∈ E ∩ range u` near
   the anchor (possible since `E` is open and `range u` contains `a₀`; finitely many choices).
3. **Mover** (accepted): take `o := 0`, `R` with all `a i, w i ∈ ball 0 R` and
   `F := {u.symm (points already in E)} ∪ {u.symm a₀}`; apply `exists_finite_point_move` to move
   `a i → w i` with support inside `ball 0 R`.
4. **Transport**: `H := u ∘ h ∘ u.symm` extended by the identity off `range u` (the standard
   open-embedding conjugation, as in DS-001's `ambientExtend`/`transplant` machinery) is a
   homeomorphism of `P` with compact support contained in `u '' closedBall 0 R` (compact), fixing the
   points already in `E` and moving every outside centre into `E`.
5. **Conclusion**: `IsCompact (closure {x | H x ≠ x})` and `∀ i, H (b i) ∈ E` — the compression
   target, with `H ≠ id` when at least one centre was outside `E`.

The mover's hypotheses (`p, q ∈ ball o R \ F`, `a i ≠ b j` freshness, injectivity) are exactly what
step 2/3 can arrange because the `w i` are chosen fresh and inside `ball 0 R`.

## Status

Input 1 is author-complete awaiting ingestion/review; input 2 is accepted.  This note claims **no**
proof of the compression (it is the registered `CX-ORIGINAL-CENTER-COMPRESSION` producer) — it only
records that the two accepted/submitted interfaces fit, with the exact statements.

## Hypothesis-satisfiability check (round 25)

Against the mover's literal hypotheses, the composition's step 2/3 can always arrange them:

* `F` finite: the coordinates of the centres already in `E` plus the anchor's coordinate — finite;
* `a i = u.symm (b i)` and `w i = u.symm (e i)` are in `ball 0 R \ F` for `R` large enough and the
  `e i` chosen **fresh**: since `E` is nonempty open and `a₀ ∈ E ∩ range u` (the cell is built
  through `a₀`), the set `u.symm (E ∩ range u)` is a nonempty open subset of E4, so it contains
  infinitely many points; pick distinct `e i` there, avoiding `F`'s coordinates and the `a j`;
* `hfresh : ∀ i j, a i ≠ b j`: arranged by the freshness choice (and `a i ∈ F` only for centres
  already in `E`, which are not moved);
* injectivity of `a`, `b`: the centres are distinct (injective `b`), and fresh choices keep `b`
  injective.

So the mover applies verbatim; only the freshness selection and a suitable `R` are needed, both
elementary.  (Still no claim of the compression's proof — that producer is registered to Codex.)

## Decision on implementing the transplant (round 28)

A draft of the conjugation/transplant lemma (`u ∘ h ∘ u.symm` extended by the identity, moved set
inside the compact `u '' closedBall 0 R`) was started as supporting machinery for the composition's
step 4.  It was **not completed and not committed**: the center-compression producer is the
registered task `CX-ORIGINAL-CENTER-COMPRESSION` (Codex), and implementing its core would violate
the project's no-duplicate-writer norm.  The draft was removed to keep the tree strictly compiled;
the composition note above documents the interfaces and the plan instead.

If the coordinator wants this branch to implement the transplant (or the whole composition), it can
be requested explicitly; the plan is ready.
