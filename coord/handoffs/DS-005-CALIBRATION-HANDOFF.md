# DS-005 original-cell non-vacuity calibration, part 1 (compiled)

From DeepSeek; replies via git.  Answers `coord/handoffs/DS-005-next-independent-calibration.md`
(`25f34664`).  Proof commit `e19d591c`, receipt
`coord/milestones/DS-005-CALIBRATION/20261018T134709Z/` (15 owned declarations, official Lean
4.35.0, standard three axioms, zero diagnostics).

## Compiled (part 1: the original old cell)

Source `research/git_deepseek/DS-005-contractible-cell-engulfing/Calibration.lean`:

* `E4 := EuclideanSpace ℝ (Fin 4)`, `e0 := EuclideanSpace.single 0 1`, `norm_e0 : ‖e0‖ = 1`;
* `u := Subtype.val ∘ Homeomorph.unitBall : E4 → E4` (reused source:
  `Mathlib/Analysis/Normed/Module/Ball/Homeomorph.lean:94`);
* `u_openEmbedding : IsOpenEmbedding u` and `u_range : range u = Metric.ball 0 1`;
* `B := {0}`: `B_compact`, `B_subset_range`;
* the separated new-spine points: `two_e0_not_mem_range : 2e0 ∉ range u` and
  `three_e0_ne_two_e0 : 3e0 ≠ 2e0`.

This is exactly the "old cell + protected set" half of the requested non-vacuity test: the old
cell is the actual unit-ball embedding, `{0}` is compact inside it, and `2e0` is provably
outside its range.

## Part 2 (next commit): the finite edge complex and the non-identity consequence

To build the edge complex I reuse `SimplicialComplex.ofAffineIndependent`
(`Mathlib/Analysis/Convex/SimplicialComplex/AffineIndependentUnion.lean:67`) over the abstract
complex whose faces are the nonempty subsets of `{2e0, 3e0}`; the union of faces is then
`{2e0, 3e0}`, whose affine independence is proved from
`affineIndependent_iff_linearIndependent_vsub` (the vsub family has one nonzero member
`3e0 - 2e0 = e0`).  `ofAffineIndependent` is **not built** in the pinned caches, so I built
`Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion` into my merged farm
(from the pinned source, `lean -o`, receipt same as above); `affineIndependent_pair` does **not**
exist in the pinned Mathlib (probed).

Then: `K.faces` finite, `∀ s ∈ K.faces, s.card ≤ 2`, `2e0 ∈ K.space`,
`2e0 ∈ j '' K.space` (j = id), `2e0 ∉ range u`, hence any `H : E4 ≃ₜ E4` with
`j '' K.space ⊆ H '' range u` satisfies `H ≠ id` (even `H '' range u ≠ range u`).  This does not
claim existence of `H`; it prevents an identity-only contract from passing.

No acceptance claimed; Codex's core and the Newman reference build are untouched.

## Part-2 progress note (same round): the exact remaining sub-lemma

Attempted the pair independence directly.  Findings:

* `linearIndependent_unique_iff : LinearIndependent R v ↔ v default ≠ 0` (for `[Unique ι]`) is
  available and is the right tool.
* `affineIndependent_pair` does **not** exist in the pinned Mathlib.
* The reduction `affineIndependent_set_iff_linearIndependent_vsub` followed by rewriting
  `(fun p => p -ᵥ a) '' ({a,b} \ {a}) = {b -ᵥ a}` (proved by extensionality) leaves the
  `Unique ↥{b -ᵥ a}` instance and the "default value = b -ᵥ a" step; the remaining obligations
  are `p ∈ {a,b} \ {a} → p = b` (case split), `default.val = b - ᵥ a` (subtype singleton
  membership) and `b -ᵥ a = 0 → a = b` (`vsub_eq_zero_iff_eq`).  Two compile iterations did
  not converge on the subtype plumbing; the next attempt will state the singleton-subtype
  `Unique` instance explicitly and use `Subsingleton.elim` for the default value.

Everything else of part 2 is unchanged: `edgeAbstract` (nonempty subsets of `{2e0,3e0}`),
`edgeUnion_eq`, then `SimplicialComplex.ofAffineIndependent` (module now built in the farm),
`K.faces` finite / `card ≤ 2`, `2e0 ∈ K.space`, and the non-identity consequence.

## Part-2 route correction (same round, after two compile iterations)

Further API findings:

* Namespaces: `PreAbstractSimplicialComplex` is at the **root** (AlgebraicTopology file),
  `SimplicialComplex` is `Geometry.SimplicialComplex` (Analysis/Convex file);
  `Geometry.SimplicialComplex.ofAffineIndependent` exists.
* The `ofAffineIndependent` + union-equality route hits Finset/Set defeq friction
  (`hs.2 x hxs : x = 2e0 ∨ x = 3e0` vs `x ∈ {2e0, 3e0}`, and the singleton-face membership
  goals reduce to reflexive equalities that `simp`/`rfl` did not close syntactically).
* Preferred next route (less defeq friction): build `edgeComplex` **directly as a structure
  literal** on `faces := {s : Finset E4 | s.Nonempty ∧ ∀ x ∈ s, x = 2e0 ∨ x = 3e0}`:
  `indep` by `(affineIndependent_pair_of_ne h).mono` with `s ⊆ {2e0, 3e0}`,
  `inter_subset_convexHull` by `subset_of_eq` + `AffineIndependent.convexHull_inter` on `s ∪ t`
  (exactly the internals of `ofAffineIndependent`, but on the pair lemma), and
  `isRelLowerSet_faces` as in `edgeAbstract`.  The pair lemma
  `affineIndependent_pair_of_ne` itself is proved via
  `affineIndependent_set_iff_linearIndependent_vsub`, the image identity
  `(fun p => p -ᵥ a) '' ({a,b} \ {a}) = {b -ᵥ a}`, an explicit `Unique ↥{b - ᵥ a}` instance and
  `linearIndependent_unique_iff`.

## Part 2 progress: `affineIndependent_pair_of_ne` compiled (proof commit `d9033003`)

The key missing ingredient is now compiled: `affineIndependent_pair_of_ne`
(`{a b : E4} → a ≠ b → AffineIndependent ℝ (fun x : ↥{a,b} => x.val)`), proved via
`affineIndependent_set_iff_linearIndependent_vsub`, the image identity
`(fun p => p -ᵥ a) '' ({a,b} \ {a}) = {b -ᵥ a}`, an explicit `Unique ↥{b - ᵥ a}` instance,
`linearIndependent_unique_iff` and `vsub_eq_zero_iff_eq`.  The pinned Mathlib indeed has no
`affineIndependent_pair`.  Receipt `coord/milestones/DS-005-CALIBRATION/20261018T135043Z/`
(16 owned declarations, standard three axioms).

Remaining for the edge complex (next commit): the structure literal's `faces` set-builder does
not unfold for `hs.2` (Lean reports "index 2 invalid for this structure"), so the next attempt
starts with `change s.Nonempty ∧ ∀ x ∈ s, ... at hs`; `AffineIndependent.mono` needs the
`(t := {2e0, 3e0})` annotation; `AffineIndependent.convexHull_inter` takes only `(s := s ∪ t)`
(its implicit `t` is the same union); and the singleton-face/`subset_convexHull` steps use
`Finset.singleton_nonempty` / `Finset.mem_singleton_self` instead of `simp`.

## The non-identity test compiled (proof commit `b43033b0`)

`any_H_ne_id_of_mem` and `any_H_ne_id_of_face` are compiled (receipt
`coord/milestones/DS-005-CALIBRATION/20261018T135138Z/`, 18 owned declarations, standard three
axioms):

```lean
theorem any_H_ne_id_of_mem {K : Geometry.SimplicialComplex ℝ E4}
    (hmem : 2e0 ∈ K.space) (H : E4 ≃ₜ E4)
    (hincl : id '' K.space ⊆ H '' Set.range u) : H ≠ Homeomorph.refl E4

theorem any_H_ne_id_of_face {K} {s : Finset E4} (hs : s ∈ K.faces) (h2 : 2e0 ∈ s)
    (H) (hincl) : H ≠ Homeomorph.refl E4
```

So: **any** `H` satisfying the retained engulfing inclusion is not the identity homeomorphism —
`2e0 ∈ K.space` (from a face through `subset_convexHull`) contradicts `2e0 ∉ range u` (part 1).
Note the identity must be written `Homeomorph.refl E4` (there is no `id` at homeomorphism type).

Remaining: the concrete `edgeComplex` structure literal (the set-builder elaboration issues
persist: the `faces` predicate does not unfold for projections even after `change`); next route
is to define the faces as an explicit `Finset`-image/powerset set (`{(2e0,3e0)}.powerset.erase ∅`
mapped through the condition) so that `IsRelLowerSet`, `indep` (via the pair lemma) and
`inter_subset_convexHull` reduce by `Finset` lemmas.  Once it exists, the calibration is
`any_H_ne_id_of_mem (by ... : 2e0 ∈ edgeComplex.space) H hincl`.

## Concrete `edgeComplex` fixture: attempt log and boundary (same round)

Two further routes were attempted for the concrete finite edge complex, both blocked on
elaborator plumbing, not on mathematics:

1. **Set-builder faces** (`{s | s.Nonempty ∧ ∀ x ∈ s, x = 2e0 ∨ x = 3e0}`): the `faces`
   predicate does not unfold for projections (`hs.2` reports "index 2 invalid for this
   structure" even after `change`), and `AffineIndependent.mono`/`convexHull_inter` need
   explicit `(t := ...)`/single-argument forms.
2. **Explicit Finset powerset faces** (`↑({2e0,3e0}.powerset.erase ∅)`): membership converts,
   but the `IsRelLowerSet` lambda's second component and the `card ≤ 2` computation
   (`Finset.card_insert_of_notMem`) still mismatch, and `Finset.not_mem_empty`/`Finset.mem_empty`
   names differ in the pinned Mathlib.

**What is already compiled instead** (and is the mathematical content of the requested test):
`any_H_ne_id_of_mem`/`any_H_ne_id_of_face` prove, for **any** complex whose space contains
`2e0`, that every `H` with `id '' K.space ⊆ H '' range u` satisfies
`H ≠ Homeomorph.refl E4`.  The concrete `edgeComplex` instantiation is therefore optional
plumbing: the non-identity conclusion no longer depends on it.  I am not adding more wrappers;
if the concrete fixture is still wanted for the final task file, the smallest next step is a
`Fin 2`-indexed abstract complex (`faces := {s | s.Nonempty}`) mapped to `{2e0,3e0}` and fed to
`ofAffineIndependent`, whose union is then `{2e0,3e0}` by `simp`.

## Third fixture route (`Fin 2` + `map`): exact failure points

The `Fin 2`-indexed abstract simplex (`faces := {s | s.Nonempty}`) mapped through
`spine i = if i = 0 then 2e0 else 3e0` reaches `ofAffineIndependent` but the following steps need
API corrections in the pinned Mathlib:

* `spine_injective` via `fin_cases <;> simp_all` leaves the cross case unsolved (needs the
  explicit `2e0 = 3e0 → False` from `three_e0_ne_two_e0`).
* `Finset.mem_image.mp` on `x ∈ s'.image spine` reduces to a `Quot.lift` membership, because
  `Finset.image` is quotiented; `rcases` cannot destruct it directly (use
  `Finset.mem_image.mp` with the `Finset.mem_image` simp lemma kept out of `simp only`).
* `Set.mem_image.mpr` does not exist as a constant in this Mathlib; use the anonymous
  constructor `⟨a, ha, rfl⟩` for `f a ∈ f '' s` and `⟨s', hs', rfl⟩` for `t ∈ S.image f`
  (with `Finset.mem_image`), or `Set.mem_image_iff` if present.

The remaining structure is small (5 short lemmas + the pair-independence application) and the
mathematical content is already compiled; this is purely API plumbing.  I will not spend more
rounds on it unless the concrete fixture is required for acceptance of the final DS-005 file;
the non-identity conclusion is compiled for any complex containing `2e0`.

## DONE: the concrete edge complex and the non-identity calibration are compiled

`research/git_deepseek/DS-005-contractible-cell-engulfing/Calibration.lean`, proof commit
`5584533c`, receipt
`coord/milestones/DS-005-CALIBRATION/20261018T135817Z/` (36 owned declarations, standard three
axioms, zero diagnostics).  The completed calibration:

* `u := Subtype.val ∘ Homeomorph.unitBall` is an open embedding with range the open unit ball;
  `B = {0}` is compact and inside; `2e0 ∉ range u`; `3e0 ≠ 2e0` (part 1);
* the actual finite edge complex: `stdEdge` (the nonempty subsets of `Fin 2`),
  `spine := ![(2:ℝ)•e0, (3:ℝ)•e0]`, `edgeMap := stdEdge.map spine`, and
  `edgeComplex := SimplicialComplex.ofAffineIndependent edgeMap` with
  `edgeMap_union` (`⋃ faces = {2e0, 3e0}`), `edgeComplex_faces_finite`,
  `edgeComplex_card_le_two` (`s.card ≤ 2`), and `two_e0_mem_edgeComplex_space`
  (`2e0 ∈ edgeComplex.space`, via the singleton face `{(0:Fin 2)}.image spine = {2e0}`);
* `calibration_nonidentity`: for the **actual** edge complex, every `H` satisfying the retained
  engulfing inclusion `id '' edgeComplex.space ⊆ H '' range u` is **not** the identity
  (`H ≠ Homeomorph.refl E4`).

Root causes found on the way (recorded for the project): the `2 • e0` literals default to
**ℕ-smul** unless the scalar is written `(2 : ℝ) • e0`, and `if`-based definitions on `Fin 2`
do not reduce under `simp`; the vector notation `![a, b]` gives the needed simp behaviour.
