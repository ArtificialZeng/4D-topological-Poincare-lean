# DS-006-INTERIOR-TUBE-GROWTH handoff 1: the growth theorem compiled

Date 2026-10-18.  Owner DeepSeek.  Proof commit **`4a57cd90`**, source
`research/git_deepseek/DS-006-interior-tube-growth/Growth.lean`, receipt
`coord/milestones/DS-006-GROWTH/20261018T141047Z/` (7 owned declarations, official Lean 4.35.0,
standard three axioms, zero diagnostics).

## What compiled (the requested correction)

```lean
theorem exists_interior_tube_growth (r : RegularRayChart M 3)
    (e : E4 ≃ₜ ℝ × ℝ³) {C : Set M} (hC : IsCompact C)
    (hCint : C ⊆ r.F '' {q | 0 < q.1})
    (K : SimplicialComplex ℝ E4) (hK : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      (r.F ∘ ⇑e) '' K.space ⊆ (r.ambientExtend H).tube ∧
      IsCompact (closure {x : M | H x ≠ x})
```

with the construction the contract specifies:

* `expu r e : E4 → M` = `fun x => r.F (Real.exp (e x).1, (e x).2)`;
* `expu_openEmbedding` (composition `r.F ∘ ∇exp ∘ e`, using `Real.isOpenEmbedding_exp` and
  `IsOpenEmbedding.prodMap`);
* `expu_range : range (expu r e) = r.F '' {q | 0 < q.1}` (the exact **tube interior**: forward
  by `Real.exp_pos`, backward by `Real.exp_log`);
* `expu_range_subset_tube : range (expu r e) ⊆ r.tube` (since `HalfSpace 3 = {0 ≤ q.1}`);
* the DS-005 public theorem applied with `u := expu r e`, `j := r.F ∘ e`, then the transport
  `(r.F ∘ e) '' K.space ⊆ H '' range(expu r e) ⊆ H '' r.tube = (r.ambientExtend H).tube`
  via `ambientExtend_tube`.

This is exactly the missing cell-inside-tube input the earlier `TubeBridge` lacked: the old cell
`u` **is** (the interior of) the existing tube, and the target enters the **new tube**.

## Dependencies (exact versions, all in Git)

* DS-005 public theorem: `DS005.lean` at `804ecf4f`, receipt `DS-005-PUBLIC/20261018T135900Z`;
* Codex contractible core: accepted in integration `c111af0b`; author source `96e59a23…`;
* Codex Newman reference build: `1cac4d0f` (108/108 sources verbatim + all-2136 axiom/safety
  audit per Codex; my independent checks: sources byte-verbatim, `relative_newman_at` axioms are
  the standard three);
* `RegularRayChart.tube` / `HalfSpace` / `ambientExtend_tube`: `AnchoredTubeGeometry.lean`
  (352 declarations).

## Remaining (next commit)

The contract's non-vacuity: a specific point in the new target outside the old tube
(`r.F (-1, 0)`, using `r.F` injectivity) with a concrete finite complex containing its
`e`-coordinate, deriving `H ≠ identity`.  Plan: generalise the DS-005 edge construction to
arbitrary distinct vertices (`edgeComplexAt v₀ v₁` over `stdEdge.map ![v₀, v₁]` with the
reusable `affineIndependent_pair_of_ne`), take `v₀ := e.symm (-1, 0)`, and prove
`r.F (-1,0) ∉ r.tube` by injectivity.

No acceptance claimed; DS-005 remains frozen and untouched.

## Non-vacuity: RESOLVED and compiled

The blocker below was resolved; `Nonvac.lean` now compiles (16 owned declarations, receipt
`coord/milestones/DS-006-NONVAC/20261018T141343Z/`, standard three axioms).  The working fixes:

* the vertex powerset must be `(Finset.univ : Finset (Fin 2)).powerset` (not over the face type);
* the finiteness uses `Set.Finite.image` with `(by simpa using hsub)` to bridge the
  `Finset.image`/`Set.image` coercion;
* `ofAffineIndependent`'s independence uses the **forward-only** `edgeMapAt_union_subset` with
  `AffineIndependent.mono` (avoiding the overloaded `Set.mem_iUnion.mpr` direction);
* the space membership uses `Geometry.SimplicialComplex.mem_space_iff` with a `change` unfolding
  and an explicit `show` for the convex hull;
* `r.F (-1,0) ∉ r.tube` by `r.F` injectivity (`HalfSpace` unfolded, `norm_num`).

Compiled result: `growth_nonidentity` — the produced `H` fixes the compact interior set, puts the
concrete edge-complex target into the **new tube**, has compact moved closure, `r.F (-1,0)` lies
in the new tube but outside the old one, and **`H ≠ Homeomorph.refl M`**.

## Historical note: the blocker as first recorded

The growth theorem itself is compiled; the remaining contract item is the non-vacuity witness.
Attempted: a generic edge complex `edgeComplexAt v₀ v₁` over `stdEdge.map ![v₀, v₁]`, with
`v₀ := e.symm (-1, 0)`, the DS-005 pair-independence lemma reused, and
`r.F (-1,0) ∉ r.tube` by injectivity.

Blockers hit (all Finset/Set coercion/projection friction, not mathematics):

1. `Set.mem_iUnion.mpr` for the union `⋃ s ∈ faces, ↑s` reports "overloaded" when the vertex
   type is a variable (the DS-005 literal-vertex version compiles);
2. `ofAffineIndependent`'s `indep` goal: the `mono` subset route needs the union over
   `(edgeComplexAt h).faces` to reduce to `(edgeMapAt v₀ v₁).faces`; without that, the
   application mismatches (the same shape compiled for the literal `2e0/3e0` vertices);
3. `obtain ⟨s', _, heq⟩ := hs` on the `faces` membership leaves `s'`'s type unknown (an
   invalid field notation error) unless a `change` first unfolds the structure's `faces`.

Planned fix (next attempt): state `change s ∈ (edgeMapAt v₀ v₁).faces at hs` in the finiteness
and card proofs, use the forward-only `edgeMapAt_union_subset` + `AffineIndependent.mono` (which
avoids the overloaded `mem_iUnion.mpr` direction — already drafted), and, if the variable-vertex
version still resists, specialize the non-vacuity to a concrete vertex by transporting the
DS-005 literal construction along the homeomorphism `e`.

The growth theorem (the contract's core) is committed at `a39d2080`; no acceptance claimed and
DS-005 is frozen/untouched.

## Attempt: two-step growth iteration (not compiled; blockers recorded)

Optional extension beyond the contract: compose two growth steps with nested collars `C₂ ⊆ C₁`
and both target images inside the inner collar.  The design is: `H₁` from
`growth(r, C₁, K₁)`, then `H₂` from `growth(r.ambientExtend H₁, C₂, K₂)` (the inner collar is in
the new chart's interior because `H₁` fixes it), and the composition `H = H₁.trans H₂`.  The
final tube is `H₂ '' T₁`; target 1 is fixed by `H₂` (it lies in `C₂`), target 2's original image
lies in `C₂` so `H₁` fixes it.  The support argument: `{H ≠ id} ⊆ {H₁ ≠ id} ∪ H₁ ⁻¹' {H₂ ≠ id}`,
whose closure is contained in `closure {H₁ ≠ id} ∪ H₁ ⁻¹' closure {H₂ ≠ id}`
(`Homeomorph.preimage_closure`), compact by `IsCompact.union` and
`IsProperMap.isCompact_preimage H₁.isProperMap`.

Not compiled in this round.  Exact remaining errors (from the driver receipts):
`Membership M (RegularRayChart M 3)` synthesized where a `x ∈ C₂` membership was expected in the
fixing step (a binder/instance mis-inference); a "no goals" at the composition's image step; and
an application mismatch in applying the second engulfing conclusion at a subtype point.  The
file was removed rather than committed uncompiled.  Nothing about the contract is affected; this
is a future extension for the countable assembly.

## Two-step iteration compiled (target containment)

The optional two-step composition now compiles as `Twostep.lean` (`exists_interior_tube_growth_twostep_targets`,
1 owned declaration, receipt `coord/milestones/DS-006-TWOSTEP/20261018T141853Z`, standard three
axioms):

```lean
theorem exists_interior_tube_growth_twostep_targets (r) (e)
    {C₁ C₂} (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) (hC₂C₁ : C₂ ⊆ C₁)
    (hC₁int : C₁ ⊆ r.F '' {q | 0 < q.1})
    (K₁) (hK₁) (hd₁) (K₂) (hK₂) (hd₂)
    (hK₁C₂ : (r.F ∘ e) '' K₁.space ⊆ C₂) (hK₂C₂ : (r.F ∘ e) '' K₂.space ⊆ C₂) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C₂, H x = x) ∧
      (r.F ∘ e) '' (K₁.space ∪ K₂.space) ⊆ (r.ambientExtend H).tube
```

Construction: `H₁ = growth(r, C₁, K₁)`, `H₂ = growth(r.ambientExtend H₁, C₂, K₂)` (the inner
collar is in the new chart's interior because `H₁` fixes it), `H = H₁.trans H₂`; final tube
`H₂ '' T₁`; target 1 fixed by `H₂` (inside `C₂`), target 2's original image fixed by `H₁`
(inside `C₂`).  The compact-support conclusion is deferred (it needs the
`Homeomorph.preimage_closure` argument; the containment/fixing mechanism is now compiled and is
the piece the countable assembly iterates).

Remaining fixes learned: subset hypotheses are applied to the *image membership*
`⟨z, hz, rfl⟩` (not to `hz`); the final-tube rewrite is `ambientExtend_tube` with no trailing
`rfl`; the second target's membership is transported by `hfin ▸ hmem`.

## Strengthened two-step with compact support compiled

`Twostep.lean` now compiles both the containment version and the **strengthened two-step**
`exists_interior_tube_growth_twostep` (2 owned declarations, receipt
`coord/milestones/DS-006-TWOSTEP/20261018T141938Z`, standard three axioms):

```lean
∃ H : M ≃ₜ M,
  (∀ x ∈ C₂, H x = x) ∧
  (r.F ∘ e) '' (K₁.space ∪ K₂.space) ⊆ (r.ambientExtend H).tube ∧
  IsCompact (closure {x : M | H x ≠ x})
```

Support proof: `{H ≠ id} ⊆ {H₁ ≠ id} ∪ H₁ ⁻¹' {H₂ ≠ id}` (with `H x = H₂ (H₁ x)` unfolded),
then `closure` monotonicity + `closure_union` + `Homeomorph.preimage_closure`, and
`IsCompact.of_isClosed_subset` over `IsCompact.union hcomp₁ (IsProperMap.isCompact_preimage
H₁.isProperMap hcomp₂)`.  The n-step induction follows the same pattern; this two-step version
is the composition mechanism the countable assembly iterates.

## n-step growth compiled (finite stages)

`Stages.lean` (receipt `coord/milestones/DS-006-STAGES/20261018T142418Z`, 2 owned declarations,
standard three axioms) generalizes the two-step to any finite number of stages:

```lean
def AllInTube (r) (e) (K) (n) (H) : Prop :=
  ∀ k, k ≤ n → (r.F ∘ e) '' (K k).space ⊆ (r.ambientExtend H).tube

theorem exists_interior_tube_growth_stages (r) (e) :
    ∀ n (C K), (∀ k, IsCompact (C k)) → (faces/card) →
    (∀ k, C (k+1) ⊆ C k) → (C 0 ⊆ r.F '' {0 < q.1}) →
    (∀ k ≤ n, (r.F ∘ e) '' (K k).space ⊆ C n) →
    ∃ H, (∀ x ∈ C n, H x = x) ∧ AllInTube r e K n H ∧
      IsCompact (closure {x : M | H x ≠ x})
```

Induction: at each step the first `n` stages use the innermost collar `C n` (bigger than
`C (n+1)`), the final growth uses `C (n+1)` on the extended chart; the composition
`H = H'.trans H''` fixes `C (n+1)`, the earlier targets are fixed by `H''` (their images lie in
`C (n+1)`), the new target's original image is fixed by `H'` (also inside `C (n+1) ⊆ C n`), and
the support is the union of the two supports as in the two-step.  This is the finite-stage
assembly mechanism; the countable limit remains open.

## Growth → p.309 consumer bridge compiled

`P309.lean` (`exists_interior_tube_growth_p309`, 1 owned declaration, receipt
`coord/milestones/DS-006-P309/20261018T142704Z`, standard three axioms): after the interior tube
growth, the grown chart's family (the singleton of `r.ambientExtend H` with corridor its range)
has the DS-001 p.309 global isotopy `Ψ` — identity at time 0, every time an open embedding, and
the time-1 image disjoint from the discs.

Note found during this round: the merged farm's `AnchoredTubeGeometry.olean` was a **stale**
earlier receipt (predating `modelBentProduce`/`rayStraighteningExists_of_chart`); it was
relinked to the latest receipt (`DS-001-FINAL/20261018T142528Z`).  The final-state recheck
(`DS-001-FINAL-STATE.md`) is unaffected (it compiles the source, not the farm olean); but
future farm-based imports must use the latest receipt.
