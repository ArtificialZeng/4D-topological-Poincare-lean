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
