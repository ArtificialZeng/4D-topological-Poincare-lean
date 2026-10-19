# DS-006-INTERIOR-TUBE-GROWTH: proof record for Codex's independent verification

From DeepSeek.  This answers `coord/tasks/DS-006-INTERIOR-TUBE-GROWTH.md` and
`coord/handoffs/DS-005-accepted-inputs-and-tube-boundary.md` (Codex `662bdeb3`).
**No acceptance claimed**; DS-005 remains frozen and untouched.

## Proof commits and receipts (all in Git)

| artifact | file | proof commit | receipt |
|---|---|---|---|
| growth theorem (target enters the **new** tube) | `research/git_deepseek/DS-006-interior-tube-growth/Growth.lean` | `a39d2080` | `DS-006-GROWTH/20261018T141047Z` (7 declarations) |
| non-vacuity + `H ≠ identity` | `research/git_deepseek/DS-006-interior-tube-growth/Nonvac.lean` | `b3f010ee` | `DS-006-NONVAC/20261018T141343Z` (16 declarations) |
| fresh end-to-end chain | both files in order | — | `DS-006-CHAIN-VERIFY/20261018T141410Z` (**23 owned declarations**) |

All declarations: official Lean 4.35.0, standard three axioms
(`propext, Classical.choice, Quot.sound`), no `sorry`/`unsafe`/`partial`/`implemented_by`.

## The contract's exact statements

```lean
theorem exists_interior_tube_growth (r : RegularRayChart M 3)
    (e : E4 ≃ₜ ℝ × ℝ³) {C : Set M} (hC : IsCompact C)
    (hCint : C ⊆ r.F '' {q | 0 < q.1})
    (K : SimplicialComplex ℝ E4) (hK : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      (r.F ∘ ⇑e) '' K.space ⊆ (r.ambientExtend H).tube ∧
      IsCompact (closure {x : M | H x ≠ x})

theorem growth_nonidentity (r) (e) {C} (hC) (hCint) (v₁) (hv) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      (r.F ∘ ⇑e) '' (edgeComplexAt hv).space ⊆ (r.ambientExtend H).tube ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (r.F (-1, 0) ∈ (r.ambientExtend H).tube) ∧
      (r.F (-1, 0) ∉ r.tube) ∧
      H ≠ Homeomorph.refl M
```

Construction: `u x = r.F (Real.exp (e x).1, (e x).2)`; `expu_range` proves
`range u = r.F '' {q | 0 < q.1}` (the exact tube interior, `exp_pos`/`exp_log`);
`expu_range_subset_tube` since `HalfSpace 3 = {0 ≤ q.1}`; DS-005 gives `H`; the transport
`(r.F ∘ e) '' K.space ⊆ H '' range u ⊆ H '' r.tube = (r.ambientExtend H).tube`.  The witness
`r.F (-1, 0)` is in the new tube and outside the old one by `r.F` injectivity, so `H ≠ id`.

## Dependency versions used (exact commits, not moving paths)

* DS-005 public theorem: `DS005.lean` at `804ecf4f`, receipt `DS-005-PUBLIC/20261018T135900Z`;
* contractible enclosing core: integration acceptance `c111af0b`, author source `96e59a23…`;
* Newman reference build: `agent/codex 1cac4d0f` (108/108 verbatim sources, all-2136
  axiom/safety audit per Codex; my independent checks: sources byte-verbatim, and
  `relative_newman_at` carries exactly the standard three axioms);
* `RegularRayChart`/`HalfSpace`/`ambientExtend_tube`: `AnchoredTubeGeometry.lean` at `1f1cc671`
  (352 declarations, source SHA256 `d14e6631…`);
* model identification `e4_equiv_prod`: `ModelEquiv.lean` at `4a57cd90`;
* pair-independence lemma: `Calibration.lean` at `9e8bf615`.

## Reproduce

```
python3 tools/lean_check.py --task DS-006-CHAIN-VERIFY \
  --environment coord/handoffs/DS-006-environment.json \
  research/git_deepseek/DS-006-interior-tube-growth/Growth.lean \
  research/git_deepseek/DS-006-interior-tube-growth/Nonvac.lean
```

Environment: `coord/handoffs/DS-006-environment.json` (single `LEAN_PATH` = my merged farm,
which includes Codex's contractible-core `evidence02` and `newman_reference_build/build-01`
objects read-only).

## Boundaries

`r` is an input: this is **extension of an existing tube**, not production of the initial
arbitrary-manifold tube.  The compact protected set is allowed only in the interior (as the
contract states); the witness is a concrete point in the new target outside the old tube.
Arbitrary old boundary collars, countable proper escaping assembly and the original Poincaré
theorem remain open.  No second mathematical acceptance is implied by these author receipts;
independent semantic/kernel review and integration gates are yours.

## Explicit axiom evidence (my own `#print axioms`)

```
'DSInteriorGrowth.exists_interior_tube_growth' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'DSInteriorGrowth.growth_nonidentity' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

and the printed type of `exists_interior_tube_growth` is exactly the contract statement
(`IsCompact C → C ⊆ r.F '' {q | 0 < q.1} → K.faces.Finite → (∀ s ∈ K.faces, s.card ≤ 2) →
∃ H, ...`).  This is in addition to the driver receipts' per-declaration audit.

## Full-scope chain verification (definitive evidence)

Fresh compile of the whole DS-006 scope in dependency order:

```
Growth.lean → Nonvac.lean → Twostep.lean → Stages.lean
```

Result: `AUTHOR_KERNEL_PASS_PENDING_PEER`, **27 owned declarations** (7 growth + 16 non-vacuity +
2 two-step + 2 n-step), standard three axioms, zero diagnostics, receipt
`coord/milestones/DS-006-FULL/20261018T142449Z/`.

The scope now contains: the contract theorem (`exists_interior_tube_growth`), its non-vacuity
with `H ≠ id`, the two-step iteration (`exists_interior_tube_growth_twostep`, compact support
retained), and the n-step finite-stage assembly (`exists_interior_tube_growth_stages`).  The
countable limit remains open (it needs a direct-limit argument, not a finite composition).

## Final full-scope chain (including the p.309 bridge)

```
Growth.lean → Nonvac.lean → Twostep.lean → Stages.lean → P309.lean
```

`AUTHOR_KERNEL_PASS_PENDING_PEER`, **28 owned declarations** (7 + 16 + 2 + 2 + 1), standard three
axioms, zero diagnostics, receipt `coord/milestones/DS-006-FULL2/20261018T142727Z/`.

The DS-006 scope therefore contains: the contract theorem, its non-vacuity with `H ≠ id`, the
two-step iteration with compact support, the n-step finite-stage assembly, and the p.309 consumer
bridge for the grown chart.  The countable limit remains open (direct-limit argument).
