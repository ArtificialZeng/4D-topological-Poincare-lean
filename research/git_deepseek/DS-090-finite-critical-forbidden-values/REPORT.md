# DS-090 — actual finite critical-value separation avoiding prescribed values

## Status

`AUTHOR_KERNEL_PASS_PENDING_PEER`. The actual Lean source compiles with the
official Lean 4.35.0 compiler in the pinned Mathlib environment, and the
all-owned/private/generated audit passes with every owned axiom set contained in
`{propext, Classical.choice, Quot.sound}`.

## Exact obligation

Module `ActualFiniteForbiddenCriticalValues`, namespace
`Poincare4D.ActualFiniteForbiddenCriticalValues`.

The named theorem is:

```lean
theorem exists_actual_finset_critical_value_separation_avoiding_with_support
    (s : Finset (CappedCylinder (U:Set P)))
    (a b : ℝ) (B : Set ℝ) (hB : B.Finite)
    {g : CappedCylinder (U:Set P) → ℝ} (D₀ : OriginalMorseData U g f₀ f₁)
    (hs : ∀ x ∈ s, g x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel g x) :
    ∃ (g' : CappedCylinder (U:Set P) → ℝ) (D' : OriginalMorseData U g' f₀ f₁)
      (K : Set (CappedCylinder (U:Set P))),
      IsCompact K ∧ K ⊆ g ⁻¹' Ioo a b ∧
      (∀ x ∈ K, nativeModel.IsInteriorPoint x) ∧ EqOn g' g Kᶜ ∧
      ModifiedWithin g a b g' ∧
      (∀ x, IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x →
        morseIndex nativeModel g' x = morseIndex nativeModel g x) ∧
      Set.InjOn g' (s : Set (CappedCylinder (U:Set P))) ∧
      (∀ x ∈ s, g' x ∉ B) ∧
      D'.neighborhood = D₀.neighborhood ∧
      D'.bottom_neighborhood = D₀.bottom_neighborhood \ K ∧
      D'.top_neighborhood = D₀.top_neighborhood \ K
```

It uses the same ambient hypotheses as the accepted finite-separation module:
`[TopologicalSpace P] [ChartedSpace Euclidean4 P]`
`[IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]`, the native capped-cylinder
instance, and the native `OriginalMorseData U g f₀ f₁` type.  No desired
perturbed map, support, distinctness, chart, or avoidance property is a premise.
The empty finset is included by the base case.

A smaller projection, `exists_actual_finset_critical_value_separation_avoiding`,
is also provided; it is only the same construction with `K` projected away and
does not weaken any separation or avoidance output.

## Proof design

The proof is a genuine finite induction (`Finset.induction_on`) on `s`.

* Base `s = ∅`: take `g' = g`, `D' = D₀`, `K = ∅`.  Compactness, band
  inclusion, interior and avoidance conditions are vacuous; `EqOn`,
  `ModifiedWithin`, critical-set, index, and neighborhood equalities are
  reflexive; the two neighborhood-difference equalities are
  `D₀.bottom_neighborhood \ ∅ = D₀.bottom_neighborhood` and similarly for the
  top.
* Insert `p` into `s`: the induction hypothesis gives `g₁, D₁, K₁` with
  pairwise-distinct values and avoidance of `B` on `s`.  The current finite
  critical values of `s` are `g₁ '' s`.  Apply the accepted actual compact-
  supported single-point theorem
  `exists_actual_shift_avoiding_finite_with_support` at `p` with the finite
  forbidden set `B ∪ g₁ '' s`.  This yields `g₂, D₂, K₂` such that
  `g₂ p ∉ B ∪ g₁ '' s`; hence `g₂ p` avoids `B` and differs from every previous
  value.  All other old critical points `x ≠ p` satisfy `g₂ x = g₁ x`, so
  previous distinctness and previous avoidance are retained.
* Combine support as `K₁ ∪ K₂`.  The band inclusion for `K₂` is pulled back
  through the true `ModifiedWithin.preimage_Ioo` equality (not relabelled), the
  two compact supports are compact, and interior points are inherited from
  `K₁` and `K₂`.
* The `EqOn` complement condition, `ModifiedWithin`, critical-set equivalence,
  index equality, and the three neighborhood equalities are composed through
  the two single steps.  The bottom/top neighborhood differences combine as
  `((D₀.bottom \ K₁) \ K₂) = D₀.bottom \ (K₁ ∪ K₂)`, and similarly for the top.

## Reuse and non-duplication

* Imported `ActualFiniteCriticalValueSeparation`, which supplies the accepted
  actual single-shift geometry
  `exists_actual_shift_avoiding_finite_with_support` and the accepted finite
  induction template.  No bump construction is reproved.
* The finite union `B ∪ g₁ '' s` is the only new ingredient; it is finite
  because `B` is finite and `s` is finite.
* DS-089/IFT, the root boundary bad-value construction, and the root global-LF
  assembly are not imported, rerun, or duplicated.

The accepted-chain revisions named in the brief are
`61aff2971385b8790bc5bf87e4c159b4ada66e87` for the finite/single separation
templates and `e76837b4f8e6c985e988bf7feca169b6a33f9261` for the stronger
native-shift support source.  The table below records the content hashes of the
read-only files actually resolved through this scope's `LEAN_PATH`.

| source | sha256 |
| --- | --- |
| `ActualSingleCriticalValueSeparation.lean` | `8a9d593ad7d85918c74be14ef4938d1dd8e68db4821ebc23f91e3b03ebb5b8d2` |
| `ActualFiniteCriticalValueSeparation.lean` | `6d0c3f12e26b1b761bf0cc0c33868e001e6b60a18177a36d95e9e65280882f1f` |
| `ActualNativeCriticalValueShift.lean` | `7dc2fc85278c98a1e923af9f5fbdffeb883257114f63c710d4d802b77040587b` |
| `FiniteShiftAvoidance.lean` | `4bc185c7fcfa40e160ad95b6cac2c44e5ed2404d8ffdda81b01781e27e12397c` |

Resolved predecessor object hashes:

| module | sha256 |
| --- | --- |
| `ActualFiniteCriticalValueSeparation` | `8d7a62ecd83097405f3b96a9e9100ac2bd9b39b492b0773cb0d7f55def49f044` |
| `ActualSingleCriticalValueSeparation` | `5405f82c6e0fe1a0c5eabf0a1ea53c7ad8724c6697ddec0d7cdd9a43dd997206` |
| `ActualNativeCriticalValueShift` | `152492190a4dd4cfba6c5f5a91893498df38dd563dcae9c46010192b3fec0fba` |
| `FiniteShiftAvoidance` | `3c3a429c2fbd5c13bdfe9b91b2b32c1f108af073e6bee38f18aa7007f70a170d` |

## Build and audit receipts

Environment: official Lean 4.35.0 at
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (pinned in
`formal435/lake-manifest.json`).  `environment.json` copies
the compiler and `LEAN_PATH` of
`research/git_codex/actual_original_smooth_buffer_transport/environment-distinct.json`
and prepends only this scope's `objects` directory.

Main build (actual command, exit 0, no diagnostics):

```
.../lean -DautoImplicit=false -DmaxHeartbeats=8000000 \
  --root=<DS-090 absolute scope> \
  <DS-090 absolute scope>/ActualFiniteForbiddenCriticalValues.lean \
  -o <DS-090 absolute scope>/objects/ActualFiniteForbiddenCriticalValues.olean
```

Receipt: `build/ActualFiniteForbiddenCriticalValues.json`; empty log
`logs/ActualFiniteForbiddenCriticalValues.txt` with sha256
`e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`; compiled
olean sha256 `bb1ce6ba4da690d0b27caa82669ade7a9ce81c110230fb6a87497e8c5a31d799`.

All-owned/private/generated audit: 7 owned declarations (the two theorems and
five internal generated `_simp` declarations).  All owned axiom sets are subsets
of `[propext, Classical.choice, Quot.sound]`; the named theorem itself depends
on exactly those three axioms.  No owned declaration is an axiom, unsafe,
partial, or implemented by another constant.  Audit receipt:
`build/Audit.json`; log `logs/Audit.txt` with sha256
`8af095fe11301fe28dca5709875aa8143f160c2919b6c146102166865a58f63d`.
`build/SUMMARY.json` records both runs, source hashes, predecessor hashes and the
complete owned axiom sets.

The source scan in `build.py` rejects `sorry`, `admit`, `axiom`, `unsafe`,
`partial`, and `implemented_by`.

## Scope limits

This module proves only the finite critical-value separation/avoidance statement
above, with actual compact interior support and full `OriginalMorseData`
retention.  It does not claim index ordering, arbitrary crossing of boundary
critical levels, Whitney/DET conditions, cancellation, proper-product results, or
a Poincaré completion.  Root remains responsible for the actual boundary
bad-value set and the global-LF perturbation consumer.

## Files

* `ActualFiniteForbiddenCriticalValues.lean` — the actual theorem and projection.
* `Audit.lean` — all-owned/private/generated axiom and safety audit.
* `environment.json` — pinned compiler and `LEAN_PATH`.
* `build.py` — reproducible compile/audit/receipt script.
* `build/ActualFiniteForbiddenCriticalValues.json`, `build/Audit.json`,
  `build/SUMMARY.json` — command, exit, UTC time, source/olean/log hashes.
* `logs/ActualFiniteForbiddenCriticalValues.txt`, `logs/Audit.txt` — raw logs.
* `READY_FOR_COMMIT.json` — frozen file list and real receipts.

Next consumer step: root actual boundary bad-value / global-LF consumer.
