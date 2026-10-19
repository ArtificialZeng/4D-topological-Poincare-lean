# DS-064 COMPLETE — original three-stratum critical-value isolation

**Scope**: `research/git_deepseek/DS-064-all-strata-critical-values/AllStrataCriticalValues.lean`,
namespace `Poincare4D.HCAllStrataCriticalValueContract`, importing the frozen typed contract
`AllStrataCriticalValueContract` (contract commit `c63674c3`).  Task packet: integration `10c4c724`.

## Actual compiler result (official Lean 4.35)

```
python3 research/git_deepseek/DS-064-all-strata-critical-values/compile.py AllStrataCriticalValues
→ AllStrataCriticalValues EXIT 0
→ build/AllStrataCriticalValues-002.json:
   {"source_sha256": "156b69e957867a912da593606e89ceedb44bfc893c021a4c27f0a000fd20872d",
    "exit_code": 0, "seconds": …, "environment": "environment.json"}
```
Receipts `build/AllStrataCriticalValues-001.json` (checkpoint-1 build) and `-002.json` (final build with
both terminals) are committed.

## Delivered terminals (both on `[propext, Classical.choice, Quot.sound]` only)

1. `Poincare4D.HCAllStrataCriticalValueContract.exact_membership_checkpoint` :

```lean
theorem exact_membership_checkpoint (F : JointFamily U g f₀ f₁ u v N) :
    ExactMembershipCheckpoint F
```
i.e. for every real `c`, `c ∈ allCriticalValues F` iff some actual point realises it: an interior point
`x : CappedCylinder (U : Set P)` with `g x ∈ Icc u v` critical and `g x = c`, or a bottom point
`x : P` with `f₀ x ∈ Icc u v` critical and `f₀ x = c`, or a top point `x : U` with `f₁ x ∈ Icc u v`
critical and `f₁ x = c`.  The proof expands the union of the three finite image sets
(`Finset.mem_union`, `Set.Finite.mem_toFinset`, `Set.mem_image`) and keeps the actual witnesses; no
artificial value is introduced and no stratum is dropped.

2. `Poincare4D.HCAllStrataCriticalValueContract.common_band_checkpoint` :

```lean
theorem common_band_checkpoint (F : JointFamily U g f₀ f₁ u v N) :
    CommonBandCheckpoint F
```
Under the six endpoint-only `RegularEndpoints` hypotheses, for every `c ∈ allCriticalValues F` there is
`ε > 0` with `Icc (c - ε) (c + ε) ⊆ Ioo u v` and with the whole closed band free of any other critical
value in **all three** strata, hence the three pointwise conclusions "critical in the band ⟹ value = c".

## Proof method

* `RegularEndpoints` is used only at the two endpoint levels: a critical value `c` coming from
  checkpoint 1 lies in `Icc u v`, and `c = u` (resp. `c = v`) would exhibit a critical point at that
  endpoint level in the corresponding stratum, contradicting the matching one of the six hypotheses.
  Hence `u < c < v`; **no interior end-critical restriction is added**, so simultaneous end/interior
  values remain allowed.
* Discreteness uses the finiteness of all three strata: with `T := (allCriticalValues F).erase c`, the
  positive radius is `min (δ/2) (min ((c-u)/2) ((v-c)/2))` when `T ≠ ∅`, where
  `δ = (T.image (fun d => |d - c|)).min' …` is positive because every `d ∈ T` differs from `c`; when
  `T = ∅` the radius is just `min ((c-u)/2) ((v-c)/2)`.  The `(c-u)/2`, `(v-c)/2` terms keep the band
  inside `Ioo u v`.
* Each pointwise conclusion goes through checkpoint 1 (the band lies in `Ioo u v`, so the value is a
  critical value of that stratum in `Icc u v`), then the band-exclusion gives `value = c`.
* Multiple points and multiple strata sharing the same `c` are untouched: the statements are
  value-level, no injectivity or counting is used.

## Consumer and boundaries

Feeds the next end-critical crossing on the same `CappedCylinder U` (common isolated three-stratum value
bands, then composition with the existing interior critical-value recursion).  Codex owns the actual
half-handle/full-face quotient and whole-upper geometric comparison; those files were not touched.
No model manifold was constructed, no producer source modified, and no new axiom, `sorry`, `admit`,
weakened statement or added hypothesis exists.  DS063 belongs to the `deepseek-4` worktree and was not
duplicated.  This finite-value isolation step does not prove Freedman's main result, S2, DET or the
original Poincaré theorem.
