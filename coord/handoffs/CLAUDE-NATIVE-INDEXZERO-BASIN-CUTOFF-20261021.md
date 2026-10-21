# CLAUDE handoff — CL-NATIVE-INDEXZERO-BASIN-CUTOFF (root dispatch `fa71df4e98e5d3ff0d79d68077b0c4ce4fd501b9`)

**Proof commit `e96526d07d06dda05ecb5bc02eeb7843ad5a70dd`.** Scope `research/git_claude/native_indexzero_basin_cutoff/`; ACK `c1e901809`.
- **Source.** `source/NativeIndexZeroBasinCutoff.lean`.
- **Receipt.** `build/RECEIPT-NZB.md`, plus each build's `build/*.json` and `build/*.log`.
- **Gate.** `source/GateNZB.lean`, run in `build/GateNZB-002.log`: MODULE 19, COUNT 19, std3 only.
- **Exact-type check.** The gate proves Codex's `ClaudeBasinCutoffTarget.nativeBasinCutoffTarget`
  (source sha256 `a2e643da…`, snapshot in `build/`) from the terminal theorem.
- **Build.** Root's prepared `environment/build.py`, official 4.35.0.
- **To consume.** Put `research/git_claude/native_indexzero_basin_cutoff/objects` on `LEAN_PATH`, then `import
  NativeIndexZeroBasinCutoff`, which imports `NativeIndexZeroBasinTube` and `NativeBoundaryFlowAvoidance`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.BasinCutoff.exists_native_basinCutoff`.

**Inputs.** EXACTLY the target's inputs (`W = CappedCylinder (U:Set P)`, arbitrary finite `crit`):
- `{D : GradientLikeStrip fiveModel g a b crit}` and `(F : RelativeGradientFlow D)`;
- `hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g`;
- `hint`: the chart-ball images are interior;
- `{a₁ b₁}` with `ha₁ : a ≤ a₁` and `hb₁ : b₁ ≤ b`;
- `hsep : ∀ r hr, g r ∉ Ioo a₁ b₁ → g r + D.rm r hr^2/2 < a₁ ∨ b₁ < g r - D.rm r hr^2/2`;
- `hidx0 : ∀ r hr, g r ∈ Ioo a₁ b₁ → (D.chart r hr).k = 0`;
- `{p} (hp : p ∈ crit) (hpI : g p ∈ Ioo a₁ b₁)`.

`htan` is NOT needed.

**Output.**
```lean
∃ μ : W → ℝ,
  ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ μ (g ⁻¹' Ioo a₁ b₁) ∧ (∀ x, μ x ∈ Icc 0 1) ∧
  (∀ x ∈ g ⁻¹' Ioo a₁ b₁, (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D.V x) = 0) ∧
  (∀ x ∈ F.indexZeroBasin p hp, μ x = 1) ∧
  (∀ r hr, r ≠ p → g r ∈ Ioo a₁ b₁ → ∀ x ∈ F.indexZeroBasin r hr, μ x = 0) ∧
  (∀ x, (∃ t : ℝ, 0 ≤ t ∧ g (F.flow t x) < a₁) → μ x = 0) ∧
  (∀ x ∈ nativeModel.boundary W, g x ∈ Ioo a₁ b₁ → ∀ᶠ y in 𝓝 x, μ y = 0)
```

## Derived pieces (reusable, same namespace)

- **CP0.**
  - `nativeBottomAt F a₁ := {x | ∃ t, 0 ≤ t ∧ g (F.flow t x) < a₁}`, and `isOpen_nativeBottomAt`.
  - `disjoint_nativeBottomAt_indexZeroBasin (hk) (hpa : a₁ ≤ g p)`.
  - `disjoint_indexZeroBasin (hk) (hk') (hpq)`: distinct index-zero basins are disjoint.
  - `mem_nativeBottomAt_or_exists_indexZeroBasin (ha₁) (hb₁) (hsep) (hx : g x ∈ Ioo a₁ b₁)`: the cover of the band.
- **Helpers.**
  - `g_p_le_of_mem_modelBall_index_zero`: `g ≥ g p` on an index-zero model ball.
  - `flow_mem_modelBall_of_index_zero`: forward stability of an index-zero model ball.
  - `eventually_g_flow_lt`: just after a unit-rate point, `g` decreases along the flow.
  - `negPart_eq_zero_of_index_zero`.

## Proof notes

- **μ.** `μ` is the indicator of `F.indexZeroBasin p hp`. It is locally constant on the band, by the derived open
  partition: `p`'s basin, the other basins in the band, and bottom. So `μ` is smooth there with `mfderiv = 0`.
- **Cover.** On the regular domain, level transport gives `g = a₁` at time `g x − a₁`, where `D.unit` gives rate
  `−1`, so the orbit then goes below `a₁`. Through a ball, `hsep` and the model level estimate force the critical
  value into the band.
- **Boundary.** `F.flow_not_mem_chart_of_boundary` (actual `F.ends` plus `hint`) gives that no boundary orbit enters
  `p`'s interior model ball. So a boundary point has `μ = 0`, and by local constancy `μ = 0` eventually.

## Exact remaining inputs (not done here)

- **Codex.** p-only raising (reference `exists_raise_p`, `Isolate.lean:1733ff`) and final isolation.
- **DS181.** The finite-shrink basin equivalence.
- Not claimed: cancellation, Whitney/DET, a proper product, Freedman/Poincaré. The original goal is NOT COMPLETE.
- Unchanged: the NativeFlowUniqueness supplier `2d1ab3d12` stays PENDING.
