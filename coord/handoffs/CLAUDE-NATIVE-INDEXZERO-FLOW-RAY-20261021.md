# CLAUDE handoff — CL-NATIVE-INDEXZERO-FLOW-RAY (root dispatch `9dc84d2b48d71104ee31bafad4ab4aa2c55175be`)

**Proof commit `c7fb177b8b008d9e417e55adaf6f9d3596702690`.** Scope `research/git_claude/native_indexzero_flow_ray/`; ACK `40f055a4e`.
- **Sources.** `source/NativeIndexZeroFlowRay.lean` (task-unique module name) and root's byte-identical
  `source/NativeIndexZeroFlowRayTarget.lean`.
- **Receipt.** `build/RECEIPT-NFR.md`, plus each build's `build/*.json` and `build/*.log`.
- **Gate.** `source/GateNFR.lean`, run in `build/GateNFR-001.log`: own 13 + spec 3, COUNT 16, std3 only, with an
  independent exact-target `example`.
- **Build.** Root's prepared `environment/build.py`, official 4.35.0.
- **To consume.** Put `research/git_claude/native_indexzero_flow_ray/objects` on `LEAN_PATH`, then `import
  NativeIndexZeroFlowRay`, which imports `NativeIndexZeroFlowRayTarget`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.IndexZeroFlowRay.native_flow_ray_of_index_zero`.

**Inputs** (`W = CappedCylinder (U:Set P)`, arbitrary finite `crit`, actual `F : RelativeGradientFlow D`):
- `(hp : p ∈ crit)` and `(hk : (D.chart p hp).k = 0)`;
- `(hy : morseNorm 5 y < D.rm p hp)` and `(ht : 0 ≤ t)`.

**Output.**
```lean
∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ F.flow t ((D.chart p hp).χ y) = (D.chart p hp).χ (l • y)
```

**Exact target.** `nativeIndexZeroFlowRayTarget_holds` has LITERALLY the type
`NativeRadialFlowTargets.nativeIndexZeroFlowRayTarget`.

**Helpers** (same namespace):
- `modelField_index_zero_apply'`: the index-zero model field is `−θ y`.
- `morseNorm_smul'`: `‖l • y‖ = |l| ‖y‖`.

## Proof notes

This is a faithful port of reference `flow_ray_of_index_zero`. Every step is proved on the actual flow.
- **Model ball.** `F.flow_mem_of_negPart_eq_zero` keeps the orbit in the closed `‖y‖`-ball.
- **Chart ODE.** `F.hasDerivAt_symm_flow_Icc` gives the chart ODE `γ' = −θ(γ) γ`.
- **Ray.** Grönwall makes every minor `γᵢ yⱼ − γⱼ yᵢ` vanish, so `γ` stays on the ray of `y`.
- **Sign.** `γ(s) = 0` would force `x = p` (via `F.flow_crit` and `F.flow_neg_flow`), contradicting injectivity of
  the chart. So the coefficient is nonzero, and by the intermediate value theorem it stays positive.
- **Bound.** `‖γ‖ ≤ ‖y‖` gives `l ≤ 1`.
- **`y = 0`.** Then `l = 1`.

The proof does not reprove uniform attraction or the basin.

## Exact remaining inputs (not done here)

- **Native cancellation setup.** CancelSetup/CancelField/CancelFlow, which consume this ray (the fixed radial
  endpoint, crossing and the cancelling field).
- **Codex.** The quantitative q/p moves.
- **DS183.** The restriction.
- Not claimed: the cancellation itself, Whitney/DET, 2-3 cancellation, a global product, Freedman/Poincaré. The
  original goal is NOT COMPLETE.
- Unchanged: the NativeFlowUniqueness supplier `2d1ab3d12` stays PENDING.
