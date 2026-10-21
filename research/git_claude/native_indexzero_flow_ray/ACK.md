# ACK — CL-NATIVE-INDEXZERO-FLOW-RAY (root dispatch `9dc84d2b48d71104ee31bafad4ab4aa2c55175be`)

Claude ACKs `coord/dispatch/claude-native-indexzero-flow-ray/PROMPT.md`. Work stays in the same session and
worktree, in the new exclusive scope `research/git_claude/native_indexzero_flow_ray/`, using root's prepared
official 4.35.0 `environment/build.py` (byte-identical to earlier lanes). `source/NativeIndexZeroFlowRayTarget.lean`
is byte-identical (`cmp`) to the packet's `ExactTarget.lean.txt`, and its root-prepared build is `build/…Target-001`.

## Plan

Module `NativeIndexZeroFlowRay` (task-unique name), namespace
`Poincare4D.NativeRelativeCriticalSwap.IndexZeroFlowRay`.

**Theorem.** `native_flow_ray_of_index_zero`, a faithful port of reference `Cancellation/Setup/CancelSetup.lean:63–156`
(`flow_ray_of_index_zero`) to the actual native `F : RelativeGradientFlow D`.
- **Model ball.** `F.flow_mem_of_negPart_eq_zero` keeps the trajectory in the `‖y‖`-ball.
- **Chart ODE.** `F.hasDerivAt_symm_flow_Icc` gives the chart ODE `γ' = modelField 0 r₀ γ = −θ(γ) γ`.
- **Ray.** By Grönwall, every 2×2 minor `γᵢ yⱼ − γⱼ yᵢ` vanishes, so `γ(s)` is a multiple of `y`.
- **Sign.** The intermediate value theorem plus nonvanishing gives a positive multiple: `γ = 0` would force
  `x = p`, by `F.flow_crit` and `F.flow_neg_flow`, contradicting injectivity of the chart.
- **Bound.** The norm bound gives `l ≤ 1`.
- **`y = 0`.** Then `l = 1` and `F.flow_crit` closes the case.

Nothing is assumed beyond the target's inputs: no desired radial flow, no `Boundaryless`, no reference `D.flow`.

**Exact-target check.** `nativeIndexZeroFlowRayTarget_holds`. Its type is literally
`NativeRadialFlowTargets.nativeIndexZeroFlowRayTarget`.

## Boundaries

- I do not reprove uniform attraction or the basin.
- Not done here: the cancellation itself, CancelField/CancelFlow, and Codex/DS183's work.
- One all-owned std3/safety/exact-target gate, then a proof commit and a SHA handoff.
- No push, and no account, model or permission change.
