# CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY — report (interim, after checkpoint L4)

- **Lane.** Claude proof engineer, contract `7028a9838` (`coord/lead/tasks/CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY/TASK.md`), with the root route documents `GEOMETRIC-DIAGNOSIS.md`, `RADIAL-SUPPLIER.md`, `SUPPLIERS.md` and `actual_free_face_isotopy_next_spec` (`f4b28cf07`). Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_free_face_level_isotopy/`. Earlier scopes are imported only.
- **Final raw consumer.** The unchanged `Poincare4D.ActualTubeCorrection.fullTubeCorrectionTarget` (`c6fe32ba7`). It is still OPEN.
- **Division of labour.**
  - Codex owns L1 (`actual_cutoff_radial_root`): the full-cutoff model root, its bounds and IFT smoothness. It is not reimplemented here.
  - This scope owns L2 (native suspension field), L3 (actual suspension trajectory), L4 (same-chart radial band), and L5 (the unconditional consumer).

## Independent check of the root diagnosis

- **Confirmed.** The actual free-face rim starts at `g = c − ε < c`. So the existing above-critical band cannot project the whole `E_t` sweep.
- **Route followed.** The raw target is existential in `S` and `B`, so this scope chooses them with SAME-chart radial laws, and aims at the literal image equality `freeFaceLevelImage = domeSubtube κ`, `κ² = 3b/4`, with `K_t = id`. No tube uniqueness or isotopy is assumed.

## Checkpoint L4 — PROVED (`eb1c60ab2`; target frozen `9fe2c4756`)

`source/RadialBandTarget.lean` (`radialBandTarget`, `TARGET_FREEZE.sha256` `cb76591b…`):
- **Inputs.** ORIGINAL `A₀`, the actual `F`, an interior `p` with `k(p) = 2`, and `D₂ = indexTwoChart F p hk2`. A regular band `[lo, hi]` with `c < lo < h₀ ≤ s = c + r²/2 < hi`, and `0 < κ < r(D₂)`.
- **Output.** A genuine `SmoothTransportFamily B` of the SAME `g` such that
  `B.flow (χ(n, √(‖n‖² + 2(h−c)) y)) τ = χ(n, √(‖n‖² + 2(h−τ−c)) y)`
  for all `‖n‖ ≤ κ`, `‖y‖ = 1` and heights `h, h−τ ∈ [h₀, s]`.

`source/RadialBand.lean` (`radialBandTarget_holds`):
1. **Model.** `radialField = (0, −v/‖v‖²)` has `d(normal form) = −1`. Its radial curve `√(A − 2τ)` solves the ODE.
2. **SAME-chart pushforward** (`chartRadialField`), on the open radial domain.
   - It is a smooth tangent-bundle section, via the tangent map of the ACTUAL `χ`.
   - It has exact rate `dg = −1`, by the chain rule and the original normal form.
   - The chart radial curve is its integral curve.
3. **Patching** (`exists_radial_slab_field`).
   - A compact cutoff (Codex `exists_compact_cutoff`, reproduced with attribution) splices it with the ACTUAL original slab field `exists_actual_native_regular_slab_field`.
   - All slab laws hold: smooth, compact support, rate `−1` on the band, bounds `[−1, 0]`, end tangency. The ends are the boundary (`boundary_eq_ends`); the chart target is interior (`F.interior.interior`).
4. **Band and uniqueness.**
   - The generic completion builds the genuine `B`: `exists_capped_complete_solution_family`, `exists_smooth_native_complete_family`, `native_integralCurve_slab_rate`, `transportFamilyOfFlow`.
   - Mathlib `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff` (interior points) identifies the actual flow with the explicit curve.

`source/GateRB.lean` (GateRB-001: RadialBand 41 + RadialBandTarget 4 = COUNT 45, std3/safety) has two expanded consumers. The ORIGINAL-data one uses the raw `AdjacentGap`. It shows ONE genuine `B` carrying the corridor at height `h₀` exactly onto the literal `beltTubeMap D₂ (n, y)`.

## Residual DAG toward `fullTubeCorrectionTarget`

1. **L2, native radial spatial field, OPEN.** Seed `R = dχ(0, v)`. Its actual spatial rate for `normalizedFamily A` is positive on the compact suspension corridor. The chart formula for the family comes from `jointFunction_eventually_selected_on_oldMap`, `function_add_interiorCorrection_eq` and `eventually_family_eq_model`, with `modelSublevelFamily` and L1's derivative bound. Splice `−R/rate` with the existing `SpatialFamilyField`.
2. **L3, chosen suspension and trajectory, OPEN.** Re-run `exists_general_comparison_suspension_in_open` / `exists_actual_deep_suspension`, RETAINING `S.normalized = V'`. Prove that `t ↦ (χ(u, √(w(t,‖u‖²)) y), t)` is an integral curve on `[0, 1]`, with `w` the L1 root. Uniqueness gives `E(χ freeFaceModel) = χ(u, √(‖u‖² + b/2) y)`. The time endpoints need an open-interval extension argument.
3. **L5, assembly, OPEN.**
   - Rebuild `e, a, H` from this `S` (generic constructors, c249 pattern) and use L4's `B` with `h₀ = c + b/4`, `κ² = 3b/4 < r²`.
   - Then `freeFaceLevelImage = domeSubtube κ`, `K = id`, and `conditionalCorrection_holds` give `fullTubeCorrectionTarget`.

M3, `CommonCrossing` compatibility, Whitney/DET and the original theorem are NOT claimed.
